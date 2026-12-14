/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApTight.Penalty
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.FPPFluctuations.Lattice.Balance.AvgShift
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Lipschitz
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.ReflectionLaw
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Weighted
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! The limiting endpoint derivatives and the two weighted identities of aperture.tex. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)

private theorem aperture_balance_sqrt_ratio {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hl : Tendsto a atTop (𝓝 0)) :
    (∀ j, 0 < Real.sqrt (a j)) ∧ (Tendsto (fun j => Real.sqrt (a j)) atTop (𝓝 0)) ∧
      Tendsto (fun j => a j / Real.sqrt (a j)) atTop (𝓝 0) := by
  have hpos (j : ℕ) := Real.sqrt_pos.2 (ha j)
  have hs : Tendsto (fun j => Real.sqrt (a j)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hl
  refine ⟨hpos, hs, hs.congr fun j => ?_⟩
  apply (eq_div_iff (hpos j).ne').mpr
  rw [← sq, Real.sq_sqrt (ha j).le]

private theorem aperture_balance_weight_reverse (Λ : ProbabilityMeasure Field)
    (M : ℝ) (p : Fin 2 → Field → ℝ)
    (hI : Integrable (fun f => p 0 f + p 1 f) (Λ : Measure Field))
    (hJ : Integrable (fun f => (p 0 f + p 1 f) * (M + 1 + p 1 f)) (Λ : Measure Field))
    (hmean : (∫ f, (p 0 f + p 1 f) ∂(Λ : Measure Field)) = 0)
    (hrev : (∫ f, (M + 1 + p 1 f) * (-p 1 f + -p 0 f) ∂(Λ : Measure Field)) = 0) :
    (∫ f, (p 0 f + p 1 f) * (M + 1 - p 1 f) ∂(Λ : Measure Field)) = 0 := by
  have hre : (fun f => (M + 1 + p 1 f) * (-p 1 f + -p 0 f)) =
      fun f => -((p 0 f + p 1 f) * (M + 1 + p 1 f)) := by ext f; ring
  rw [hre, integral_neg, neg_eq_zero] at hrev
  have hfun : (fun f => (p 0 f + p 1 f) * (M + 1 - p 1 f)) =
      fun f => (2 * (M + 1)) * (p 0 f + p 1 f) - (p 0 f + p 1 f) * (M + 1 + p 1 f) := by
    ext f
    ring
  rw [hfun, integral_sub (hI.const_mul _) hJ, integral_const_mul, hmean, hrev, mul_zero, sub_zero]

/-- Limit identities before the zero-diagonal conclusion. The limit law is on continuous maps. -/
theorem aperturePenalty_limit_balance (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (M lam : ℝ) (hM : 1 ≤ M) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      (S.chart hQ j).penalized μ (N j) M lam ω z = (U j ω z : EReal))
    (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      let p : Fin 2 → C(EuclideanSpace ℝ (Fin 2), ℝ) → ℝ :=
        fun i f => - fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℝ) z (EuclideanSpace.single i 1)
      (∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
        DifferentiableAt ℝ (f : EuclideanSpace ℝ (Fin 2) → ℝ) z) ∧
      (∫ f, (p 0 f + p 1 f) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ))) = 0 ∧
      ∀ i : Fin 2, (∫ f, (p 0 f + p 1 f) * (M + 1 - p i f)
        ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ))) = 0 := by
  let b := S.balanceFrame hQ
  let n (j : ℕ) := (N j).toNat
  let φ (j : ℕ) := (b j).penalty μ (.symm M) lam
  let K := M.toNNReal
  let ν := (Λ : Measure Field)
  have hM₀ := zero_le_one.trans hM
  have hK : (K : ℝ) = M := Real.coe_toNNReal _ hM₀
  have hw (j : ℕ) : 0 < (b j).width μ := by
    rw [show (b j).width μ = (S.chart hQ j).width μ from aperture_balance_width S hQ j]
    exact (S.chart hQ j).width_pos μ
  obtain ⟨_, _, hsize⟩ := apertureRecord_sizes_of_bounds F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, _, _, hwidth, _, hratio, _, _⟩ := hsize S hQ
  have hwlim : Tendsto (fun j => (b j).width μ) atTop atTop := by
    simpa only [b, aperture_balance_width] using hwidth
  let a (j : ℕ) := (b j).width μ / (b j).Q ^ 2
  have ha (j : ℕ) : 0 < a j := div_pos (hw j) (sq_pos_of_pos (hQ j))
  have halim : Tendsto a atTop (𝓝 0) := by
    refine hratio.congr fun j => ?_
    change (S.chart hQ j).width μ / (S.Q j) ^ 2 = (b j).width μ / (S.Q j) ^ 2
    rw [show (b j).width μ = (S.chart hQ j).width μ from aperture_balance_width S hQ j]
  let ξ (j : ℕ) := Real.sqrt (a j)
  obtain ⟨hξ, hξlim, herr⟩ := aperture_balance_sqrt_ratio ha halim
  have hrep : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : Plane,
      (b j).penalized μ 0 (n j) (φ j) ω z = (U j ω z : EReal) := by
    filter_upwards [hrepr, aperture_balance_length_eventually S N hh hN] with j hj hNj
    have hc : (n j : ℤ) = N j := Int.toNat_of_nonneg (by omega)
    simpa only [b, φ, aperture_balance_penalized, hc] using hj
  obtain ⟨D, C, hD, _, hder, hderB, hderLip, hshift⟩ := aperture_balance_avgshift
    F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
    S hQ N h hh hN M lam hM hlam hlam₁ ξ hξ
  let R := M + 1
  let B (j : ℕ) := C * (1 / (b j).width μ + (b j).width μ / (ξ j * (b j).Q ^ 2))
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hwlim
    have he (j : ℕ) : (b j).width μ / (ξ j * (b j).Q ^ 2) = a j / ξ j := by
      dsimp only [a]
      rw [div_div, mul_comm ((b j).Q ^ 2)]
    simpa only [B, one_div, Function.comp_def, he, add_zero, mul_zero] using
      (hinv.add herr).const_mul C
  have hpder (j : ℕ) (i : Fin 2) (u : ℝ) : HasDerivAt (φ j i) (deriv (φ j i) u) u := hder u
  have hpbound (j : ℕ) (i : Fin 2) (u : ℝ) : |deriv (φ j i) u| ≤ M := hderB u
  have hplip (j : ℕ) (i : Fin 2) (u v : ℝ) : |deriv (φ j i) u - deriv (φ j i) v| ≤ D * |u - v| :=
    hderLip u v
  have hUb : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ x y : Plane,
      |U j ω x - U j ω y| ≤ (K : ℝ) * (|x 0 - y 0| + |x 1 - y 1|) :=
    hrep.mono fun j hj => hj.mono fun ω hω =>
      sc_bal_limit_lipschitz_penalized (b j) μ (n j) (φ j) ω (U j ω) hω K
        (fun i u => (hpder j i u).differentiableAt) (fun i u => hK.symm ▸ hpbound j i u)
  have hΛb := sc_bal_limit_axis_bound_ae P U hU Λ hlim K hUb
  have hULip : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, LipschitzWith (2 * K) (U j ω : Plane → ℝ) :=
    hUb.mono fun j hj => hj.mono fun ω hω => sc_bal_limit_lipschitz_of_axis_bound (U j ω) K hω
  have hΛLip : ∀ᵐ (f : Field) ∂ν, LipschitzWith (2 * K) (f : Plane → ℝ) :=
    hΛb.mono fun f hf => sc_bal_limit_lipschitz_of_axis_bound f K hf
  let m (j : ℕ) := ⌈(b j).t * n j⌉
  let s (j : ℕ) := ((m j : ℝ) - (b j).t * n j) / (b j).width μ
  have hslim : Tendsto s atTop (𝓝 0) := by
    have hs (j : ℕ) : 0 ≤ s j ∧ s j ≤ 1 / (b j).width μ := by
      refine ⟨div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) (hw j).le, ?_⟩
      apply div_le_div_of_nonneg_right _ (hw j).le
      have hm := (Int.ceil_lt_add_one ((b j).t * n j)).le
      change (m j : ℝ) - (b j).t * n j ≤ 1
      change (m j : ℝ) ≤ (b j).t * n j + 1 at hm
      linarith only [hm]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => 1 / (b j).width μ) atTop (𝓝 0) by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hwlim)
    · exact fun j => (hs j).1
    · exact fun j => (hs j).2
  have hRef := sc_bal_limit_reflected_law F P hP b μ n (.symm M) lam m s (fun _ => rfl) hslim U hU
    hrep Λ hlim
  have hweighted (z : Plane) (W : Field → Field) (hW : Continuous W)
      (hWith : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
        (Config 1)) (U j))
        atTop (𝓝 (Λ.map W)))
      (p : Fin 2 → Field → ℝ)
      (hp : ∀ᵐ f ∂ν, ∀ (i : Fin 2) (ε : ℝ), ε = 1 ∨ ε = -1 →
        Tendsto (fun k : ℕ => scBalLimitDifference z (ε * (1 / ((k : ℝ) + 1))) M i (W f)) atTop (𝓝
          (p i f))) :
      (∫ f, (R - p 0 f) * (p 0 f + p 1 f) ∂ν) = 0 := by
    let win (j : ℕ) := scOfferSelect univ ((b j).twoOfferReal μ (n j) (φ j) (ξ j) z)
    exact sc_bal_limit_weighted b μ n φ P z U hU hrep Λ W hW hWith M D R hM₀ hD.le
      (le_add_of_nonneg_right zero_le_one) ξ B hξ hξlim hBlim
      (.of_forall fun j => ⟨hpder j, hpbound j, hplip j⟩) win
      (fun j => measurable_scOfferSelect univ _ ((b j).measurable_twoOfferReal μ (n j) (φ j) (ξ j)
        z))
      (by
        filter_upwards [hshift, aperture_balance_length_eventually S N hh hN] with j hj hNj
        have hc : (n j : ℤ) = N j := Int.toNat_of_nonneg (by omega)
        refine ⟨?_, (hj z).2⟩
        simpa only [win, b, φ, aperture_balance_twoOffer, aperture_balance_twoMin, hc] using (hj
          z).1)
      p hp
  have hdiag := sc_bal_limit_integral_diagonal_increment F P hP b μ n φ hw hwlim U hU hrep
    (2 * K) hULip Λ hΛLip hlim
  filter_upwards [sc_bal_limit_differentiable_ae Λ (2 * K) hΛLip] with z hz
  let p (i : Fin 2) (f : Field) := - fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single i 1)
  have hmean : (∫ f, (p 0 f + p 1 f) ∂ν) = 0 :=
    sc_bal_limit_integral_derivative_sum Λ (2 * K) hΛLip z hz (hdiag z)
  have hAxis : ∀ᵐ f ∂ν, ∀ x y : Plane,
      |f x - f y| ≤ M * (|x 0 - y 0| + |x 1 - y 1|) := by simpa only [hK] using hΛb
  have hq : ∀ᵐ f ∂ν, ∀ (i : Fin 2) (ε : ℝ), ε = 1 ∨ ε = -1 →
      Tendsto (fun k : ℕ => scBalLimitDifference z (ε * (1 / ((k : ℝ) + 1))) M i f) atTop (𝓝 (p i
        f)) := by
    filter_upwards [hz, hAxis] with f hf hb i ε hε
    exact sc_bal_limit_clamped_quotients hf hb i ε hε
  have hid : Λ.map id = Λ := by
    apply Subtype.ext
    exact Measure.map_id
  have hleft := hweighted z id continuous_id (by simpa only [hid] using hlim) p hq
  have hright := hweighted (scBalLimitReflect z) (scBalLimitReflectField 0)
    sc_bal_limit_reflectField_zero_continuous hRef (fun i f => -p (1 - i) f) (by
      filter_upwards [hz, hAxis] with f hf hb i ε hε
      obtain ⟨hdf, hd⟩ := sc_bal_limit_reflected_fderiv f z hf
      simpa only [hd i, p, neg_neg] using sc_bal_limit_clamped_quotients hdf
        (sc_bal_limit_reflected_axis_bound f M hb) i ε hε)
  have hright' : (∫ f, (M + 1 + p 1 f) * (-p 1 f + -p 0 f) ∂ν) = 0 := by
    simpa only [R, sub_neg_eq_add, show (1 : Fin 2) - 0 = 1 by decide,
      show (1 : Fin 2) - 1 = 0 by decide] using hright
  have hpb : ∀ᵐ f ∂ν, ∀ i, |p i f| ≤ M := by
    filter_upwards [hq] with f hf i
    exact le_of_tendsto (hf i 1 (Or.inl rfl)).abs
      (.of_forall fun _ => sc_bal_limit_clamp_abs _ _ hM₀)
  have hpm (i : Fin 2) : Measurable (p i) := by
    have hm := measurable_fderiv_apply_const_with_param ℝ
      (f := fun (f : Field) (v : Plane) => f v) (show Continuous (fun fv : Field × Plane =>
        fv.1 fv.2) from continuous_eval) (EuclideanSpace.single i 1)
    exact (hm.comp (measurable_id.prodMk measurable_const)).neg
  have hsum : ∀ᵐ f ∂ν, |p 0 f + p 1 f| ≤ 2 * M :=
    hpb.mono fun f hf => (abs_add_le ..).trans (by linarith only [hf 0, hf 1])
  have hI : Integrable (fun f => p 0 f + p 1 f) ν :=
    (integrable_const (2 * M)).mono' ((hpm 0).add (hpm 1)).aestronglyMeasurable hsum
  have hJ : Integrable (fun f => (p 0 f + p 1 f) * (M + 1 + p 1 f)) ν := by
    apply (integrable_const ((2 * M) * (2 * M + 1))).mono'
      (((hpm 0).add (hpm 1)).mul ((hpm 1).const_add _)).aestronglyMeasurable
    filter_upwards [hsum, hpb] with f hs hf
    change |(p 0 f + p 1 f) * (M + 1 + p 1 f)| ≤ _
    rw [abs_mul]
    refine mul_le_mul hs ((abs_add_le ..).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (show 0 ≤ M + 1 by positivity)]
    linarith only [hf 1]
  refine ⟨hz, hmean, fun i => ?_⟩
  change (∫ f, (p 0 f + p 1 f) * (M + 1 - p i f) ∂ν) = 0
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simpa only [R, mul_comm] using hleft
  · exact aperture_balance_weight_reverse Λ M p hI hJ hmean hright'

end FPPLattice
