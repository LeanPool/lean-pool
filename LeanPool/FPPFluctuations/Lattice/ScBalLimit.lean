/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Lipschitz
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Weighted
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.ReflectionLaw
import LeanPool.FPPFluctuations.Lattice.ScBalShift.DerivBound
import LeanPool.FPPFluctuations.Lattice.ScPen.Estimates
import LeanPool.FPPFluctuations.Lattice.ScTight.Sequence
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt

/-! The limiting endpoint derivative identities for penalized strip passage times. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "step" => (fun k : ℕ => 1 / ((k : ℝ) + 1))

/-- The diagonal derivative and its two endpoint-weighted means vanish in the penalized limit
(scales.tex, lines 467–497 and 517–523). -/
theorem sc_penalized_limit_derivative_balance_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
    (hwQ : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0))
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d)
    (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal))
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
      ∀ i : Fin 2, (∫ f, (p 0 f + p 1 f) * p i f
        ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ))) = 0 := by
  let w (j : ℕ) := (c j).width μ
  let φ (j : ℕ) := (c j).penalty μ mode lam
  have hwpos (j : ℕ) : 0 < w j := (c j).sc_tight_width_pos μ
  obtain ⟨q, hq, hscale⟩ :=
    sc_tight_exists_scale_lower μ hρ hρ' c A x ht hA (fun j => (hx j).1) hQ
  have hQtop : Tendsto (fun j => (c j).Q) atTop atTop :=
    tendsto_atTop_mono (fun j => (hscale j).1)
      (((tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop hq)
  have hwtop : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun j => (hscale j).2.1) (hQtop.const_mul_atTop hq)
  have hwinv : Tendsto (fun j => 1 / w j) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hwtop
  let ξ (j : ℕ) := Real.sqrt (w j / (c j).Q ^ 2)
  have hξ (j : ℕ) : 0 < ξ j := Real.sqrt_pos.2 (div_pos (hwpos j) (sq_pos_of_pos (c j).hQ))
  have hξlim : Tendsto ξ atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hwQ.sqrt
  obtain ⟨L, C, hL, _, hderiv, hshift⟩ :=
    sc_exists_two_offer_avgshift_derivBound_of_atom_lt_half
      F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN
      d hd mode lam hlam hlam₁ hmode ξ hξ
  obtain ⟨_, _, D, _, _, hD, hpen⟩ := sc_penalty_estimates μ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ)
    c ht hw d hd mode lam hlam hlam₁ hmode
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let Lnn : ℝ≥0 := ⟨L, hL₀⟩
  let R := L + 1
  have hR : L ≤ R := le_add_of_nonneg_right zero_le_one
  let B (j : ℕ) := C * (1 / w j + w j / (ξ j * (c j).Q ^ 2))
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have hratio (j : ℕ) : w j / (ξ j * (c j).Q ^ 2) = ξ j := by
      rw [mul_comm, ← div_div]
      exact Real.div_sqrt
    simpa only [B, hratio, add_zero, mul_zero] using (hwinv.add hξlim).const_mul C
  have hφ : ∀ᶠ j in atTop,
      (∀ i u, HasDerivAt (φ j i) (deriv (φ j i) u) u) ∧
      (∀ i u, |deriv (φ j i) u| ≤ L) ∧
      ∀ i u v, |deriv (φ j i) u - deriv (φ j i) v| ≤ D * |u - v| := by
    filter_upwards [hpen, hderiv] with j hp hLj
    exact ⟨fun i u => ((hp i).2.1 u).2.1, hLj, fun i => (hp i).2.2⟩
  have hAxis : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ u v : Plane,
      |U j ω u - U j ω v| ≤ L * (|u 0 - v 0| + |u 1 - v 1|) := by
    filter_upwards [hrepr, hφ] with j hj hp
    exact hj.mono fun ω hω => sc_bal_limit_lipschitz_penalized (c j) μ (N j) (φ j) ω (U j ω)
      hω Lnn (fun i u => (hp.1 i u).differentiableAt) hp.2.1
  have hΛAxis := sc_bal_limit_axis_bound_ae P U hU Λ hlim Lnn hAxis
  have hΛLip := hΛAxis.mono fun f hf => sc_bal_limit_lipschitz_of_axis_bound (f : Plane → ℝ) Lnn hf
  have hULip := hAxis.mono fun j hj => hj.mono fun ω hω =>
    sc_bal_limit_lipschitz_of_axis_bound (U j ω : Plane → ℝ) Lnn hω
  let m (j : ℕ) := ⌈(c j).t * N j⌉
  let a (j : ℕ) := ((m j : ℝ) - (c j).t * N j) / w j
  have ha : Tendsto a atTop (𝓝 0) := by
    apply squeeze_zero (fun j => ?_) (fun j => ?_) hwinv
    · exact div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) (hwpos j).le
    · apply div_le_div_of_nonneg_right _ (hwpos j).le
      exact sub_le_iff_le_add.mpr ((Int.ceil_lt_add_one _).le.trans_eq (add_comm _ _))
  have hreflect := sc_bal_limit_reflected_law F P hP c μ N mode lam m a (fun _ => rfl) ha
    U hU hrepr Λ hlim
  have hid : Λ.map (id : Field → Field) = Λ := by
    apply Subtype.ext
    exact Measure.map_id
  have hweighted (z : Plane) (W : Field → Field) (hW : Continuous W)
      (hWlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
        ProbabilityMeasure (Config 1)) (U j)) atTop (𝓝 (Λ.map W)))
      (p : Fin 2 → Field → ℝ)
      (hp : ∀ᵐ (f : Field) ∂(Λ : Measure Field), ∀ (i : Fin 2) (ε : ℝ), ε = 1 ∨ ε = -1 →
        Tendsto (fun k => scBalLimitDifference z (ε * step k) L i (W f)) atTop (𝓝 (p i f))) :
      (∫ f, (R - p 0 f) * (p 0 f + p 1 f) ∂(Λ : Measure Field)) = 0 := by
    obtain ⟨win, hm, hwins⟩ := hshift z
    exact sc_bal_limit_weighted c μ N φ P z U hU hrepr Λ W hW hWlim L D R hL₀ hD.le hR
      ξ B hξ hξlim hBlim hφ win hm hwins p hp
  filter_upwards [sc_bal_limit_differentiable_ae Λ (2 * Lnn) hΛLip] with z hz
  dsimp only
  let p (i : Fin 2) (f : Field) := -fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single i 1)
  have hzero : (∫ f, (p 0 f + p 1 f) ∂(Λ : Measure Field)) = 0 :=
    sc_bal_limit_integral_derivative_sum Λ (2 * Lnn) hΛLip z hz
      (sc_bal_limit_integral_diagonal_increment F P hP c μ N φ hwpos hwtop U hU hrepr
        (2 * Lnn) hULip Λ hΛLip hlim z)
  refine ⟨hz, hzero, ?_⟩
  have hp : ∀ᵐ (f : Field) ∂(Λ : Measure Field), ∀ (i : Fin 2) (ε : ℝ), ε = 1 ∨ ε = -1 →
      Tendsto (fun k => scBalLimitDifference z (ε * step k) L i f) atTop (𝓝 (p i f)) := by
    filter_upwards [hz, hΛAxis] with f hf hb i ε hε
    exact sc_bal_limit_clamped_quotients hf hb i ε hε
  have hfirst := hweighted z id continuous_id (hid.symm ▸ hlim) p hp
  have hsecond := hweighted (scBalLimitReflect z) (scBalLimitReflectField 0)
    sc_bal_limit_reflectField_zero_continuous hreflect (fun i f => -p (1 - i) f) (by
      filter_upwards [hz, hΛAxis] with f hf hb i ε hε
      obtain ⟨hdiff, hder⟩ := sc_bal_limit_reflected_fderiv f z hf
      have h := sc_bal_limit_clamped_quotients hdiff
        (sc_bal_limit_reflected_axis_bound f L hb) i ε hε
      rw [hder i] at h
      simpa only [p, neg_neg] using h)
  have hi (i : Fin 2) : Integrable (p i) (Λ : Measure Field) := by
    have hm : Measurable (p i) :=
      ((measurable_fderiv_apply_const_with_param ℝ
        (continuous_eval : Continuous fun fx : Field × Plane => fx.1 fx.2)
        (EuclideanSpace.single i 1)).comp (measurable_id.prodMk measurable_const)).neg
    apply (integrable_const L).mono' hm.aestronglyMeasurable
    filter_upwards [hp] with f hf
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hf i 1 (Or.inl rfl)).abs
      (.of_forall fun _ => sc_bal_limit_clamp_abs _ _ hL₀)
  let S (f : Field) := p 0 f + p 1 f
  have hS : Integrable S (Λ : Measure Field) := (hi 0).add (hi 1)
  have hprod (i : Fin 2) : Integrable (fun f => S f * p i f) (Λ : Measure Field) := by
    apply (integrable_const ((2 * L) * L)).mono'
      (hS.aestronglyMeasurable.mul (hi i).aestronglyMeasurable)
    filter_upwards [hp] with f hf
    have hb (j : Fin 2) : |p j f| ≤ L :=
      le_of_tendsto (hf j 1 (Or.inl rfl)).abs (.of_forall fun _ => sc_bal_limit_clamp_abs _ _ hL₀)
    change ‖(p 0 f + p 1 f) * p i f‖ ≤ (2 * L) * L
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((abs_add_le ..).trans (by linarith only [hb 0, hb 1]))
      (hb i) (abs_nonneg _) (by positivity)
  have hsubtract (i : Fin 2) (b : ℝ)
      (he : (∫ f, (b * S f - S f * p i f) ∂(Λ : Measure Field)) = 0) :
      (∫ f, S f * p i f ∂(Λ : Measure Field)) = 0 := by
    rw [integral_sub (hS.const_mul b) (hprod i), integral_const_mul, hzero, mul_zero, zero_sub,
      neg_eq_zero] at he
    exact he
  intro i
  fin_cases i
  · apply hsubtract 0 R
    convert hfirst using 2
    funext f
    dsimp only [S]
    ring
  · apply hsubtract 1 (-R)
    have h10 : (1 - 0 : Fin 2) = 1 := by decide
    have h11 : (1 - 1 : Fin 2) = 0 := by decide
    simp only [h10, h11] at hsecond
    convert hsecond using 2
    funext f
    dsimp only [S]
    ring

end FPPLattice
