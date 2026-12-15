/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApTight.Penalty
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.FPPFluctuations.Lattice.Balance.Locality
import LeanPool.FPPFluctuations.Lattice.Balance.Monge
import LeanPool.FPPFluctuations.Lattice.Balance.Derivative
import LeanPool.FPPFluctuations.Lattice.Balance.AvgShift
import LeanPool.FPPFluctuations.Lattice.ApTight
import LeanPool.FPPFluctuations.Lattice.ApTight.Compact
import LeanPool.FPPFluctuations.Lattice.ApTight.Global
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.LawLimit
import LeanPool.FPPFluctuations.Lattice.Planar.Monge
import LeanPool.FPPFluctuations.Lattice.ScBal.Moments
import LeanPool.FPPFluctuations.Lattice.ScLim
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.Real.Lemmas

/-! The balance identities force diagonal invariance. Transverse locality then forces
determinism, and strip planarity gives convexity in the endpoint difference. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

private theorem aperture_balance_limit_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → Field)
    (hU : ∀ j, Measurable (U j)) (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (U
      j))
      atTop (𝓝 Λ)) (K : ℝ≥0)
    (hLip : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, LipschitzWith K (U j ω : Plane → ℝ)) :
    ∀ᵐ (f : Field) ∂(Λ : Measure Field), LipschitzWith K (f : Plane → ℝ) := by
  let A : Set Field := {f | LipschitzWith K (f : Plane → ℝ)}
  have hA : IsClosed A := by
    have he : A = ⋂ x : Plane, ⋂ y : Plane, {f : Field | dist (f x) (f y) ≤ (K : ℝ) * dist x y} :=
      by
      ext f
      simp only [A, mem_ofPred_eq, mem_iInter, lipschitzWith_iff_dist_le_mul]
    rw [he]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval_const x).dist
        (continuous_eval_const y)) continuous_const
  apply sc_ae_closed_of_law_limit _ Λ hlim A hA
  filter_upwards [hLip] with j hj
  change ∀ᵐ f ∂Measure.map (U j) P, f ∈ A
  exact (ae_map_iff (hU j).aemeasurable hA.measurableSet).mpr hj

private theorem aperture_balance_diag_of_moments (Λ : ProbabilityMeasure Field)
    (K : ℝ≥0) (hLip : ∀ᵐ (f : Field) ∂(Λ : Measure Field), LipschitzWith K (f : Plane → ℝ))
    (M : ℝ)
    (hbalance : ∀ᵐ z ∂(volume : Measure Plane),
      let p (i : Fin 2) (f : Field) := -fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single i 1)
      (∀ᵐ (f : Field) ∂(Λ : Measure Field), DifferentiableAt ℝ (f : Plane → ℝ) z) ∧
      (∫ f, (p 0 f + p 1 f) ∂(Λ : Measure Field)) = 0 ∧
      ∀ i : Fin 2, (∫ f, (p 0 f + p 1 f) * (M + 1 - p i f)
        ∂(Λ : Measure Field)) = 0) :
    ∀ᵐ (f : Field) ∂(Λ : Measure Field), ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z := by
  let ν := (Λ : Measure Field)
  have hm (v : Plane) : Measurable fun fz : Field × Plane =>
      fderiv ℝ (fz.1 : Plane → ℝ) fz.2 v :=
    measurable_fderiv_apply_const_with_param ℝ (f := fun (f : Field) (z : Plane) => f z)
      (show Continuous (fun fz : Field × Plane => fz.1 fz.2) from continuous_eval) v
  have haz : ∀ᵐ z ∂(volume : Measure Plane), ∀ᵐ (f : Field) ∂ν,
      fderiv ℝ (f : Plane → ℝ) z diag = 0 := by
    filter_upwards [hbalance] with z hz
    let p (i : Fin 2) (f : Field) := -fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single i 1)
    let w (f : Field) := p 0 f + p 1 f
    let J (i : Fin 2) (f : Field) := w f * (M + 1 - p i f)
    have hpm (i : Fin 2) : Measurable (p i) :=
      ((hm (EuclideanSpace.single i 1)).comp (measurable_id.prodMk measurable_const)).neg
    have hnorm (i : Fin 2) : ‖(EuclideanSpace.single i (1 : ℝ) : Plane)‖ = 1 := by
      simp
    have hp : ∀ᵐ f ∂ν, ∀ i : Fin 2, |p i f| ≤ (K : ℝ) := by
      filter_upwards [hLip, hz.1] with f hf hd i
      have hb := (fderiv ℝ (f : Plane → ℝ) z).le_opNorm (EuclideanSpace.single i 1)
      rw [hnorm, mul_one] at hb
      exact (abs_neg _).trans_le (hb.trans (hd.hasFDerivAt.le_of_lipschitz hf))
    have hwm : Measurable w := (hpm 0).add (hpm 1)
    have hw : ∀ᵐ f ∂ν, |w f| ≤ 2 * (K : ℝ) := hp.mono fun f hf =>
      (abs_add_le ..).trans (by linarith only [hf 0, hf 1])
    have hi : Integrable w ν :=
      (integrable_const (2 * (K : ℝ))).mono' hwm.aestronglyMeasurable hw
    have hj (i : Fin 2) : Integrable (J i) ν := by
      apply (integrable_const ((2 * (K : ℝ)) * (|M + 1| + K))).mono'
        (hwm.mul (measurable_const.sub (hpm i))).aestronglyMeasurable
      filter_upwards [hw, hp] with f hf hpf
      change |w f * (M + 1 - p i f)| ≤ _
      rw [abs_mul]
      exact mul_le_mul hf ((abs_sub _ _).trans (add_le_add_right (hpf i) _))
        (abs_nonneg _) (by positivity)
    have he (f : Field) : (w f) ^ 2 = (2 * (M + 1)) * w f - (J 0 f + J 1 f) := by
      dsimp [w, J]
      ring
    have hjSum : Integrable (fun f => J 0 f + J 1 f) ν := (hj 0).add (hj 1)
    have hiSq : Integrable (fun f => (w f) ^ 2) ν := by
      simpa only [he] using (hi.const_mul (2 * (M + 1))).sub' hjSum
    have hzero : (∫ f, (w f) ^ 2 ∂ν) = 0 := by
      have hmean : (∫ f, w f ∂ν) = 0 := hz.2.1
      have hJ (i : Fin 2) : (∫ f, J i f ∂ν) = 0 := hz.2.2 i
      simp_rw [he]
      rw [integral_sub (hi.const_mul _) hjSum, integral_const_mul, hmean,
        integral_add (hj 0) (hj 1), hJ 0, hJ 1, mul_zero, add_zero, sub_zero]
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun f => sq_nonneg (w f)) hiSq).mp hzero
    filter_upwards [hae] with f hf
    have hf' : w f = 0 := eq_zero_of_pow_eq_zero hf
    rw [map_add]
    change -fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single 0 1) +
      -fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single 1 1) = 0 at hf'
    rw [← neg_add] at hf'
    exact neg_eq_zero.mp hf'
  have hm0 : MeasurableSet {fz : Field × Plane | fderiv ℝ (fz.1 : Plane → ℝ) fz.2 diag = 0} :=
    measurableSet_eq_fun (hm diag) measurable_const
  have haf : ∀ᵐ (f : Field) ∂ν, ∀ᵐ z ∂(volume : Measure Plane), fderiv ℝ (f : Plane → ℝ) z diag =
    0 :=
    (Measure.ae_ae_comm hm0).mpr haz
  filter_upwards [haf, hLip] with f hf hlf z s
  exact eq_of_fderiv_diag_eq_zero hlf hf z s

private theorem aperture_balance_monge_of_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → Field) (hU : ∀ j, Measurable (U j)) (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (U
      j))
      atTop (𝓝 Λ))
    (hMonge : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, IsMonge (fun a b => U j ω (apertureBalanceCenter a b))) :
    ∀ᵐ (f : Field) ∂(Λ : Measure Field), IsMonge (fun a b => f (apertureBalanceCenter a b)) := by
  let A : Set Field := {f | IsMonge (fun a b => f (apertureBalanceCenter a b))}
  let B (a₁ a₂ b₁ b₂ : ℝ) := {f : Field |
    f (apertureBalanceCenter a₁ b₁) + f (apertureBalanceCenter a₂ b₂) ≤
      f (apertureBalanceCenter a₁ b₂) + f (apertureBalanceCenter a₂ b₁)}
  have he : A = ⋂ a₁ : ℝ, ⋂ a₂ : ℝ, ⋂ b₁ : ℝ, ⋂ b₂ : ℝ,
      ⋂ (_ : a₁ < a₂), ⋂ (_ : b₁ < b₂), B a₁ a₂ b₁ b₂ := by
    ext f
    simp only [A, B, mem_ofPred_eq, mem_iInter, IsMonge]
  have hA : IsClosed A := by
    rw [he]
    refine isClosed_iInter fun a₁ => isClosed_iInter fun a₂ => isClosed_iInter fun b₁ =>
      isClosed_iInter fun b₂ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le ((continuous_eval_const _).add
      (continuous_eval_const _)) ((continuous_eval_const _).add
      (continuous_eval_const _))
  apply sc_ae_closed_of_law_limit _ Λ hlim A hA
  filter_upwards [hMonge] with j hj
  change ∀ᵐ f ∂Measure.map (U j) P, f ∈ A
  exact (ae_map_iff (hU j).aemeasurable hA.measurableSet).mpr hj

private theorem aperture_balance_round_shift (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (hwlim : Tendsto w atTop atTop) {L : ℝ} (hL : 0 < L) :
    (∀ j, 2 * L < (⌈4 * L * w j⌉ : ℝ) / w j) ∧
      Tendsto (fun j => (⌈4 * L * w j⌉ : ℝ) / w j) atTop (𝓝 (4 * L)) := by
  have hlo (j : ℕ) : 4 * L ≤ (⌈4 * L * w j⌉ : ℝ) / w j :=
    (le_div_iff₀ (hw j)).mpr (Int.le_ceil _)
  have hhi (j : ℕ) : (⌈4 * L * w j⌉ : ℝ) / w j ≤ 4 * L + 1 / w j := by
    apply (div_le_iff₀ (hw j)).mpr
    rw [add_mul, div_mul_cancel₀ _ (hw j).ne']
    exact (Int.ceil_lt_add_one _).le
  refine ⟨fun j => (show 2 * L < 4 * L by linarith only [hL]).trans_le (hlo j), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ hlo hhi
  simpa only [one_div, Function.comp_apply, add_zero] using
    (tendsto_inv_atTop_zero.comp hwlim).const_add (4 * L)

private theorem aperture_balance_eval_deterministic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → Field) (hU : ∀ j, Measurable (U j)) (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (U
      j))
      atTop (𝓝 Λ)) (K : ℝ≥0)
    (hLip : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, LipschitzWith K (U j ω : Plane → ℝ))
    (hdiag : ∀ᵐ (f : Field) ∂(Λ : Measure Field), ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z)
    (z : Plane)
    (hlocal : ∀ ε : ℝ, 0 < ε → ∃ s : ℕ → ℝ, ∃ l : ℝ, Tendsto s atTop (𝓝 l) ∧
      ∀ᶠ j in atTop, ∃ A B : Ω → ℝ, Measurable A ∧ Measurable B ∧
        (∀ ω, |A ω| ≤ 2) ∧ (∀ ω, |B ω| ≤ 2) ∧ IndepFun A B P ∧
        P {ω | Real.arctan (U j ω z) ≠ A ω} ≤ ENNReal.ofReal ε ∧
        P {ω | Real.arctan (U j ω (z + s j • diag)) ≠ B ω} ≤ ENNReal.ofReal ε) :
    ∃ x : ℝ, ∀ᵐ f ∂(Λ : Measure Field), f z = x := by
  let ν := (Λ : Measure Field)
  let g (x : Plane) (f : Field) := Real.arctan (f x)
  have hc (x : Plane) : Continuous (g x) :=
    Real.continuous_arctan.comp (continuous_eval_const x)
  have hb (x : Plane) (f : Field) : |g x f| ≤ 2 := sc_bal_abs_arctan_le _
  apply sc_bal_ae_arctan_eq_const ν (fun f => f z) (continuous_eval_const z).measurable
  let C := (∫ f, g z f * g z f ∂ν) - (∫ f, g z f ∂ν) * (∫ f, g z f ∂ν)
  change (∫ f, g z f * g z f ∂ν) = (∫ f, g z f ∂ν) * (∫ f, g z f ∂ν)
  apply sub_eq_zero.mp
  change C = 0
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg C)
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := η / 40
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨s, l, hs, hloc⟩ := hlocal ε hε
  let y := z + l • diag
  let X (j : ℕ) (ω : Ω) := g z (U j ω)
  let Y (j : ℕ) (ω : Ω) := g y (U j ω)
  have hm (x : Plane) (j : ℕ) : Measurable fun ω => g x (U j ω) :=
    (hc x).measurable.comp (hU j)
  have hy : g y =ᵐ[ν] g z := hdiag.mono fun f hf => congrArg Real.arctan (hf z l)
  have hyi : (∫ f, g y f ∂ν) = ∫ f, g z f ∂ν := integral_congr_ae hy
  have hyp : (∫ f, g z f * g y f ∂ν) = ∫ f, g z f * g z f ∂ν :=
    integral_congr_ae (hy.mono fun f hf => congrArg (g z f * ·) hf)
  have hxlim := sc_bal_tendsto_integral_test P U hU Λ hlim (g z) (hc z) 2 (hb z)
  have hylim := sc_bal_tendsto_integral_test P U hU Λ hlim (g y) (hc y) 2 (hb y)
  have hplim := sc_bal_tendsto_integral_test P U hU Λ hlim
    (fun f => g z f * g y f) ((hc z).mul (hc y)) 4 (fun f => by
      rw [abs_mul]
      exact (mul_le_mul (hb z f) (hb y f) (abs_nonneg _) (by norm_num)).trans (by norm_num))
  rw [hyi] at hylim
  rw [hyp] at hplim
  have hclim : Tendsto (fun j => |(∫ ω, X j ω * Y j ω ∂P) -
      (∫ ω, X j ω ∂P) * (∫ ω, Y j ω ∂P)|) atTop (𝓝 |C|) :=
    (hplim.sub (hxlim.mul hylim)).abs
  have hdlim : Tendsto (fun j => (K : ℝ) * dist y (z + s j • diag)) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => z + s j • diag) atTop (𝓝 y) :=
      tendsto_const_nhds.add (hs.smul tendsto_const_nhds)
    simpa only [dist_self, mul_zero] using ((tendsto_const_nhds (x := y)).dist ht).const_mul (K : ℝ)
  rw [zero_add, ← show 40 * ε = η by dsimp [ε]; ring]
  apply le_of_tendsto hclim
  filter_upwards [hloc, hLip, hdlim.eventually (gt_mem_nhds hε)] with j hj hLj hdj
  obtain ⟨A, B, hA, hB, hAb, hBb, hI, hXA, hYB⟩ := hj
  refine sc_bal_covariance_bound P (hm z j) (hm y j) hA hB
    (fun ω => hb z (U j ω)) (fun ω => hb y (U j ω)) hAb hBb hI hε.le ?_ ?_
  · refine (measure_mono (t := {ω | X j ω ≠ A ω}) ?_).trans hXA
    intro ω hω hEq
    change ε < |X j ω - A ω| at hω
    rw [hEq, sub_self, abs_zero] at hω
    exact hε.not_gt hω
  · refine (measure_mono_ae (t := {ω | g (z + s j • diag) (U j ω) ≠ B ω}) ?_).trans hYB
    filter_upwards [hLj] with ω hω hbad hEq
    have hnear := sc_bal_arctan_lipschitz.dist_le_mul (U j ω y) (U j ω (z + s j • diag))
    rw [NNReal.coe_one, one_mul] at hnear
    have hd := hnear.trans (hω.dist_le_mul y (z + s j • diag))
    rw [Real.dist_eq] at hd
    change ε < |Y j ω - B ω| at hbad
    change g (z + s j • diag) (U j ω) = B ω at hEq
    change |Y j ω - g (z + s j • diag) (U j ω)| ≤ _ at hd
    rw [hEq] at hd
    exact hbad.not_ge (hd.trans hdj.le)

private def apertureBalanceBadWindow (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (M lam B L : ℝ) : Set (Config 1) :=
  {ω | ∃ z : Plane, ‖z‖ ≤ B ∧ ∃ i k : ℤ,
    c.penaltyPair μ N M lam ω z i k = c.penalized μ N M lam ω z ∧
    ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx N k), IsStripWalk 0 N γ ∧
      (walkCost ω γ : ℝ≥0∞) = stripTime 0 N ω (vtx 0 i) (vtx N k) ∧
      ∃ x ∈ γ.support, L < |(c.coords μ x).2|}

private theorem aperture_balance_localized_eval
    (c : ApertureChart) (μ : PtNorm 1) {N : ℤ} (hN : 2 ≤ N)
    (M lam B L : ℝ) {z : Plane} (hz : ‖z‖ ≤ B)
    (P : Measure (Config 1)) {g : ℝ} (hg : 0 ≤ g) (hM : 1 ≤ M)
    (hfin : ∀ᵐ ω ∂P, c.kernelDeficit μ N g ω < ⊤)
    (hgeo : ∀ᵐ ω ∂P, ∀ i k : ℤ, ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx N k),
      IsStripWalk 0 N γ ∧ (walkCost ω γ : ℝ≥0∞) = stripTime 0 N ω (vtx 0 i) (vtx N k)) :
    ∀ᵐ ω ∂P, ω ∉ apertureBalanceBadWindow c μ N M lam B L →
      c.penalized μ N M lam ω z = c.penalizedIn μ N M lam L ω z := by
  filter_upwards [hfin, hgeo] with ω hω hge hbad
  obtain ⟨he, i, k, hk⟩ := c.penalizedMap_eq_attained μ hN hg hM lam hω z
  have hh := hk.trans he.symm
  obtain ⟨γ, hγ, ht⟩ := hge i k
  refine c.penalized_eq_penalizedIn_of_optimal_walk μ hN M lam L ω z hh γ hγ ht ?_
  intro x hx
  exact le_of_not_gt fun h => hbad ⟨z, hz, i, k, hh, γ, hγ, ht, x, hx, h⟩

private theorem aperture_balance_localized_covariance
    (c : ApertureChart) (μ : PtNorm 1) (N : ℤ) (M lam L : ℝ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (z : Plane) (m : ℤ) (hm : 2 * L < (m : ℝ) / c.width μ)
    (V : Config 1 → Field) (hV : Measurable V)
    (hrep : ∀ᵐ ω ∂P, ∀ z, c.penalized μ N M lam ω z = (V ω z : EReal))
    (E : Set (Config 1)) (ε : ℝ) (hE : P E ≤ ENNReal.ofReal ε)
    (heq : ∀ᵐ ω ∂P, ω ∉ E → c.penalized μ N M lam ω z = c.penalizedIn μ N M lam L ω z) :
    ∃ A B : Config 1 → ℝ, Measurable A ∧ Measurable B ∧
      (∀ ω, |A ω| ≤ 2) ∧ (∀ ω, |B ω| ≤ 2) ∧ IndepFun A B P ∧
      P {ω | Real.arctan (V ω z) ≠ A ω} ≤ ENNReal.ofReal ε ∧
      P {ω | Real.arctan (V ω (z + ((m : ℝ) / c.width μ) • diag)) ≠ B ω} ≤ ENNReal.ofReal ε := by
  let T := translate (vtx 0 m)
  let z' := z + ((m : ℝ) / c.width μ) • diag
  let G (x : EReal) := Real.arctan x.toReal
  let cost (ω : Config 1) := c.penalizedIn μ N M lam L ω z
  let A (ω : Config 1) := G (cost ω)
  let B (ω : Config 1) := A (T ω)
  have hG : Measurable G := Real.continuous_arctan.measurable.comp measurable_ereal_toReal
  have hA : Measurable A := hG.comp (c.measurable_penalizedIn μ N M lam L z)
  have hT : MeasurePreserving T P P := IsIIDWeights.measurePreserving_translate hP _
  have hind := (c.indepFun_penalizedIn_translate μ N M lam L z m hm F P hP).comp hG hG
  let D : Set (Config 1) := {ω | Real.arctan (V ω z) ≠ A ω}
  have hD : MeasurableSet D :=
    (measurableSet_eq_fun
      (Real.continuous_arctan.measurable.comp ((ContinuousMap.measurable_eval z).comp hV)) hA).compl
  have hDE : P D ≤ ENNReal.ofReal ε := by
    refine (measure_mono_ae (t := E) ?_).trans hE
    filter_upwards [heq, hrep] with ω he hr hbad
    by_contra hn
    have hh := (hr z).symm.trans (he hn)
    exact hbad (by
      change Real.arctan (V ω z) = G (cost ω)
      change _ = Real.arctan (c.penalizedIn μ N M lam L ω z).toReal
      rw [← hh, EReal.toReal_coe])
  refine ⟨A, B, hA, hA.comp hT.measurable, fun _ => sc_bal_abs_arctan_le _,
    fun _ => sc_bal_abs_arctan_le _, hind, hDE, ?_⟩
  refine (measure_mono_ae (t := T ⁻¹' D) ?_).trans ((hT.measure_preimage
    hD.nullMeasurableSet).trans_le hDE)
  filter_upwards [hrep, hT.quasiMeasurePreserving.tendsto_ae.eventually hrep] with ω hr htr hbad
  change Real.arctan (V ω z') ≠ B ω at hbad
  change Real.arctan (V (T ω) z) ≠ A (T ω)
  have hh : V (T ω) z = V ω z' := EReal.coe_eq_coe_iff.mp
    ((htr z).symm.trans ((c.penalized_translate μ N M lam ω z m).trans (hr z')))
  exact fun he => hbad (hh ▸ he)

/-- Proposition balance, including determinism and convexity of every subsequential limit. -/
theorem exists_aperturePenalty_limit_convex (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
    ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧
      ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
        ∀ z : EuclideanSpace ℝ (Fin 2), f z = H (z 1 - z 0) := by
  let c := S.chart hQ
  let ν := (Λ : Measure Field)
  let K := Real.toNNReal (2 * M)
  obtain ⟨g, hg, _, hfinite⟩ := apertureRecord_kernelDeficit_tight F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN
  have hlen := (aperture_balance_length_eventually S N hh hN).mono fun _ hj => hj.1
  have hULip : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, LipschitzWith K (U j ω : Plane → ℝ) := by
    filter_upwards [hlen, hfinite, hrepr] with j hj hfj hrj
    filter_upwards [hfj.1, hrj] with ω hω hrep
    have he : (U j ω : Plane → ℝ) = ((c j).penalizedMap μ hj hg.le hM lam ω : Plane → ℝ) := by
      funext z
      exact EReal.coe_eq_coe_iff.mp ((hrep z).symm.trans
        ((c j).penalizedMap_eq_attained μ hj hg.le hM lam hω z).1)
    rw [he]
    exact (c j).lipschitz_penalizedMap μ hj hg.le hM lam ω
  have hΛLip := aperture_balance_limit_lipschitz P U hU Λ hlim K hULip
  have hmom := aperturePenalty_limit_balance F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN M lam hM hlam hlam₁ U hU hrepr Λ hlim
  have hdiag := aperture_balance_diag_of_moments Λ K hΛLip M hmom
  have hmonge := aperture_balance_monge_of_law P U hU Λ hlim (by
    filter_upwards [hlen, hfinite, hrepr] with j hj hf hrj
    filter_upwards [hf.1, hrj] with ω hω hrep
    exact aperture_balance_penalized_monge (c j) μ hj hg.le hM lam ω hω _ hrep)
  have hgeo := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP
  obtain ⟨_, _, hsize⟩ := apertureRecord_sizes_of_bounds F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, _, _, hwlim, _, _, _, _⟩ := hsize S hQ
  have hval (z : Plane) : ∃ x : ℝ, ∀ᵐ f ∂ν, f z = x := by
    apply aperture_balance_eval_deterministic P U hU Λ hlim K hULip hdiag z
    intro ε hε
    let B := ‖z‖ + 1
    have hB : 0 < B := by dsimp [B]; positivity
    obtain ⟨L, hL, hLt⟩ := aperturePenalty_window F hexp hatom P hP μ hμ t₀ ht₀
      d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN M lam B ε hM hlam hlam₁ hB hε
    let m (j : ℕ) := ⌈4 * L * (c j).width μ⌉
    let s (j : ℕ) := (m j : ℝ) / (c j).width μ
    obtain ⟨hsep, hslim⟩ := aperture_balance_round_shift (fun j => (c j).width μ)
      (fun j => (c j).width_pos μ) hwlim hL
    refine ⟨s, 4 * L, hslim, ?_⟩
    filter_upwards [hlen, hfinite, hrepr, hLt] with j hj hf hrj ht
    have hgeo' : ∀ᵐ ω ∂P, ∀ i k : ℤ, ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx (N j) k),
        IsStripWalk 0 (N j) γ ∧
          (walkCost ω γ : ℝ≥0∞) = stripTime 0 (N j) ω (vtx 0 i) (vtx (N j) k) := by
      filter_upwards [hgeo] with ω hω i k
      obtain ⟨γ, hγ, _, htγ⟩ := hω 0 (N j) (by omega) (vtx 0 i) (vtx (N j) k)
        ⟨le_rfl, show 0 ≤ N j by omega⟩ ⟨show 0 ≤ N j by omega, le_rfl⟩
      exact ⟨γ, hγ, htγ⟩
    exact aperture_balance_localized_covariance (c j) μ (N j) M lam L F P hP z (m j) (hsep j)
      (U j) (hU j) hrj (apertureBalanceBadWindow (c j) μ (N j) M lam B L) ε ht
      (aperture_balance_localized_eval (c j) μ hj M lam B L (le_add_of_nonneg_right zero_le_one)
        P hg.le hM hf.1 hgeo')
  let line (b : ℝ) := apertureBalanceCenter 0 b
  have hline : Continuous line := aperture_balance_center_continuous.comp (continuous_const.prodMk
    continuous_id)
  choose x hx using fun q : ℚ => hval (line (q : ℝ))
  have hall : ∀ᵐ (f : Field) ∂ν, ∀ q : ℚ, f (line (q : ℝ)) = x q := ae_all_iff.mpr hx
  obtain ⟨f₀, hf₀⟩ := hall.exists
  let H (b : ℝ) := f₀ (line b)
  have hH : Continuous H := f₀.continuous.comp hline
  have hdet : ∀ᵐ (f : Field) ∂ν, ∀ z : Plane, f z = H (z 1 - z 0) := by
    filter_upwards [hall, hdiag] with f hf hd z
    have he : (fun b => f (line b)) = H := Rat.denseRange_cast.equalizer
      (f.continuous.comp hline) hH (funext fun q => (hf q).trans (hf₀ q).symm)
    have hz : z + (-z 0) • diag = line (z 1 - z 0) := by
      apply PiLp.ext
      intro i
      change ((z + (-z 0) • diag : Plane) i) = line (z 1 - z 0) i
      rw [aperture_balance_diag_apply]
      fin_cases i
      · change z 0 + -z 0 = 0
        exact add_neg_cancel _
      · exact (sub_eq_add_neg _ _).symm
    rw [← hd z (-z 0), hz]
    exact congrFun he _
  obtain ⟨f, hf, hfm⟩ := (hdet.and hmonge).exists
  refine ⟨H, hH, convexOn_of_isMonge_comp_sub hH ?_, hdet⟩
  have hfun : (fun a b => f (apertureBalanceCenter a b)) = (fun a b => H (b - a)) := by
    funext a b
    simpa only [aperture_balance_center_zero, aperture_balance_center_one] using
      hf (apertureBalanceCenter a b)
  rw [← hfun]
  exact hfm

end FPPLattice
