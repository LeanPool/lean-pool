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
public import LeanPool.FPPFluctuations.Lattice.LawLimit
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LeanPool.FPPFluctuations.Lattice.ScBal.Window
import LeanPool.FPPFluctuations.Lattice.ScBal.Moments
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The mean diagonal derivative from lattice translation invariance. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

theorem sc_bal_limit_eval_continuous (z : Plane) : Continuous (fun f : Field => f z) :=
  continuous_eval.comp (continuous_id.prodMk continuous_const)

/-- Clip a real value to the interval from `-B` to `B`. -/
@[expose] noncomputable def scBalLimitClamp (B x : ℝ) : ℝ := max (-B) (min B x)

theorem sc_bal_limit_clamp_abs (B x : ℝ) (hB : 0 ≤ B) :
    |scBalLimitClamp B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [hB]) (min_le_left _ _)⟩

theorem sc_bal_limit_clamp_eq (B x : ℝ) (hx : |x| ≤ B) : scBalLimitClamp B x = x :=
  (congrArg (max (-B)) (min_eq_right (abs_le.mp hx).2)).trans (max_eq_right (abs_le.mp hx).1)

theorem sc_bal_limit_clamp_lipschitz (B : ℝ) : LipschitzWith 1 (scBalLimitClamp B) :=
  (LipschitzWith.id.const_min B).const_max (-B)

private theorem sc_bal_limit_integral_clamp_shift
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ) (φ : Fin 2 → ℝ → ℝ)
    (U : Config 1 → Field) (hU : Measurable U)
    (hrep : ∀ᵐ ω ∂P, ∀ z, b.penalized μ 0 N φ ω z = (U ω z : EReal))
    (K : ℝ≥0) (hLip : ∀ᵐ ω ∂P, LipschitzWith K (U ω : Plane → ℝ))
    (z : Plane) (m : ℤ) :
    (∫ ω, U ω (z + ((m : ℝ) / b.width μ) • diag) - U ω z ∂P) = 0 := by
  let τ := translate (vtx 0 m)
  let z' := z + ((m : ℝ) / b.width μ) • diag
  have hτ : MeasurePreserving τ P P := IsIIDWeights.measurePreserving_translate hP _
  have heq : (fun ω => U (τ ω) z) =ᵐ[P] fun ω => U ω z' := by
    filter_upwards [hrep, hτ.quasiMeasurePreserving.ae hrep] with ω hω hτω
    have hh := sc_bal_penalized_translate b μ N φ z ω m
    rw [hτω, hω, EReal.coe_eq_coe_iff] at hh
    exact hh
  have hI : IdentDistrib (fun ω => U (τ ω) z) (fun ω => U ω z) P P :=
    identDistrib_comp_translate hτ ((sc_bal_limit_eval_continuous z).measurable.comp hU)
  apply integral_sub_eq_zero_of_identDistrib ((IdentDistrib.of_ae_eq hI.aemeasurable_fst
    heq).symm.trans hI) ((K : ℝ) * ‖z' - z‖)
  filter_upwards [hLip] with ω hω
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hω.dist_le_mul z' z

private theorem sc_bal_limit_rounded (w s : ℝ) (hw : 0 < w) :
    |s - (⌈s * w⌉ : ℝ) / w| ≤ 1 / w := by
  have hlo : s ≤ (⌈s * w⌉ : ℝ) / w := (le_div_iff₀ hw).mpr (Int.le_ceil _)
  have hhi : (⌈s * w⌉ : ℝ) / w < s + 1 / w := by
    apply (div_lt_iff₀ hw).mpr
    rw [add_mul, div_mul_cancel₀ _ hw.ne']
    exact Int.ceil_lt_add_one _
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith only [hhi]

theorem sc_bal_limit_integral_diagonal_increment
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (c : ℕ → ScStripFrame) (μ : PtNorm 1) (N : ℕ → ℕ) (φ : ℕ → Fin 2 → ℝ → ℝ)
    (hw : ∀ j, 0 < (c j).width μ)
    (hwlim : Tendsto (fun j => (c j).width μ) atTop atTop)
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j))
    (hrep : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z,
      (c j).penalized μ 0 (N j) (φ j) ω z = (U j ω z : EReal))
    (K : ℝ≥0) (hLip : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, LipschitzWith K (U j ω : Plane → ℝ))
    (Λ : ProbabilityMeasure Field) (hΛLip : ∀ᵐ (f : Field) ∂(Λ : Measure Field), LipschitzWith K (f
      : Plane → ℝ))
    (hlim : Tendsto (fun j =>
      ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1)) (U j))
      atTop (𝓝 Λ)) (z : Plane) (s : ℝ) :
    (∫ f, (f (z + s • diag) - f z) ∂(Λ : Measure Field)) = 0 := by
  let δ (v : ℝ) (f : Field) := f (z + v • diag) - f z
  let B (v : ℝ) := (K : ℝ) * ‖(diag : Plane)‖ * |v|
  have hB (v : ℝ) : 0 ≤ B v := by dsimp [B]; positivity
  have hc (v : ℝ) : Continuous (δ v) :=
    (sc_bal_limit_eval_continuous _).sub (sc_bal_limit_eval_continuous _)
  have hd (v : ℝ) (f : Field) (hf : LipschitzWith K (f : Plane → ℝ)) : |δ v f| ≤ B v := by
    have hh := hf.dist_le_mul (z + v • (diag : Plane)) z
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hh
    exact hh.trans_eq (by dsimp only [B]; ring)
  let g (f : Field) := scBalLimitClamp (B s) (δ s f)
  have hg : Continuous g := (sc_bal_limit_clamp_lipschitz _).continuous.comp (hc s)
  have htest := sc_bal_tendsto_integral_test P U hU Λ hlim g hg (B s)
    (fun f => sc_bal_limit_clamp_abs _ _ (hB s))
  have huneq : (∫ f, g f ∂(Λ : Measure Field)) = ∫ f, δ s f ∂(Λ : Measure Field) :=
    integral_congr_ae (hΛLip.mono fun f hf => sc_bal_limit_clamp_eq _ _ (hd s f hf))
  rw [huneq] at htest
  let v (j : ℕ) : ℝ := (⌈s * (c j).width μ⌉ : ℝ) / (c j).width μ
  have hE (j : ℕ) : |s - v j| ≤ 1 / (c j).width μ :=
    sc_bal_limit_rounded _ _ (hw j)
  have hbd : ∀ᶠ j in atTop, |∫ ω, g (U j ω) ∂P| ≤
      (K : ℝ) * ‖(diag : Plane)‖ * (1 / (c j).width μ) := by
    filter_upwards [hLip, hrep] with j hj hrepj
    have hz := sc_bal_limit_integral_clamp_shift F P hP (c j) μ (N j) (φ j)
      (U j) (hU j) hrepj K hj z ⌈s * (c j).width μ⌉
    change (∫ ω, δ (v j) (U j ω) ∂P) = 0 at hz
    have hgInt : Integrable (fun ω => g (U j ω)) P :=
      (integrable_const (B s)).mono' (hg.measurable.comp (hU j)).aestronglyMeasurable
        (.of_forall fun f => sc_bal_limit_clamp_abs _ _ (hB s))
    have hvInt : Integrable (fun ω => δ (v j) (U j ω)) P :=
      (integrable_const (B (v j))).mono' ((hc _).measurable.comp (hU j)).aestronglyMeasurable
        (hj.mono fun ω hω => hd _ _ hω)
    rw [← sub_zero (∫ ω, g (U j ω) ∂P), ← hz, ← integral_sub hgInt hvInt]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (C := (K : ℝ) * ‖(diag : Plane)‖ * (1 / (c j).width μ)) ?_).trans_eq ?_
    swap
    · rw [probReal_univ, mul_one]
    filter_upwards [hj] with ω hω
    dsimp only [g]
    rw [sc_bal_limit_clamp_eq _ _ (hd _ _ hω), Real.norm_eq_abs]
    have h := hω.dist_le_mul (z + s • (diag : Plane)) (z + v j • diag)
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs] at h
    change |δ s (U j ω) - δ (v j) (U j ω)| ≤ _
    rw [show δ s (U j ω) - δ (v j) (U j ω) =
      U j ω (z + s • diag) - U j ω (z + v j • diag) by dsimp only [δ]; ring]
    exact h.trans (by
      rw [show (K : ℝ) * (|s - v j| * ‖(diag : Plane)‖) =
        (K : ℝ) * ‖(diag : Plane)‖ * |s - v j| by ring]
      exact mul_le_mul_of_nonneg_left (hE j) (mul_nonneg K.coe_nonneg (norm_nonneg (diag : Plane))))
  have hzero : Tendsto (fun j => (K : ℝ) * ‖(diag : Plane)‖ * (1 / (c j).width μ)) atTop
      (𝓝 0) := by
    simpa only [one_div, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hwlim).const_mul ((K : ℝ) * ‖(diag : Plane)‖)
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto htest.abs hzero hbd) (abs_nonneg _))

/-- Difference quotients along a fixed line tend to the Fréchet derivative. -/
theorem sc_bal_limit_tendsto_quotient {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (v : Plane) :
    Tendsto (fun n : ℕ => (f (z + (1 / (↑n + 1 : ℝ)) • v) - f z) / (1 / (↑n + 1 : ℝ)))
      atTop (𝓝 (fderiv ℝ f z v)) := by
  have hg (s : ℝ) : HasDerivAt (fun t : ℝ => z + t • v) v s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const v).const_add z
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hg 0) (by rw [zero_smul, add_zero])
  have ht : Tendsto (fun n : ℕ => 1 / (↑n + 1 : ℝ)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => ne_of_gt (by positivity)⟩
  simpa only [zero_smul, add_zero, zero_add, smul_eq_mul, div_eq_inv_mul, Function.comp_def] using
    hd.tendsto_slope_zero.comp ht

/-- Diagonal difference means yield the sum of the signed coordinate derivative means. -/
theorem sc_bal_limit_integral_derivative_sum (Λ : ProbabilityMeasure Field)
    (K : ℝ≥0) (hΛLip : ∀ᵐ (f : Field) ∂(Λ : Measure Field), LipschitzWith K (f : Plane → ℝ))
    (z : Plane) (hDiff : ∀ᵐ (f : Field) ∂(Λ : Measure Field), DifferentiableAt ℝ (f : Plane → ℝ) z)
    (hzero : ∀ s : ℝ, (∫ f, (f (z + s • diag) - f z) ∂(Λ : Measure Field)) = 0) :
    (∫ f, (-fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single 0 1) +
      -fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single 1 1)) ∂(Λ : Measure Field)) = 0 := by
  let a (n : ℕ) : ℝ := 1 / (↑n + 1 : ℝ)
  let q (n : ℕ) (f : Field) := (f (z + a n • diag) - f z) / a n
  have hg (n : ℕ) : Continuous (q n) :=
    ((sc_bal_limit_eval_continuous _).sub (sc_bal_limit_eval_continuous _)).div_const _
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hq (n : ℕ) : (∫ f, q n f ∂(Λ : Measure Field)) = 0 := by
    simp only [q, integral_div, hzero, zero_div]
  have hlim := tendsto_integral_of_dominated_convergence (μ := (Λ : Measure Field))
    (fun _ => (K : ℝ) * ‖(diag : Plane)‖)
    (F := q) (f := fun f : Field => fderiv ℝ (f : Plane → ℝ) z diag)
    (fun n => (hg n).measurable.aestronglyMeasurable) (integrable_const _) ?_
    (hDiff.mono fun _ hf => sc_bal_limit_tendsto_quotient hf diag)
  · have hh : (∫ f, fderiv ℝ (f : Plane → ℝ) z diag ∂(Λ : Measure Field)) = 0 :=
      tendsto_nhds_unique (hlim.congr' (.of_forall hq)) tendsto_const_nhds
    simp_rw [← neg_add, ← map_add, integral_neg, hh, neg_zero]
  · intro n
    filter_upwards [hΛLip] with f hf
    have h := hf.dist_le_mul (z + a n • (diag : Plane)) z
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (ha n)] at h
    rw [Real.norm_eq_abs, show q n f = _ / a n from rfl, abs_div, abs_of_pos (ha n)]
    apply (div_le_iff₀ (ha n)).mpr
    simpa only [mul_assoc, mul_comm (a n)] using h

end FPPLattice
