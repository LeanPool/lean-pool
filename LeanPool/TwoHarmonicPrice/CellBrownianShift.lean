/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellGaussianTaylor
public import Mathlib.Probability.Independence.Integration

/-! # Native Gaussian readback with the actual Brownian past -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

namespace C201.AppendixB.CellKilling

/-- Displacement with the original drift and variance, read using a standardized increment. -/
def displacement (m b h z : ℝ) : ℝ :=
  b * h + Real.sqrt (2 * m) * Real.sqrt h * z

/-- The fresh standardized increment has the pinned, nondegenerate standard
Gaussian law and is independent from every original past coordinate. -/
theorem nativeCellStandardIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (B : IsPreBrownianReal W P) (s h : ℝ≥0) (hh : 0 < h) :
    let D := fun ω => (Real.sqrt (h : ℝ))⁻¹ * (W (s + h) ω - W s ω)
    HasLaw D (gaussianReal 0 1) P ∧ IndepFun (fun ω (r : Iic s) => W r.val ω) D P := by
  let R := fun ω => W (s + h) ω - W s ω
  let D := fun ω => (Real.sqrt (h : ℝ))⁻¹ * R ω
  have root0 : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hh)).ne'
  have law : HasLaw R (gaussianReal 0 h) P := (B.shift s).hasLaw_eval h
  have scaled := gaussianReal_const_mul law (Real.sqrt (h : ℝ))⁻¹
  have variance : NNReal.mk (((Real.sqrt (h : ℝ))⁻¹) ^ 2) (sq_nonneg _) * h = 1 := by
    apply NNReal.eq
    change ((Real.sqrt (h : ℝ))⁻¹) ^ 2 * (h : ℝ) = 1
    calc
      _ = ((Real.sqrt (h : ℝ))⁻¹) ^ 2 * (Real.sqrt (h : ℝ)) ^ 2 := by
        have h0 : (0 : ℝ) ≤ (h : ℝ) := h.val_nonneg
        rw [Real.sq_sqrt h0]
      _ = 1 := by field_simp
  simp only [mul_zero, variance] at scaled
  let extract (z : ℝ≥0 → ℝ) := (Real.sqrt (h : ℝ))⁻¹ * z h
  have em : Measurable extract := measurable_const.mul (measurable_pi_apply h)
  have ind := (B.indepFun_shift s).symm.comp measurable_id em
  exact ⟨scaled, by simpa only [Function.comp_def, id_eq, extract] using ind⟩

/-- Average a later lifted path value with a genuine past weight by the
fixed Gaussian kernel. The expectation on the left uses the original P. -/
theorem nativeCellWeightedGaussian {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (B : IsPreBrownianReal W P)
    (Wm : ∀ r, Measurable (W r)) (m b y : ℝ) (s h : ℝ≥0) (hh : 0 < h) {a : Ω → ℝ}
    (am : @Measurable Ω ℝ (past W s) _ a) (alo : ∀ ω, 0 ≤ a ω) (ahi : ∀ ω, a ω ≤ 1)
    {f : ℝ → ℂ} (fc : Continuous f) {F : ℝ} (F0 : 0 ≤ F) (fb : ∀ x, ‖f x‖ ≤ F) :
    (∫ ω, a ω • f (position W m b y ((s : ℝ) + (h : ℝ)) ω) ∂P) =
      ∫ ω,
        ∫ z,
          a ω • f (position W m b y (s : ℝ) ω + displacement m b h z) ∂gaussianReal 0 1 ∂P := by
  let D := fun ω => (Real.sqrt (h : ℝ))⁻¹ * (W (s + h) ω - W s ω)
  let X := position W m b y (s : ℝ)
  let U (ω : Ω) : ℝ × ℝ := (a ω, X ω)
  have up : @Measurable Ω (ℝ × ℝ) (past W s) _ U :=
    am.prodMk (measurable_past_position le_rfl m b y)
  have um : Measurable U := up.mono (past_le Wm s) le_rfl
  obtain ⟨lawD, indD⟩ := nativeCellStandardIncrement B s h hh
  have dm : Measurable D := by exact measurable_const.mul ((Wm (s + h)).sub (Wm s))
  have ind : IndepFun U D P :=
    (IndepFun_iff_Indep _ _ _).2
      (indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).1 indD) up.comap_le)
  have law : HasLaw (fun ω => (U ω, D ω)) ((Measure.map U P).prod (gaussianReal 0 1)) P := by
    refine ⟨(um.prodMk dm).aemeasurable, ?_⟩
    rw [ind.map_prod_eq_prod_map_map um.aemeasurable dm.aemeasurable, lawD.map_eq]
  let ψ (p : (ℝ × ℝ) × ℝ) : ℂ := (min 1 (max 0 p.1.1)) • f (p.1.2 + displacement m b h p.2)
  have ψm : Measurable ψ := by
    unfold ψ displacement
    fun_prop
  have ψi : Integrable ψ ((Measure.map U P).prod (gaussianReal 0 1)) := by
    apply (integrable_const F).mono' ψm.aestronglyMeasurable
    exact
      Eventually.of_forall fun p => by
        have h0 : 0 ≤ min 1 (max 0 p.1.1) := le_min zero_le_one (le_max_left _ _)
        dsimp only [ψ]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
        exact
          (mul_le_mul_of_nonneg_left (fb _) h0).trans
            (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (max 0 p.1.1)) F0)
  have hpoint (ω : Ω) :
    X ω + displacement m b h (D ω) = position W m b y ((s : ℝ) + (h : ℝ)) ω := by
    have e : ((s : ℝ) + (h : ℝ)).toNNReal = s + h := by
      rw [← NNReal.coe_add, Real.toNNReal_coe]
    have root0 : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hh)).ne'
    simp only [X, position, displacement, D, Real.toNNReal_coe, e]
    field_simp
    ring
  have hL := law.integral_comp ψm.aestronglyMeasurable
  rw [integral_prod ψ ψi] at hL
  have inner :
    AEStronglyMeasurable (fun u : ℝ × ℝ => ∫ z, ψ (u, z) ∂gaussianReal 0 1)
      (Measure.map U P) :=
    ψm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [integral_map um.aemeasurable inner] at hL
  simpa only [Function.comp_def, ψ, U, min_eq_right (ahi _), max_eq_right (alo _),
    hpoint] using hL

end C201.AppendixB.CellKilling
