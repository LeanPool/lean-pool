/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Det.Window
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.FPPFluctuations.Curvature.Upper.Det.Deterministic
import LeanPool.FPPFluctuations.Lattice.ScBal.Moments
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Algebra.Order.Floor.Ring

/-! Approximation of two field evaluations by independent window costs (pl:1172–1174). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory ProbabilityTheory
  Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
private theorem upper_det_shift_continuous_eval (z : Plane) : Continuous (fun f : Field => f z) :=
  continuous_eval.comp (continuous_id.prodMk continuous_const)

local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

private theorem upper_det_rounded_shift (w L : ℝ) (hw : 0 < w) (hL : 0 < L) :
    let m : ℤ := ⌈4 * L * w⌉
    2 * L < (m : ℝ) / w ∧ |4 * L - (m : ℝ) / w| ≤ 1 / w := by
  dsimp only
  have hlo : 4 * L ≤ (⌈4 * L * w⌉ : ℝ) / w :=
    (le_div_iff₀ hw).mpr (Int.le_ceil _)
  have hhi : (⌈4 * L * w⌉ : ℝ) / w < 4 * L + 1 / w := by
    apply (div_lt_iff₀ hw).mpr
    rw [add_mul, div_mul_cancel₀ _ hw.ne']
    exact Int.ceil_lt_add_one _
  refine ⟨(show 2 * L < 4 * L by linarith only [hL]).trans_le hlo, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith only [hhi]

private theorem upper_det_shift_error
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1))
    (hP : IsIIDWeights P F) (b : UpperZeroFrame) (μ : PtNorm 1) (hw : 0 < b.gridWidth)
    (φ : Fin 2 → ℝ → ℝ) (U : Config 1 → Field) (hU : Measurable U)
    (hpen : ∀ᵐ ω ∂P, ∀ z, b.penalized μ φ ω z = (U ω z : EReal))
    (K : ℝ≥0) (hLip : ∀ᵐ ω ∂P, LipschitzWith K (U ω : Plane → ℝ))
    (z : Plane) (L ε : ℝ) (hL : 0 < L)
    (hsize : (K : ℝ) * ‖(diag : Plane)‖ / b.gridWidth ≤ ε)
    (hloc : P {ω | b.windowCost μ φ z L ω ≠ (U ω z : EReal)} ≤ ENNReal.ofReal ε) :
    let shift : Vertex 1 := corVtx b.chart 0 ⌈4 * L * b.gridWidth⌉
    P {ω | ε < |Real.arctan (U ω (z + (4 * L) • diag)) -
      Real.arctan (b.windowCost μ φ z L (translate shift ω)).toReal|} ≤ ENNReal.ofReal ε := by
  dsimp only
  let m : ℤ := ⌈4 * L * b.gridWidth⌉
  let τ := translate (corVtx b.chart 0 m)
  let E := {ω | b.windowCost μ φ z L ω ≠ (U ω z : EReal)}
  have hmE : MeasurableSet E := (measurableSet_eq_fun
    (upper_det_measurable_windowCost b μ φ z L)
    (((upper_det_shift_continuous_eval z).measurable.comp hU).coe_real_ereal)).compl
  have hτ : MeasurePreserving τ P P := IsIIDWeights.measurePreserving_translate hP _
  have hτpen := hτ.quasiMeasurePreserving.ae hpen
  refine (measure_mono_ae (t := τ ⁻¹' E) ?_).trans ?_
  · filter_upwards [hpen, hτpen, hLip] with ω hω hτω hLω
    intro hbad
    by_contra hgood
    have hgood' : b.windowCost μ φ z L (τ ω) = (U (τ ω) z : EReal) :=
      not_not.mp hgood
    have he := upper_det_penalized_translate b μ φ z ω m
    rw [hτω, hω, EReal.coe_eq_coe_iff] at he
    change ε < |Real.arctan (U ω (z + (4 * L) • diag)) -
      Real.arctan (b.windowCost μ φ z L (τ ω)).toReal| at hbad
    rw [hgood', EReal.toReal_coe, he] at hbad
    have hLip' := sc_bal_arctan_lipschitz.comp hLω
    have hd := hLip'.dist_le_mul (z + (4 * L) • diag) (z + ((m : ℝ) / b.gridWidth) • diag)
    change dist (Real.arctan (U ω _)) (Real.arctan (U ω _)) ≤ _ at hd
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs] at hd
    have hr := (upper_det_rounded_shift (b.gridWidth) L hw hL).2
    exact hbad.not_ge (hd.trans (by
      push_cast
      rw [one_mul]
      calc
        _ ≤ (K : ℝ) * (1 / b.gridWidth * ‖(diag : Plane)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) K.coe_nonneg
        _ = (K : ℝ) * ‖(diag : Plane)‖ / b.gridWidth := by ring
        _ ≤ ε := hsize))
  · rwa [hτ.measure_preimage hmE.nullMeasurableSet]

theorem upper_det_deterministic_of_windows
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (c : ℕ → UpperZeroFrame) (μ : PtNorm 1) (φ : ℕ → Fin 2 → ℝ → ℝ)
    (hw : Tendsto (fun j => (c j).gridWidth) atTop atTop)
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j))
    (hpen : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z, (c j).penalized μ (φ j) ω z = (U j ω z : EReal))
    (K : ℝ≥0) (hLip : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, LipschitzWith K (U j ω : Plane → ℝ))
    (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ))
    (hinv : ∀ᵐ f ∂(Λ : Measure Field), ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z)
    (hloc : ∀ (z : Plane) (ε : ℝ), 0 < ε → ∃ L > (0 : ℝ), ∀ᶠ j in atTop,
      P {ω | (c j).windowCost μ (φ j) z L ω ≠ (U j ω z : EReal)} ≤ ENNReal.ofReal ε) :
    ∃ f₀ : Field, ∀ᵐ f ∂(Λ : Measure Field), f = f₀ := by
  apply upper_det_limit_deterministic P U hU Λ hlim hinv
  intro z ε hε
  obtain ⟨L, hL, hLbd⟩ := hloc z ε hε
  refine ⟨4 * L, ?_⟩
  filter_upwards [hLbd, hpen, hLip, hw.eventually_gt_atTop 0, hw.eventually_ge_atTop ((K : ℝ) *
    ‖(diag : Plane)‖ / ε)]
    with j hlocj hpenj hLipj hwpos hwj
  let W := (c j).windowCost μ (φ j) z L
  let m : ℤ := ⌈4 * L * (c j).gridWidth⌉
  let τ := translate (corVtx (c j).chart 0 m)
  let g : EReal → ℝ := Real.arctan ∘ EReal.toReal
  have hg : Measurable g := Real.continuous_arctan.measurable.comp measurable_ereal_toReal
  have hW : Measurable W := upper_det_measurable_windowCost _ _ _ _ _
  have hb (r : EReal) : |g r| ≤ 2 := sc_bal_abs_arctan_le _
  have hind := upper_det_indep_windowCost F P hP (c j) μ (φ j) z L m
    (upper_det_rounded_shift _ _ hwpos hL).1
  refine ⟨g ∘ W, g ∘ W ∘ τ, hg.comp hW, hg.comp (hW.comp (measurable_translate _)),
    fun _ => hb _, fun _ => hb _, hind.comp hg hg, ?_, ?_⟩
  · refine (measure_mono (t := {ω | W ω ≠ (U j ω z : EReal)}) ?_).trans hlocj
    intro ω hω
    by_contra heq
    have he : W ω = (U j ω z : EReal) := not_not.mp heq
    change ε < |Real.arctan (U j ω z) - Real.arctan (W ω).toReal| at hω
    rw [he, EReal.toReal_coe, sub_self, abs_zero] at hω
    exact hε.not_gt hω
  · apply upper_det_shift_error F P hP (c j) μ hwpos (φ j) (U j) (hU j) hpenj K hLipj z L ε hL
      _ hlocj
    exact (div_le_iff₀ hwpos).mpr
      (by simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hwj)

end FPPCurvature
