/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Smooth loads in the dual of the zero-trace space
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- On a set of finite measure, a Dirichlet smooth test times an `Lᵖ(Ω)` class is integrable. -/
theorem integrable_smooth_load_mul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) {f : (Fin n → ℝ) → ℝ}
    (hf : Problem.dirichlet.IsSmoothTest Ω f) {p : ℝ} [Fact (1 ≤ p)]
    (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (fun x => f x * u x) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ
  obtain ⟨B, hB⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2.1
  have hui : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp u).integrable (ENNReal.one_le_ofReal.2 (Fact.out : (1 : ℝ) ≤ p))
  exact hui.bdd_mul (c := B) hf.1.continuous.aestronglyMeasurable (ae_of_all _ hB)

/-- On a set of finite measure, the `L¹(Ω)` norm is bounded by a multiple of the `Lᵖ(Ω)` norm. -/
theorem exists_integral_abs_le_Lp_norm {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) (p : ℝ) [Fact (1 ≤ p)] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))),
      ∫ x in (Ω : Set (Fin n → ℝ)), |u x| ≤ K * ‖u‖ := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  set c := volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^
    (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) with hc_def
  have hc : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ ?_
    · rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith), sub_nonneg,
        div_le_div_iff_of_pos_left one_pos (by linarith) one_pos]
      exact hp1
    · rw [Measure.restrict_apply_univ]
      exact hΩ
  refine ⟨c.toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    (p := 1) (q := ENNReal.ofReal p) (ENNReal.one_le_ofReal.2 hp1) (Lp.aestronglyMeasurable u)
  have h2 : ∫ x in (Ω : Set (Fin n → ℝ)), |u x| =
      (eLpNorm u 1 (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
    rfl
  rw [h2, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) hc) h1

/-- The load `w ↦ ∫_Ω f w` of a Dirichlet smooth test `f` is continuous on `W^{1,p}_0(Ω)` when
`Ω` has finite measure. -/
theorem exists_dual_of_smooth_load {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) (p : ℝ) [Fact (1 ≤ p)] {f : (Fin n → ℝ) → ℝ}
    (hf : Problem.dirichlet.IsSmoothTest Ω f) :
    ∃ F : StrongDual ℝ (zeroTraceSubspace Ω p), ∀ w : zeroTraceSubspace Ω p,
      F w = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (w : SobolevSpace Ω p).value x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  obtain ⟨B, hB⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨K, hK0, hK⟩ := exists_integral_abs_le_Lp_norm hΩ p
  let L : zeroTraceSubspace Ω p →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∫ x in (Ω : Set (Fin n → ℝ)), f x * (w : SobolevSpace Ω p).value x
      map_add' := fun w w' => by
        have hv : ((w + w' : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value =
            (w : SobolevSpace Ω p).value + (w' : SobolevSpace Ω p).value := rfl
        rw [hv, ← integral_add (integrable_smooth_load_mul hΩ hf _) (integrable_smooth_load_mul
            hΩ hf _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (w : SobolevSpace Ω p).value
          (w' : SobolevSpace Ω p).value] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c w => by
        have hv : ((c • w : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value =
            c • (w : SobolevSpace Ω p).value := rfl
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [hv, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (w : SobolevSpace Ω p).value] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
  refine ⟨L.mkContinuous (B * K) fun w => ?_, fun w => rfl⟩
  have hui : Integrable (w : SobolevSpace Ω p).value (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp _).integrable (ENNReal.one_le_ofReal.2 hp1)
  calc ‖L w‖ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), B * |(w : SobolevSpace Ω p).value x| :=
        norm_integral_le_of_norm_le (hui.abs.const_mul B) (ae_of_all _ fun x => by
          rw [norm_mul, Real.norm_eq_abs (((w : SobolevSpace Ω p).value : _ → ℝ) x)]
          exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))
    _ = B * ∫ x in (Ω : Set (Fin n → ℝ)), |(w : SobolevSpace Ω p).value x| :=
        integral_const_mul _ _
    _ ≤ B * (K * ‖(w : SobolevSpace Ω p).value‖) := mul_le_mul_of_nonneg_left (hK _) hB0
    _ ≤ B * (K * ‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sobolev_norm_value_le _) hK0) hB0
    _ = B * K * ‖w‖ := by ring

end

end PLaplace

end
