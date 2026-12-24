/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.HaarSwap

/-! # Local control of right translations without assuming unimodularity -/

@[expose] public section

open MeasureTheory Measure Metric Set Real
namespace LiYau
open FormData.IsDirichlet
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsIsometricSMul X X] {μ : Measure X} [μ.IsHaarMeasure] {c r R : ℝ}

/-- Uniform comparison of integrals under right translations by nearby group elements. -/
def RightControl (μ : Measure X) (r c : ℝ) : Prop :=
  ∀ x : X, dist 1 x ≤ r → ∀ f : X → ℝ, Integrable f μ → (∀ᵐ z ∂μ, 0 ≤ f z) →
    Integrable (fun z => f (z*x)) μ ∧ (∫ z, f (z*x) ∂μ) ≤ c * ∫ z, f z ∂μ

omit [IsIsometricSMul X X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [μ.IsHaarMeasure] in
theorem right_control_one [μ.IsMulRightInvariant] : RightControl μ r 1 := by
  intro x _ f i _
  exact ⟨i.comp_mul_right x,by rw [integral_mul_right_eq_self,one_mul]⟩

theorem right_control (k : μ (ball 1 r) < ⊤) (Dbl : VolumeBound μ R c)
    (hr : 0 < r) (j : r ≤ R) (hc : 1 ≤ c) : RightControl μ r c := by
  intro x hx f i p
  let b : ENNReal := (Measure.map (· * x) μ).haarScalarFactor μ
  have e : Measure.map (· * x) μ = b • μ :=
    isMulLeftInvariant_eq_smul (Measure.map (· * x) μ) μ
  have t : b ≤ ENNReal.ofReal c := by
    have u : (fun y => y*x) ⁻¹' ball 1 r ⊆ ball 1 (2*r) := by
      intro y hy
      have q := dist_mul_left y 1 x
      rw [mul_one] at q
      change y*x ∈ ball 1 r at hy
      rw [mem_ball]
      linarith [mem_ball.mp hy,dist_triangle y (y*x) 1]
    have g := (measure_mono u).trans (Dbl 1 r hr j)
    rw [← Measure.map_apply (show Measurable (fun y : X => y*x) by fun_prop)
      measurableSet_ball,e,smul_apply,smul_eq_mul] at g
    exact (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ _ hr).ne' k.ne).mp g
  have l : Integrable f (Measure.map (· * x) μ) := by
    rw [e]
    exact i.smul_measure (t.trans_lt ENNReal.ofReal_lt_top).ne
  have m : Measurable (fun y : X => y*x) := by fun_prop
  refine ⟨l.comp_measurable m,?_⟩
  rw [← integral_map m.aemeasurable l.aestronglyMeasurable,e,integral_smul_measure,smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg_of_ae p)
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hc)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top t

end LiYau
