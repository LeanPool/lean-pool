/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Kingman
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-!
# Radial limits of passage times

For i.i.d. weights, the passage times `T(0, n z)` along a nonzero lattice direction `z` form a
subadditive process for the ergodic lattice shift by `z`. If `T(0, z)` is integrable, Kingman's
theorem gives `T(0, n z) / n → ⨅ n, E T(0, (n + 1) z) / (n + 1)` almost surely.

We also transport the triangle inequality, the symmetry and the measurability of passage times
from FPP-variance through the bridge.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Shape

theorem passageTime_triangle (ω : Config) (u v w : ℤ × ℤ) :
    passageTime ω u w ≤ passageTime ω u v + passageTime ω v w := by
  rw [Bridge.passageTime_eq, Bridge.passageTime_eq, Bridge.passageTime_eq]
  exact CurvatureVariance.Infra.FPP.passageTime_triangle _ _ _ _

theorem passageTime_symm (ω : Config) (u v : ℤ × ℤ) :
    passageTime ω u v = passageTime ω v u := by
  rw [Bridge.passageTime_eq, Bridge.passageTime_eq]
  exact CurvatureVariance.Infra.FPP.passageTime_symm _ _ _

theorem measurable_passageTime (u v : ℤ × ℤ) :
    Measurable fun ω : Config ↦ passageTime ω u v := by
  have h : (fun ω : Config ↦ passageTime ω u v) = (fun ω ↦
      CurvatureVariance.passageTime ω (Bridge.toVertex u) (Bridge.toVertex v)) ∘
        Bridge.configEquiv := by
    funext ω
    exact Bridge.passageTime_eq ω u v
  rw [h]
  exact (CurvatureVariance.Infra.FPP.measurable_passageTime _ _).comp
    Bridge.configEquiv.measurable

theorem measurable_passageTime_real (u v : ℤ × ℤ) :
    Measurable fun ω : Config ↦ (passageTime ω u v : ℝ) :=
  (measurable_passageTime u v).coe_nnreal_real

/-- The shift of configurations by the lattice vector `v`. -/
noncomputable abbrev shift (v : ℤ × ℤ) : Config ≃ᵐ Config := compEquiv ℝ≥0 (Bridge.edgeShift v)

theorem iterate_shift_apply (v : ℤ × ℤ) (n : ℕ) (ω : Config) :
    (⇑(shift v))^[n] ω = ω ∘ Bridge.edgeShift (n • v) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, id_eq, zero_nsmul, Bridge.edgeShift_zero]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Bridge.compEquiv_edgeShift_apply, succ_nsmul,
      Bridge.edgeShift_add]
    rfl

theorem passageTime_iterate_shift (v : ℤ × ℤ) (n : ℕ) (ω : Config) (x y : ℤ × ℤ) :
    passageTime ((⇑(shift v))^[n] ω) x y = passageTime ω (x + n • v) (y + n • v) := by
  rw [iterate_shift_apply, Bridge.passageTime_comp_edgeShift]

/-- The passage time along `n • z` is at most the Birkhoff sum of `T(0, z)` along the shift. -/
theorem passageTime_nsmul_le_birkhoffSum (z : ℤ × ℤ) (n : ℕ) (ω : Config) :
    (passageTime ω 0 (n • z) : ℝ) ≤
      birkhoffSum (⇑(shift z)) (fun ω ↦ (passageTime ω 0 z : ℝ)) n ω := by
  induction n with
  | zero =>
    simp only [zero_nsmul, birkhoffSum_zero_apply]
    have : passageTime ω 0 0 ≤ 0 := by
      have := Bridge.passageTime_eq ω 0 0
      rw [this]
      exact (CurvatureVariance.Infra.FPP.passageTime_le_walkCost _ SimpleGraph.Walk.nil).trans
        (by simp [CurvatureVariance.walkCost])
    exact_mod_cast this
  | succ n ih =>
    rw [birkhoffSum_succ_apply, passageTime_iterate_shift, zero_add]
    have h := passageTime_triangle ω 0 (n • z) ((n + 1) • z)
    rw [show z + n • z = (n + 1) • z by rw [succ_nsmul, add_comm]] at *
    have h' : (passageTime ω 0 ((n + 1) • z) : ℝ) ≤
        passageTime ω 0 (n • z) + passageTime ω (n • z) ((n + 1) • z) := by exact_mod_cast h
    linarith

/-- **Radial limits.** For i.i.d. weights and `z ≠ 0` with `T(0, z)` integrable,
`T(0, n z) / n` converges almost surely to `⨅ n, E T(0, (n + 1) z) / (n + 1)`. -/
theorem ae_tendsto_passageTime_div {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {z : ℤ × ℤ} (hz : z ≠ 0)
    (hi : Integrable (fun ω ↦ (passageTime ω 0 z : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (passageTime ω 0 (n • z) : ℝ) / n) atTop
      (𝓝 (⨅ n : ℕ, (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂P) / (n + 1))) := by
  have herg : Ergodic (⇑(shift z)) P := Bridge.ergodic_edgeShift hz hP
  have hmp : MeasurePreserving (⇑(shift z)) P P := herg.toMeasurePreserving
  have hg : ∀ n : ℕ, Integrable (fun ω ↦ (passageTime ω 0 (n • z) : ℝ)) P := fun n ↦
    (integrable_birkhoffSum hmp hi n).mono' (measurable_passageTime_real _ _).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact passageTime_nsmul_le_birkhoffSum z n ω)
  have hsub : ∀ n m : ℕ, ∀ᵐ ω ∂P, (passageTime ω 0 ((n + m) • z) : ℝ) ≤
      passageTime ω 0 (n • z) + passageTime ((⇑(shift z))^[n] ω) 0 (m • z) := fun n m ↦
    ae_of_all _ fun ω ↦ by
      rw [passageTime_iterate_shift, zero_add, add_comm (m • z), ← add_nsmul]
      exact_mod_cast passageTime_triangle ω 0 (n • z) ((n + m) • z)
  exact ae_tendsto_div_of_subadditive_of_ergodic (g := fun n ω ↦ (passageTime ω 0 (n • z) : ℝ))
    herg hg hsub ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (integral_nonneg fun ω ↦ NNReal.coe_nonneg _) (by positivity)⟩

end AhlbergHoffman.Shape
