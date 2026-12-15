/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualCommonQuota
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16ActualOriginalTheorem2
import LeanPool.FermiWindowDepletion.C181Broader.Eq50NativeOriginalCountMonotone

/-! # Cor3 Actual Count Readback -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology

namespace C181Broader

/-- The exact count and lower-tail actions of any actual original ordered
determinantal realization equal the canonical Corollary 3 action, for
every subtypical absolute quota including zero and every integer quota
sequence at all real radii. The equality uses the original measured
negative-field moment, not a changed law. -/
theorem cor3_actual_depletion_rate_observed {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty)
    (Ω : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)]
    (P : ∀ R, Measure (Ω R)) (S : ∀ R, Ω R → Finset (PhysicalSpace d))
    (hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S R ω).card) (P R))
    (law : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F))
    (k : ℝ → ℕ) {x : ℝ} (hx : 0 ≤ x) (hxν : x < volume.real A * volume.real F / (2 * Real.pi) ^ d)
    (hk : Tendsto (fun R : ℝ => (k R : ℝ) / R^d) atTop (𝓝 x)) :
    let ρ (R : ℝ) := Measure.map (fun ω => (S R ω).card) (P R)
    Tendsto (fun R : ℝ => -Real.log ((ρ R).real {k R}) / R^(d + 1)) atTop
      (𝓝 (cor3ActualDepletionRate A F x)) ∧
    Tendsto (fun R : ℝ => -Real.log ((ρ R).real (Iic (k R))) / R^(d + 1)) atTop
      (𝓝 (cor3ActualDepletionRate A F x)) := by
  intro ρ
  obtain ⟨_, h, _, _, _, _, _, _, _, _, _, _, _, hCount, hObs, hDual, _, _, _, _, _, _⟩ :=
    eq16_actual_original_theorem2 hd A F hA hF cA cF iA iF Ω P S hS law
  have e (u : ℝ) (hu : 0 ≤ u) : cor3ActualPressure A F u = eq16NativeNegativePressure h u := by
    have hT : Tendsto (fun R : ℝ => -Real.log (eq10AngularSeries F (R • A)
        (Real.exp (-u * R))) / R^(d + 1)) atTop (𝓝 (eq16NativeNegativePressure h u)) := by
      apply (hObs u hu).congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hM := eq50_native_original_moment_series_eq_count A F hA hF (-u) R
        (P R) (S R) (hS R hR) (law R hR)
      change eq10AngularSeries F (R • A) (Real.exp (-u * R)) =
        ∫ n : ℕ, Real.exp (-u * R * (n : ℝ)) ∂ρ R at hM
      rw [hM]
    exact hT.limUnder_eq
  have heq : ((fun u => cor3ActualPressure A F u-u * x) '' Ici 0) =
      ((fun u => eq16NativeNegativePressure h u-u * x) '' Ici 0) :=
    image_congr (fun u hu => congrArg (fun p => p-u * x) (e u hu))
  have hI : cor3ActualDepletionRate A F x = eq15NativeDepletionRate h x := by
    unfold cor3ActualDepletionRate
    rw [heq]
    exact (hDual x hx).csSup_eq ⟨eq16NativeNegativePressure h 0-0 * x, 0, le_rfl, rfl⟩
  rw [hI]
  exact hCount k hx hxν hk

end C181Broader
