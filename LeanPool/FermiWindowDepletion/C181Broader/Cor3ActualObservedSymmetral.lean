/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualQuotaDomains

/-! # Cor3 Actual Observed Symmetral -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology

namespace C181Broader

/-- Literal joint observed readback of original Corollary 3 Eq. (24).
The exact and lower-tail slopes use each body's own actual ordered
determinantal realization at the same absolute quota x. No equal-mean
assumption, no acceptance normalization, and no exclusion of x=0. -/
theorem cor3_actual_observed_symmetral_strict {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty)
    (hn : ¬∃ t : PhysicalSpace d, -F = (fun x => x + t) '' F)
    (Ω₁ Ω₂ : ℝ → Type*) [∀ R, MeasurableSpace (Ω₁ R)] [∀ R, MeasurableSpace (Ω₂ R)]
    (P₁ : ∀ R, Measure (Ω₁ R)) (S₁ : ∀ R, Ω₁ R → Finset (PhysicalSpace d))
    (P₂ : ∀ R, Measure (Ω₂ R)) (S₂ : ∀ R, Ω₂ R → Finset (PhysicalSpace d))
    (m₁ : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S₁ R ω).card) (P₁ R))
    (m₂ : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S₂ R ω).card) (P₂ R))
    (D₁ : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P₁ R) (S₁ R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F))
    (D₂ : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P₂ R) (S₂ R)
      (volume.restrict (R • A)) (eq10AngularCountKernel (cor3NativeSymmetral F)))
    (k₁ k₂ : ℝ → ℕ) {x : ℝ} (hx : 0 ≤ x) (hxν : x < volume.real A * volume.real F / (2 *
      Real.pi) ^ d)
    (t₁ : Tendsto (fun R : ℝ => (k₁ R : ℝ) / R^d) atTop (𝓝 x))
    (t₂ : Tendsto (fun R : ℝ => (k₂ R : ℝ) / R^d) atTop (𝓝 x)) :
    let ρ₁ (R : ℝ) := Measure.map (fun ω => (S₁ R ω).card) (P₁ R)
    let ρ₂ (R : ℝ) := Measure.map (fun ω => (S₂ R ω).card) (P₂ R)
    let I := cor3ActualDepletionRate A F x
    let J := cor3ActualDepletionRate A (cor3NativeSymmetral F) x
    I < J ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ₁ R).real {k₁ R}) / R^(d + 1)) atTop (𝓝 I) ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ₁ R).real (Iic (k₁ R))) / R^(d + 1)) atTop (𝓝 I) ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ₂ R).real {k₂ R}) / R^(d + 1)) atTop (𝓝 J) ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ₂ R).real (Iic (k₂ R))) / R^(d + 1)) atTop (𝓝 J) := by
  obtain ⟨_, _, _, _, _, _, hT, cT, iT⟩ := cor3_actual_reflect_and_symmetral_bodies F hF cF iF
  have subT := cor3_actual_symmetral_quota_in_both_domains hd A F hA cA iA hF cF iF hn hx hxν
  obtain ⟨a, b⟩ := cor3_actual_depletion_rate_observed hd A F hA cA iA hF cF iF Ω₁ P₁ S₁ m₁ D₁ k₁
    hx hxν t₁
  obtain ⟨c, e⟩ := cor3_actual_depletion_rate_observed hd A (cor3NativeSymmetral F)
    hA cA iA hT cT iT Ω₂ P₂ S₂ m₂ D₂ k₂ hx subT t₂
  exact ⟨cor3_actual_strict_common_quota hd A F hA cA iA hF cF iF hn hx hxν, a, b, c, e⟩

end C181Broader
