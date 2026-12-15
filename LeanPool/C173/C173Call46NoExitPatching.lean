/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Patch exact local laws on increasing no-exit sets -/
@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace C173.Call46

/-- Exact local tilt identities on a measurable increasing cover stitch
into a global density. There is no presumed mass for the global density,
and no uniform bound as the no-exit sets grow. -/
theorem withDensity_eq_of_no_exit_cover {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (E : ℕ → Set X) (r : X → ℝ≥0∞) (rLocal : ℕ → X → ℝ≥0∞)
    (hE : ∀ n, MeasurableSet (E n)) (hMono : Monotone E) (hCover : ⋃ n, E n = univ)
    (hSeat : ∀ n x, x ∈ E n → rLocal n x = r x)
    (hLocal : ∀ n, ν.restrict (E n) = (μ.withDensity (rLocal n)).restrict (E n)) :
    ν = μ.withDensity r := by
  have hr (n : ℕ) : ν.restrict (E n) = (μ.withDensity r).restrict (E n) := by
    rw [hLocal n, restrict_withDensity (hE n), restrict_withDensity (hE n)]
    apply withDensity_congr_ae
    exact (ae_restrict_mem (hE n)).mono (fun x hx ↦ hSeat n x hx)
  ext s hs
  have hm : Monotone (fun n ↦ s ∩ E n) := fun _ _ h _ hx ↦ ⟨hx.1, hMono h hx.2⟩
  have he : (⋃ n, s ∩ E n) = s := by rw [← inter_iUnion, hCover, inter_univ]
  have hside (n : ℕ) : ν (s ∩ E n) = (μ.withDensity r) (s ∩ E n) := by
    have h := congrArg (fun q : Measure X ↦ q s) (hr n)
    simpa only [Measure.restrict_apply hs] using h
  calc
    ν s = ν (⋃ n, s ∩ E n) := congrArg (fun t : Set X ↦ ν t) he.symm
    _ = ⨆ n, ν (s ∩ E n) := hm.measure_iUnion
    _ = ⨆ n, (μ.withDensity r) (s ∩ E n) := by simp only [hside]
    _ = (μ.withDensity r) (⋃ n, s ∩ E n) := (hm.measure_iUnion (μ := μ.withDensity r)).symm
    _ = (μ.withDensity r) s := congrArg (fun t : Set X ↦ (μ.withDensity r) t) he

end C173.Call46
