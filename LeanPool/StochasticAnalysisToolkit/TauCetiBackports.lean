/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Probability.Process.Stopping

/-!
# Tau Ceti lemmas missing from the pinned Tau Ceti

Lemmas that Tau Ceti main has and that the Tau Ceti revision pinned by Lean Pool does not. Several
files of this project used private copies of them; this module keeps a single copy of each.

* `TauCetiBackports.MeasureTheory.isStoppingTime_top`: Tau Ceti main's
  `MeasureTheory.isStoppingTime_top`, in `TauCeti/Probability/Process/Stopping.lean`.
* `TauCetiBackports.MeasureTheory.IsStoppingTime.piecewise_top`: Tau Ceti main's
  `MeasureTheory.IsStoppingTime.piecewise_top`, in `TauCeti/Probability/Process/Stopping.lean`.
* `TauCetiBackports.IsCadlag.stoppedProcess`: Tau Ceti main's `IsCadlag.stoppedProcess`, in
  `TauCeti/Probability/Process/Stopping.lean`. Tau Ceti main asks for an order-closed topology on
  the time set, this copy for an order topology; every use here is on `ℝ≥0`.
* `TauCetiBackports.WithTop.monotone_untopA_min_coe`: Tau Ceti main's
  `WithTop.monotone_untopA_min_coe`, in `TauCeti/Order/WithBot.lean`.

The statements are Tau Ceti main's, up to the remark above, and the proofs those of the former
private copies.

## Names

Each lemma has Tau Ceti main's name, inside the namespace `TauCetiBackports`. The names without
the prefix are not free: Lean Pool's `KLS` project declares its own public
`IsCadlag.stoppedProcess`, which `LeanPool.StochasticAnalysisToolkit.ProjectionExistence` imports,
and all four would clash with Tau Ceti once the pinned version has them.

## Removal

Delete this module at the Tau Ceti bump that brings these lemmas into the pinned version (Tau Ceti
has all four from its revision for Lean v4.37.0, 8da081f38). Its users then import the Tau Ceti
modules named above instead, and every use loses its `TauCetiBackports.` prefix.
-/

@[expose] public section

namespace TauCetiBackports

namespace MeasureTheory

open _root_.MeasureTheory

/-- The identically infinite time is a stopping time for any filtration. -/
theorem isStoppingTime_top {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ι mΩ) : IsStoppingTime ℱ (fun _ ↦ (⊤ : WithTop ι)) :=
  fun _ ↦ by simp

/-- Restricting a stopping time `τ` to an event `s` known at `τ` (setting it to `⊤` on the
complement) produces a stopping time: `{τ_s ≤ i} = s ∩ {τ ≤ i}`. -/
theorem IsStoppingTime.piecewise_top {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} {s : Set Ω} [DecidablePred (· ∈ s)]
    (hτ : IsStoppingTime ℱ τ) (hs : MeasurableSet[hτ.measurableSpace] s) :
    IsStoppingTime ℱ (s.piecewise τ (fun _ ↦ ⊤)) := by
  intro i
  have he : {ω | s.piecewise τ (fun _ ↦ (⊤ : WithTop ι)) ω ≤ i} = s ∩ {ω | τ ω ≤ i} := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [he]
  exact hs.2 i

end MeasureTheory

/-- A càdlàg path stopped at any random time is càdlàg. No measurability or stopping-time
assumption is made on the random time. -/
theorem IsCadlag.stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω}
    (hX : IsCadlag (X · ω)) :
    IsCadlag (MeasureTheory.stoppedProcess X τ · ω) where
  isRightContinuous t := (hX.isRightContinuous t).stoppedProcess
  tendsto_nhdsLT t := by
    cases hτ : τ ω with
    | top =>
      simpa only [MeasureTheory.stoppedProcess, hτ, min_top_right, WithTop.untopA,
        WithTop.untopD_coe] using hX.tendsto_nhdsLT t
    | coe u =>
      by_cases htu : t ≤ u
      · obtain ⟨l, hl⟩ := hX.tendsto_nhdsLT t
        refine ⟨l, hl.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        refine (MeasureTheory.stoppedProcess_eq_of_le ?_).symm
        rw [hτ]
        exact_mod_cast hs.le.trans htu
      · refine ⟨X u ω, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge htu)] with s hs
        rw [MeasureTheory.stoppedProcess_eq_of_ge (by rw [hτ]; exact_mod_cast hs.1.le), hτ]
        rfl

/-- Unwrapping the truncation `min (s : WithTop α) τ` via `WithTop.untopA` is monotone in `s`. -/
theorem WithTop.monotone_untopA_min_coe {α : Type*} [LinearOrder α] [Nonempty α]
    (τ : WithTop α) : Monotone fun s : α ↦ (min (s : WithTop α) τ).untopA := by
  intro s s' hss'
  cases τ with
  | top => simpa only [min_top_right, WithTop.untopA, WithTop.untopD_coe] using hss'
  | coe u =>
    simp only [← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    exact min_le_min_right u hss'

end TauCetiBackports
