/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Order.SupIndep

/-! # Reindexing an independent family by its own range

Generic lattice lemmas used by the `ULift` transfer files: an `iSupIndep` family `f : ι → α`,
indexed by an arbitrary (possibly huge) type `ι`, can be reindexed by `Set.range f`, which lives
in `α`'s own universe, without changing independence or the supremum. (Repeated values of an
independent family are necessarily `⊥`, so collapsing them loses nothing.) -/

@[expose] public section



namespace DartLean

variable {ι α : Type*} [CompleteLattice α] {f : ι → α}

/-- An independent family stays independent when reindexed by its own range. -/
theorem iSupIndep.range_val (h : iSupIndep f) : iSupIndep (fun p : Set.range f => (p : α)) :=
  (sSupIndep_iff _).mp h.sSupIndep_range

/-- Reindexing a family by its own range does not change its supremum. -/
theorem iSup_range_val (f : ι → α) : (⨆ p : Set.range f, (p : α)) = ⨆ i, f i :=
  iSup_range' id f

end DartLean
