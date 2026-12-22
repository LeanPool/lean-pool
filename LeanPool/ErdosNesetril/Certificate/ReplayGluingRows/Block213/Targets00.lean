/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 213. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block213.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block213


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, ⟨4, 30, 1, 2, #[2, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, ⟨4, 31, 1, 3, #[0, 0, 2, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block213
end

/- EN.Certificate.ReplayGluingRows.Block218.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block218


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 1, 1]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, ⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block218
end

/- EN.Certificate.ReplayGluingRows.Block224.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block224


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 3, #[0, 0, 1, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block224
end

/- EN.Certificate.ReplayGluingRows.Block228.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block228


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, ⟨4, 30, 1, 2, #[2, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, ⟨4, 31, 1, 3, #[0, 0, 2, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block228
end

/- EN.Certificate.ReplayGluingRows.Block235.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block235


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, ⟨4, 30, 1, 2, #[2, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, ⟨4, 31, 1, 3, #[0, 0, 2, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block235
end

/- EN.Certificate.ReplayGluingRows.Block237.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block237


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 3, #[0, 0, 1, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block237
end

/- EN.Certificate.ReplayGluingRows.Block252.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block252


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 1, 1]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, ⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block252
end

/- EN.Certificate.ReplayGluingRows.Block257.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block257


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 3, #[0, 0, 1, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block257
end

/- EN.Certificate.ReplayGluingRows.Block260.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block260


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, ⟨4, 30, 1, 2, #[2, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, ⟨4, 31, 1, 3, #[0, 0, 2, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block260
end

/- EN.Certificate.ReplayGluingRows.Block266.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block266


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 3, #[0, 0, 1, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block266
end

/- EN.Certificate.ReplayGluingRows.Block269.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block269


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, ⟨4, 30, 1, 2, #[2, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, ⟨4, 31, 1, 3, #[0, 0, 2, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block269
end

/- EN.Certificate.ReplayGluingRows.Block277.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block277


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch0 : targetPart0.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch0 k hk))⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 3, #[0, 0, 1, 0]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch1 : targetPart1.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch1 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block277
end
