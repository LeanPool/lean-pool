/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Classes
public import LeanPool.Freely290.Candidate27Grouped4930Genus1ColumnBasis2MergedWindows000
public import LeanPool.Freely290.Candidate27Grouped4930Genus1ColumnBasis2MergedWindows192
public import LeanPool.Freely290.Candidate27Grouped4930Genus1ColumnBasis2MergedWindows384

/-! # Candidate 27 kernel grouped 4930 genus 1 column set 2

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 4930 genus 1 column set 2
base genus certificate.
-/
abbrev candidate27KernelGrouped4930Genus1ColumnSet2Base :=
  candidate27Grouped4930Genus1ColumnBasis2Base
/-- The residue or lattice data checked by the candidate 27 kernel grouped 4930 genus 1 column set 2
cols genus certificate.
-/
abbrev candidate27KernelGrouped4930Genus1ColumnSet2Cols :=
  candidate27Grouped4930Genus1ColumnBasis2Cols
private theorem candidate27KernelGrouped4930Genus1ColumnSet2Partition :
    (candidate27KernelGrouped4930Genus1Factor29ClassesGroup 2) =
      candidate27Grouped4930Genus1ColumnBasis2MergedW0 ++
                                                            candidate27Grouped4930Genus1ColumnBasis2MergedW16 ++
                                                          candidate27Grouped4930Genus1ColumnBasis2MergedW32 ++
                                                        candidate27Grouped4930Genus1ColumnBasis2MergedW48 ++
                                                      candidate27Grouped4930Genus1ColumnBasis2MergedW64 ++
                                                    candidate27Grouped4930Genus1ColumnBasis2MergedW80 ++
                                                  candidate27Grouped4930Genus1ColumnBasis2MergedW96 ++
                                                candidate27Grouped4930Genus1ColumnBasis2MergedW112 ++
                                              candidate27Grouped4930Genus1ColumnBasis2MergedW128 ++
                                            candidate27Grouped4930Genus1ColumnBasis2MergedW144 ++
                                          candidate27Grouped4930Genus1ColumnBasis2MergedW160 ++
                                        candidate27Grouped4930Genus1ColumnBasis2MergedW176 ++
                                      candidate27Grouped4930Genus1ColumnBasis2MergedW192 ++
                                    candidate27Grouped4930Genus1ColumnBasis2MergedW208 ++
                                  candidate27Grouped4930Genus1ColumnBasis2MergedW224 ++
                                candidate27Grouped4930Genus1ColumnBasis2MergedW240 ++
                              candidate27Grouped4930Genus1ColumnBasis2MergedW256 ++
                            candidate27Grouped4930Genus1ColumnBasis2MergedW272 ++
                          candidate27Grouped4930Genus1ColumnBasis2MergedW288 ++
                        candidate27Grouped4930Genus1ColumnBasis2MergedW304 ++
                      candidate27Grouped4930Genus1ColumnBasis2MergedW320 ++
                    candidate27Grouped4930Genus1ColumnBasis2MergedW336 ++
                  candidate27Grouped4930Genus1ColumnBasis2MergedW352 ++
                candidate27Grouped4930Genus1ColumnBasis2MergedW368 ++
              candidate27Grouped4930Genus1ColumnBasis2MergedW384 ++
            candidate27Grouped4930Genus1ColumnBasis2MergedW400 ++
          candidate27Grouped4930Genus1ColumnBasis2MergedW416 ++
        candidate27Grouped4930Genus1ColumnBasis2MergedW432 :=
  by rfl
theorem candidate27KernelGrouped4930Genus1ColumnSet2Common :
    (candidate27KernelGrouped4930Genus1Factor29ClassesGroup 2).all
        (fun c ↦
          (candidate27KernelGrouped4930Genus1ColumnSet2Base &&& c) ==
            candidate27KernelGrouped4930Genus1ColumnSet2Base) =
      true :=
  by
  rw [candidate27KernelGrouped4930Genus1ColumnSet2Partition]
  simp only [List.all_append, candidate27Grouped4930Genus1ColumnBasis2MergedW0Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW16Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW32Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW48Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW64Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW80Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW96Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW112Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW128Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW144Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW160Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW176Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW192Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW208Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW224Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW240Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW256Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW272Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW288Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW304Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW320Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW336Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW352Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW368Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW384Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW400Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW416Common,
    candidate27Grouped4930Genus1ColumnBasis2MergedW432Common, Bool.true_and]
theorem candidate27KernelGrouped4930Genus1ColumnSet2Enough :
    (candidate27KernelGrouped4930Genus1Factor29ClassesGroup 2).all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27KernelGrouped4930Genus1ColumnSet2Cols
                c)) =
      true :=
  by
  rw [candidate27KernelGrouped4930Genus1ColumnSet2Partition]
  simp only [List.all_append, candidate27Grouped4930Genus1ColumnBasis2MergedW0Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW16Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW32Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW48Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW64Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW80Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW96Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW112Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW128Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW144Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW160Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW176Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW192Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW208Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW224Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW240Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW256Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW272Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW288Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW304Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW320Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW336Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW352Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW368Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW384Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW400Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW416Enough,
    candidate27Grouped4930Genus1ColumnBasis2MergedW432Enough, Bool.true_and]

end Freely290
