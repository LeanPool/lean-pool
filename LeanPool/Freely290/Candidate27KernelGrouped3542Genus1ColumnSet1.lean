/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate27KernelGrouped3542Genus1Classes
public import LeanPool.Freely290.Candidate27Grouped3542Genus1ColumnBasis1MergedWindows000
public import LeanPool.Freely290.Candidate27Grouped3542Genus1ColumnBasis1MergedWindows192

/-! # Candidate 27 kernel grouped 3542 genus 1 column set 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 column set 1
base genus certificate.
-/
abbrev candidate27KernelGrouped3542Genus1ColumnSet1Base :=
  candidate27Grouped3542Genus1ColumnBasis1Base
/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 column set 1
cols genus certificate.
-/
abbrev candidate27KernelGrouped3542Genus1ColumnSet1Cols :=
  candidate27Grouped3542Genus1ColumnBasis1Cols
private theorem candidate27KernelGrouped3542Genus1ColumnSet1Partition :
    (candidate27KernelGrouped3542Genus1Factor23ClassesGroup 1) =
      candidate27Grouped3542Genus1ColumnBasis1MergedW0 ++
                                        candidate27Grouped3542Genus1ColumnBasis1MergedW16 ++
                                      candidate27Grouped3542Genus1ColumnBasis1MergedW32 ++
                                    candidate27Grouped3542Genus1ColumnBasis1MergedW48 ++
                                  candidate27Grouped3542Genus1ColumnBasis1MergedW64 ++
                                candidate27Grouped3542Genus1ColumnBasis1MergedW80 ++
                              candidate27Grouped3542Genus1ColumnBasis1MergedW96 ++
                            candidate27Grouped3542Genus1ColumnBasis1MergedW112 ++
                          candidate27Grouped3542Genus1ColumnBasis1MergedW128 ++
                        candidate27Grouped3542Genus1ColumnBasis1MergedW144 ++
                      candidate27Grouped3542Genus1ColumnBasis1MergedW160 ++
                    candidate27Grouped3542Genus1ColumnBasis1MergedW176 ++
                  candidate27Grouped3542Genus1ColumnBasis1MergedW192 ++
                candidate27Grouped3542Genus1ColumnBasis1MergedW208 ++
              candidate27Grouped3542Genus1ColumnBasis1MergedW224 ++
            candidate27Grouped3542Genus1ColumnBasis1MergedW240 ++
          candidate27Grouped3542Genus1ColumnBasis1MergedW256 ++
        candidate27Grouped3542Genus1ColumnBasis1MergedW272 :=
  by rfl
theorem candidate27KernelGrouped3542Genus1ColumnSet1Common :
    (candidate27KernelGrouped3542Genus1Factor23ClassesGroup 1).all
        (fun c ↦
          (candidate27KernelGrouped3542Genus1ColumnSet1Base &&& c) ==
            candidate27KernelGrouped3542Genus1ColumnSet1Base) =
      true :=
  by
  rw [candidate27KernelGrouped3542Genus1ColumnSet1Partition]
  simp only [List.all_append, candidate27Grouped3542Genus1ColumnBasis1MergedW0Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW16Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW32Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW48Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW64Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW80Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW96Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW112Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW128Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW144Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW160Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW176Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW192Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW208Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW224Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW240Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW256Common,
    candidate27Grouped3542Genus1ColumnBasis1MergedW272Common, Bool.true_and]
theorem candidate27KernelGrouped3542Genus1ColumnSet1Enough :
    (candidate27KernelGrouped3542Genus1Factor23ClassesGroup 1).all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27KernelGrouped3542Genus1ColumnSet1Cols
                c)) =
      true :=
  by
  rw [candidate27KernelGrouped3542Genus1ColumnSet1Partition]
  simp only [List.all_append, candidate27Grouped3542Genus1ColumnBasis1MergedW0Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW16Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW32Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW48Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW64Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW80Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW96Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW112Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW128Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW144Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW160Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW176Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW192Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW208Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW224Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW240Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW256Enough,
    candidate27Grouped3542Genus1ColumnBasis1MergedW272Enough, Bool.true_and]

end Freely290
