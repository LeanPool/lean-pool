/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Classes
public import LeanPool.Freely290.Candidate27Grouped17794Genus1ColumnBasis1MergedWindows000
public import LeanPool.Freely290.Candidate27Grouped17794Genus1ColumnBasis1MergedWindows192
public import LeanPool.Freely290.Candidate27Grouped17794Genus1ColumnBasis1MergedWindows384
public import LeanPool.Freely290.Candidate27Grouped17794Genus1ColumnBasis1MergedWindows576
public import LeanPool.Freely290.Candidate27Grouped17794Genus1ColumnBasis1MergedWindows768

/-! # Candidate 27 kernel grouped 17794 genus 1 column set 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 column set
1 base genus certificate.
-/
abbrev candidate27KernelGrouped17794Genus1ColumnSet1Base :=
  candidate27Grouped17794Genus1ColumnBasis1Base
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 column set
1 cols genus certificate.
-/
abbrev candidate27KernelGrouped17794Genus1ColumnSet1Cols :=
  candidate27Grouped17794Genus1ColumnBasis1Cols
private theorem candidate27KernelGrouped17794Genus1ColumnSet1Partition :
    (candidate27KernelGrouped17794Genus1Factor41ClassesGroup 1) =
      candidate27Grouped17794Genus1ColumnBasis1MergedW0 ++
                                                                                                                candidate27Grouped17794Genus1ColumnBasis1MergedW16 ++
                                                                                                              candidate27Grouped17794Genus1ColumnBasis1MergedW32 ++
                                                                                                            candidate27Grouped17794Genus1ColumnBasis1MergedW48 ++
                                                                                                          candidate27Grouped17794Genus1ColumnBasis1MergedW64 ++
                                                                                                        candidate27Grouped17794Genus1ColumnBasis1MergedW80 ++
                                                                                                      candidate27Grouped17794Genus1ColumnBasis1MergedW96 ++
                                                                                                    candidate27Grouped17794Genus1ColumnBasis1MergedW112 ++
                                                                                                  candidate27Grouped17794Genus1ColumnBasis1MergedW128 ++
                                                                                                candidate27Grouped17794Genus1ColumnBasis1MergedW144 ++
                                                                                              candidate27Grouped17794Genus1ColumnBasis1MergedW160 ++
                                                                                            candidate27Grouped17794Genus1ColumnBasis1MergedW176 ++
                                                                                          candidate27Grouped17794Genus1ColumnBasis1MergedW192 ++
                                                                                        candidate27Grouped17794Genus1ColumnBasis1MergedW208 ++
                                                                                      candidate27Grouped17794Genus1ColumnBasis1MergedW224 ++
                                                                                    candidate27Grouped17794Genus1ColumnBasis1MergedW240 ++
                                                                                  candidate27Grouped17794Genus1ColumnBasis1MergedW256 ++
                                                                                candidate27Grouped17794Genus1ColumnBasis1MergedW272 ++
                                                                              candidate27Grouped17794Genus1ColumnBasis1MergedW288 ++
                                                                            candidate27Grouped17794Genus1ColumnBasis1MergedW304 ++
                                                                          candidate27Grouped17794Genus1ColumnBasis1MergedW320 ++
                                                                        candidate27Grouped17794Genus1ColumnBasis1MergedW336 ++
                                                                      candidate27Grouped17794Genus1ColumnBasis1MergedW352 ++
                                                                    candidate27Grouped17794Genus1ColumnBasis1MergedW368 ++
                                                                  candidate27Grouped17794Genus1ColumnBasis1MergedW384 ++
                                                                candidate27Grouped17794Genus1ColumnBasis1MergedW400 ++
                                                              candidate27Grouped17794Genus1ColumnBasis1MergedW416 ++
                                                            candidate27Grouped17794Genus1ColumnBasis1MergedW432 ++
                                                          candidate27Grouped17794Genus1ColumnBasis1MergedW448 ++
                                                        candidate27Grouped17794Genus1ColumnBasis1MergedW464 ++
                                                      candidate27Grouped17794Genus1ColumnBasis1MergedW480 ++
                                                    candidate27Grouped17794Genus1ColumnBasis1MergedW496 ++
                                                  candidate27Grouped17794Genus1ColumnBasis1MergedW512 ++
                                                candidate27Grouped17794Genus1ColumnBasis1MergedW528 ++
                                              candidate27Grouped17794Genus1ColumnBasis1MergedW544 ++
                                            candidate27Grouped17794Genus1ColumnBasis1MergedW560 ++
                                          candidate27Grouped17794Genus1ColumnBasis1MergedW576 ++
                                        candidate27Grouped17794Genus1ColumnBasis1MergedW592 ++
                                      candidate27Grouped17794Genus1ColumnBasis1MergedW608 ++
                                    candidate27Grouped17794Genus1ColumnBasis1MergedW624 ++
                                  candidate27Grouped17794Genus1ColumnBasis1MergedW640 ++
                                candidate27Grouped17794Genus1ColumnBasis1MergedW656 ++
                              candidate27Grouped17794Genus1ColumnBasis1MergedW672 ++
                            candidate27Grouped17794Genus1ColumnBasis1MergedW688 ++
                          candidate27Grouped17794Genus1ColumnBasis1MergedW704 ++
                        candidate27Grouped17794Genus1ColumnBasis1MergedW720 ++
                      candidate27Grouped17794Genus1ColumnBasis1MergedW736 ++
                    candidate27Grouped17794Genus1ColumnBasis1MergedW752 ++
                  candidate27Grouped17794Genus1ColumnBasis1MergedW768 ++
                candidate27Grouped17794Genus1ColumnBasis1MergedW784 ++
              candidate27Grouped17794Genus1ColumnBasis1MergedW800 ++
            candidate27Grouped17794Genus1ColumnBasis1MergedW816 ++
          candidate27Grouped17794Genus1ColumnBasis1MergedW832 ++
        candidate27Grouped17794Genus1ColumnBasis1MergedW848 :=
  by rfl
theorem candidate27KernelGrouped17794Genus1ColumnSet1Common :
    (candidate27KernelGrouped17794Genus1Factor41ClassesGroup 1).all
        (fun c ↦
          (candidate27KernelGrouped17794Genus1ColumnSet1Base &&& c) ==
            candidate27KernelGrouped17794Genus1ColumnSet1Base) =
      true :=
  by
  rw [candidate27KernelGrouped17794Genus1ColumnSet1Partition]
  simp only [List.all_append, candidate27Grouped17794Genus1ColumnBasis1MergedW0Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW16Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW32Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW48Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW64Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW80Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW96Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW112Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW128Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW144Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW160Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW176Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW192Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW208Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW224Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW240Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW256Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW272Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW288Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW304Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW320Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW336Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW352Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW368Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW384Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW400Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW416Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW432Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW448Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW464Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW480Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW496Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW512Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW528Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW544Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW560Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW576Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW592Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW608Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW624Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW640Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW656Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW672Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW688Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW704Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW720Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW736Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW752Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW768Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW784Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW800Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW816Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW832Common,
    candidate27Grouped17794Genus1ColumnBasis1MergedW848Common, Bool.true_and]
theorem candidate27KernelGrouped17794Genus1ColumnSet1Enough :
    (candidate27KernelGrouped17794Genus1Factor41ClassesGroup 1).all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27KernelGrouped17794Genus1ColumnSet1Cols
                c)) =
      true :=
  by
  rw [candidate27KernelGrouped17794Genus1ColumnSet1Partition]
  simp only [List.all_append, candidate27Grouped17794Genus1ColumnBasis1MergedW0Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW16Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW32Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW48Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW64Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW80Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW96Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW112Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW128Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW144Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW160Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW176Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW192Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW208Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW224Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW240Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW256Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW272Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW288Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW304Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW320Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW336Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW352Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW368Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW384Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW400Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW416Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW432Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW448Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW464Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW480Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW496Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW512Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW528Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW544Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW560Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW576Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW592Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW608Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW624Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW640Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW656Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW672Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW688Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW704Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW720Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW736Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW752Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW768Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW784Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW800Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW816Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW832Enough,
    candidate27Grouped17794Genus1ColumnBasis1MergedW848Enough, Bool.true_and]

end Freely290
