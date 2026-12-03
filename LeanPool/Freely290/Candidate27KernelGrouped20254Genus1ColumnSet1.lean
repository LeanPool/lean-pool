/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Classes
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows000
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows048
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows096
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows144
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows192
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows240
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows288
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows336
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows384
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows432
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows480
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows528
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows576
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows624
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows672
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows720
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows768
public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1Windows816

/-! # Candidate 27 kernel grouped 20254 genus 1 column set 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 column set
1 base genus certificate.
-/
abbrev candidate27KernelGrouped20254Genus1ColumnSet1Base :=
  candidate27Grouped20254Genus1ColumnBasis1Base
/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 column set
1 cols genus certificate.
-/
abbrev candidate27KernelGrouped20254Genus1ColumnSet1Cols :=
  candidate27Grouped20254Genus1ColumnBasis1Cols
private theorem candidate27KernelGrouped20254Genus1ColumnSet1Partition :
    (candidate27KernelGrouped20254Genus1Factor41ClassesGroup 1) =
      candidate27Grouped20254Genus1ColumnBasis1W0 ++
                                                                                                                candidate27Grouped20254Genus1ColumnBasis1W16 ++
                                                                                                              candidate27Grouped20254Genus1ColumnBasis1W32 ++
                                                                                                            candidate27Grouped20254Genus1ColumnBasis1W48 ++
                                                                                                          candidate27Grouped20254Genus1ColumnBasis1W64 ++
                                                                                                        candidate27Grouped20254Genus1ColumnBasis1W80 ++
                                                                                                      candidate27Grouped20254Genus1ColumnBasis1W96 ++
                                                                                                    candidate27Grouped20254Genus1ColumnBasis1W112 ++
                                                                                                  candidate27Grouped20254Genus1ColumnBasis1W128 ++
                                                                                                candidate27Grouped20254Genus1ColumnBasis1W144 ++
                                                                                              candidate27Grouped20254Genus1ColumnBasis1W160 ++
                                                                                            candidate27Grouped20254Genus1ColumnBasis1W176 ++
                                                                                          candidate27Grouped20254Genus1ColumnBasis1W192 ++
                                                                                        candidate27Grouped20254Genus1ColumnBasis1W208 ++
                                                                                      candidate27Grouped20254Genus1ColumnBasis1W224 ++
                                                                                    candidate27Grouped20254Genus1ColumnBasis1W240 ++
                                                                                  candidate27Grouped20254Genus1ColumnBasis1W256 ++
                                                                                candidate27Grouped20254Genus1ColumnBasis1W272 ++
                                                                              candidate27Grouped20254Genus1ColumnBasis1W288 ++
                                                                            candidate27Grouped20254Genus1ColumnBasis1W304 ++
                                                                          candidate27Grouped20254Genus1ColumnBasis1W320 ++
                                                                        candidate27Grouped20254Genus1ColumnBasis1W336 ++
                                                                      candidate27Grouped20254Genus1ColumnBasis1W352 ++
                                                                    candidate27Grouped20254Genus1ColumnBasis1W368 ++
                                                                  candidate27Grouped20254Genus1ColumnBasis1W384 ++
                                                                candidate27Grouped20254Genus1ColumnBasis1W400 ++
                                                              candidate27Grouped20254Genus1ColumnBasis1W416 ++
                                                            candidate27Grouped20254Genus1ColumnBasis1W432 ++
                                                          candidate27Grouped20254Genus1ColumnBasis1W448 ++
                                                        candidate27Grouped20254Genus1ColumnBasis1W464 ++
                                                      candidate27Grouped20254Genus1ColumnBasis1W480 ++
                                                    candidate27Grouped20254Genus1ColumnBasis1W496 ++
                                                  candidate27Grouped20254Genus1ColumnBasis1W512 ++
                                                candidate27Grouped20254Genus1ColumnBasis1W528 ++
                                              candidate27Grouped20254Genus1ColumnBasis1W544 ++
                                            candidate27Grouped20254Genus1ColumnBasis1W560 ++
                                          candidate27Grouped20254Genus1ColumnBasis1W576 ++
                                        candidate27Grouped20254Genus1ColumnBasis1W592 ++
                                      candidate27Grouped20254Genus1ColumnBasis1W608 ++
                                    candidate27Grouped20254Genus1ColumnBasis1W624 ++
                                  candidate27Grouped20254Genus1ColumnBasis1W640 ++
                                candidate27Grouped20254Genus1ColumnBasis1W656 ++
                              candidate27Grouped20254Genus1ColumnBasis1W672 ++
                            candidate27Grouped20254Genus1ColumnBasis1W688 ++
                          candidate27Grouped20254Genus1ColumnBasis1W704 ++
                        candidate27Grouped20254Genus1ColumnBasis1W720 ++
                      candidate27Grouped20254Genus1ColumnBasis1W736 ++
                    candidate27Grouped20254Genus1ColumnBasis1W752 ++
                  candidate27Grouped20254Genus1ColumnBasis1W768 ++
                candidate27Grouped20254Genus1ColumnBasis1W784 ++
              candidate27Grouped20254Genus1ColumnBasis1W800 ++
            candidate27Grouped20254Genus1ColumnBasis1W816 ++
          candidate27Grouped20254Genus1ColumnBasis1W832 ++
        candidate27Grouped20254Genus1ColumnBasis1W848 :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1ColumnSet1Common :
    (candidate27KernelGrouped20254Genus1Factor41ClassesGroup 1).all
        (fun c ↦
          (candidate27KernelGrouped20254Genus1ColumnSet1Base &&& c) ==
            candidate27KernelGrouped20254Genus1ColumnSet1Base) =
      true :=
  by
  rw [candidate27KernelGrouped20254Genus1ColumnSet1Partition]
  simp only [List.all_append, candidate27Grouped20254Genus1ColumnBasis1W0Common,
    candidate27Grouped20254Genus1ColumnBasis1W16Common,
    candidate27Grouped20254Genus1ColumnBasis1W32Common,
    candidate27Grouped20254Genus1ColumnBasis1W48Common,
    candidate27Grouped20254Genus1ColumnBasis1W64Common,
    candidate27Grouped20254Genus1ColumnBasis1W80Common,
    candidate27Grouped20254Genus1ColumnBasis1W96Common,
    candidate27Grouped20254Genus1ColumnBasis1W112Common,
    candidate27Grouped20254Genus1ColumnBasis1W128Common,
    candidate27Grouped20254Genus1ColumnBasis1W144Common,
    candidate27Grouped20254Genus1ColumnBasis1W160Common,
    candidate27Grouped20254Genus1ColumnBasis1W176Common,
    candidate27Grouped20254Genus1ColumnBasis1W192Common,
    candidate27Grouped20254Genus1ColumnBasis1W208Common,
    candidate27Grouped20254Genus1ColumnBasis1W224Common,
    candidate27Grouped20254Genus1ColumnBasis1W240Common,
    candidate27Grouped20254Genus1ColumnBasis1W256Common,
    candidate27Grouped20254Genus1ColumnBasis1W272Common,
    candidate27Grouped20254Genus1ColumnBasis1W288Common,
    candidate27Grouped20254Genus1ColumnBasis1W304Common,
    candidate27Grouped20254Genus1ColumnBasis1W320Common,
    candidate27Grouped20254Genus1ColumnBasis1W336Common,
    candidate27Grouped20254Genus1ColumnBasis1W352Common,
    candidate27Grouped20254Genus1ColumnBasis1W368Common,
    candidate27Grouped20254Genus1ColumnBasis1W384Common,
    candidate27Grouped20254Genus1ColumnBasis1W400Common,
    candidate27Grouped20254Genus1ColumnBasis1W416Common,
    candidate27Grouped20254Genus1ColumnBasis1W432Common,
    candidate27Grouped20254Genus1ColumnBasis1W448Common,
    candidate27Grouped20254Genus1ColumnBasis1W464Common,
    candidate27Grouped20254Genus1ColumnBasis1W480Common,
    candidate27Grouped20254Genus1ColumnBasis1W496Common,
    candidate27Grouped20254Genus1ColumnBasis1W512Common,
    candidate27Grouped20254Genus1ColumnBasis1W528Common,
    candidate27Grouped20254Genus1ColumnBasis1W544Common,
    candidate27Grouped20254Genus1ColumnBasis1W560Common,
    candidate27Grouped20254Genus1ColumnBasis1W576Common,
    candidate27Grouped20254Genus1ColumnBasis1W592Common,
    candidate27Grouped20254Genus1ColumnBasis1W608Common,
    candidate27Grouped20254Genus1ColumnBasis1W624Common,
    candidate27Grouped20254Genus1ColumnBasis1W640Common,
    candidate27Grouped20254Genus1ColumnBasis1W656Common,
    candidate27Grouped20254Genus1ColumnBasis1W672Common,
    candidate27Grouped20254Genus1ColumnBasis1W688Common,
    candidate27Grouped20254Genus1ColumnBasis1W704Common,
    candidate27Grouped20254Genus1ColumnBasis1W720Common,
    candidate27Grouped20254Genus1ColumnBasis1W736Common,
    candidate27Grouped20254Genus1ColumnBasis1W752Common,
    candidate27Grouped20254Genus1ColumnBasis1W768Common,
    candidate27Grouped20254Genus1ColumnBasis1W784Common,
    candidate27Grouped20254Genus1ColumnBasis1W800Common,
    candidate27Grouped20254Genus1ColumnBasis1W816Common,
    candidate27Grouped20254Genus1ColumnBasis1W832Common,
    candidate27Grouped20254Genus1ColumnBasis1W848Common, Bool.true_and]
theorem candidate27KernelGrouped20254Genus1ColumnSet1Enough :
    (candidate27KernelGrouped20254Genus1Factor41ClassesGroup 1).all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27KernelGrouped20254Genus1ColumnSet1Cols
                c)) =
      true :=
  by
  rw [candidate27KernelGrouped20254Genus1ColumnSet1Partition]
  simp only [List.all_append, candidate27Grouped20254Genus1ColumnBasis1W0Enough,
    candidate27Grouped20254Genus1ColumnBasis1W16Enough,
    candidate27Grouped20254Genus1ColumnBasis1W32Enough,
    candidate27Grouped20254Genus1ColumnBasis1W48Enough,
    candidate27Grouped20254Genus1ColumnBasis1W64Enough,
    candidate27Grouped20254Genus1ColumnBasis1W80Enough,
    candidate27Grouped20254Genus1ColumnBasis1W96Enough,
    candidate27Grouped20254Genus1ColumnBasis1W112Enough,
    candidate27Grouped20254Genus1ColumnBasis1W128Enough,
    candidate27Grouped20254Genus1ColumnBasis1W144Enough,
    candidate27Grouped20254Genus1ColumnBasis1W160Enough,
    candidate27Grouped20254Genus1ColumnBasis1W176Enough,
    candidate27Grouped20254Genus1ColumnBasis1W192Enough,
    candidate27Grouped20254Genus1ColumnBasis1W208Enough,
    candidate27Grouped20254Genus1ColumnBasis1W224Enough,
    candidate27Grouped20254Genus1ColumnBasis1W240Enough,
    candidate27Grouped20254Genus1ColumnBasis1W256Enough,
    candidate27Grouped20254Genus1ColumnBasis1W272Enough,
    candidate27Grouped20254Genus1ColumnBasis1W288Enough,
    candidate27Grouped20254Genus1ColumnBasis1W304Enough,
    candidate27Grouped20254Genus1ColumnBasis1W320Enough,
    candidate27Grouped20254Genus1ColumnBasis1W336Enough,
    candidate27Grouped20254Genus1ColumnBasis1W352Enough,
    candidate27Grouped20254Genus1ColumnBasis1W368Enough,
    candidate27Grouped20254Genus1ColumnBasis1W384Enough,
    candidate27Grouped20254Genus1ColumnBasis1W400Enough,
    candidate27Grouped20254Genus1ColumnBasis1W416Enough,
    candidate27Grouped20254Genus1ColumnBasis1W432Enough,
    candidate27Grouped20254Genus1ColumnBasis1W448Enough,
    candidate27Grouped20254Genus1ColumnBasis1W464Enough,
    candidate27Grouped20254Genus1ColumnBasis1W480Enough,
    candidate27Grouped20254Genus1ColumnBasis1W496Enough,
    candidate27Grouped20254Genus1ColumnBasis1W512Enough,
    candidate27Grouped20254Genus1ColumnBasis1W528Enough,
    candidate27Grouped20254Genus1ColumnBasis1W544Enough,
    candidate27Grouped20254Genus1ColumnBasis1W560Enough,
    candidate27Grouped20254Genus1ColumnBasis1W576Enough,
    candidate27Grouped20254Genus1ColumnBasis1W592Enough,
    candidate27Grouped20254Genus1ColumnBasis1W608Enough,
    candidate27Grouped20254Genus1ColumnBasis1W624Enough,
    candidate27Grouped20254Genus1ColumnBasis1W640Enough,
    candidate27Grouped20254Genus1ColumnBasis1W656Enough,
    candidate27Grouped20254Genus1ColumnBasis1W672Enough,
    candidate27Grouped20254Genus1ColumnBasis1W688Enough,
    candidate27Grouped20254Genus1ColumnBasis1W704Enough,
    candidate27Grouped20254Genus1ColumnBasis1W720Enough,
    candidate27Grouped20254Genus1ColumnBasis1W736Enough,
    candidate27Grouped20254Genus1ColumnBasis1W752Enough,
    candidate27Grouped20254Genus1ColumnBasis1W768Enough,
    candidate27Grouped20254Genus1ColumnBasis1W784Enough,
    candidate27Grouped20254Genus1ColumnBasis1W800Enough,
    candidate27Grouped20254Genus1ColumnBasis1W816Enough,
    candidate27Grouped20254Genus1ColumnBasis1W832Enough,
    candidate27Grouped20254Genus1ColumnBasis1W848Enough, Bool.true_and]

end Freely290
