/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1Classes
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows000
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows192
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows384
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows576
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows768
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows960
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows1152
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows1344
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows1536
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows1728
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows1920
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows2112
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows2304
public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2MergedWindows2496

/-! # Candidate 27 kernel grouped 2130 genus 1 column set 2

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 column set 2
base genus certificate.
-/
abbrev candidate27KernelGrouped2130Genus1ColumnSet2Base :=
  candidate27Grouped2130Genus1ColumnBasis2Base
/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 column set 2
cols genus certificate.
-/
abbrev candidate27KernelGrouped2130Genus1ColumnSet2Cols :=
  candidate27Grouped2130Genus1ColumnBasis2Cols
private theorem candidate27KernelGrouped2130Genus1ColumnSet2Partition :
    (candidate27KernelGrouped2130Genus1Factor71ClassesGroup 2) =
      candidate27Grouped2130Genus1ColumnBasis2MergedW0 ++
                                                                                                                                                                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW16 ++
                                                                                                                                                                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW32 ++
                                                                                                                                                                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW48 ++
                                                                                                                                                                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW64 ++
                                                                                                                                                                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW80 ++
                                                                                                                                                                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW96 ++
                                                                                                                                                                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW112 ++
                                                                                                                                                                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW128 ++
                                                                                                                                                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW144 ++
                                                                                                                                                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW160 ++
                                                                                                                                                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW176 ++
                                                                                                                                                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW192 ++
                                                                                                                                                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW208 ++
                                                                                                                                                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW224 ++
                                                                                                                                                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW240 ++
                                                                                                                                                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW256 ++
                                                                                                                                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW272 ++
                                                                                                                                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW288 ++
                                                                                                                                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW304 ++
                                                                                                                                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW320 ++
                                                                                                                                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW336 ++
                                                                                                                                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW352 ++
                                                                                                                                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW368 ++
                                                                                                                                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW384 ++
                                                                                                                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW400 ++
                                                                                                                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW416 ++
                                                                                                                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW432 ++
                                                                                                                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW448 ++
                                                                                                                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW464 ++
                                                                                                                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW480 ++
                                                                                                                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW496 ++
                                                                                                                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW512 ++
                                                                                                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW528 ++
                                                                                                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW544 ++
                                                                                                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW560 ++
                                                                                                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW576 ++
                                                                                                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW592 ++
                                                                                                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW608 ++
                                                                                                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW624 ++
                                                                                                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW640 ++
                                                                                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW656 ++
                                                                                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW672 ++
                                                                                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW688 ++
                                                                                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW704 ++
                                                                                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW720 ++
                                                                                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW736 ++
                                                                                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW752 ++
                                                                                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW768 ++
                                                                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW784 ++
                                                                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW800 ++
                                                                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW816 ++
                                                                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW832 ++
                                                                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW848 ++
                                                                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW864 ++
                                                                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW880 ++
                                                                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW896 ++
                                                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW912 ++
                                                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW928 ++
                                                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW944 ++
                                                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW960 ++
                                                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW976 ++
                                                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW992 ++
                                                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW1008 ++
                                                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW1024 ++
                                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW1040 ++
                                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW1056 ++
                                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW1072 ++
                                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW1088 ++
                                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW1104 ++
                                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW1120 ++
                                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW1136 ++
                                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW1152 ++
                                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW1168 ++
                                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW1184 ++
                                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW1200 ++
                                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW1216 ++
                                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW1232 ++
                                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW1248 ++
                                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW1264 ++
                                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW1280 ++
                                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW1296 ++
                                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW1312 ++
                                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW1328 ++
                                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW1344 ++
                                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW1360 ++
                                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW1376 ++
                                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW1392 ++
                                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW1408 ++
                                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW1424 ++
                                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW1440 ++
                                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW1456 ++
                                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW1472 ++
                                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW1488 ++
                                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW1504 ++
                                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW1520 ++
                                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW1536 ++
                                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW1552 ++
                                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW1568 ++
                                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW1584 ++
                                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW1600 ++
                                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW1616 ++
                                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW1632 ++
                                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW1648 ++
                                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW1664 ++
                                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW1680 ++
                                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW1696 ++
                                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW1712 ++
                                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW1728 ++
                                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW1744 ++
                                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW1760 ++
                                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW1776 ++
                                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW1792 ++
                                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW1808 ++
                                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW1824 ++
                                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW1840 ++
                                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW1856 ++
                                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW1872 ++
                                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW1888 ++
                                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW1904 ++
                                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW1920 ++
                                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW1936 ++
                                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW1952 ++
                                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW1968 ++
                                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW1984 ++
                                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW2000 ++
                                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW2016 ++
                                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW2032 ++
                                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW2048 ++
                                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW2064 ++
                                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW2080 ++
                                                                candidate27Grouped2130Genus1ColumnBasis2MergedW2096 ++
                                                              candidate27Grouped2130Genus1ColumnBasis2MergedW2112 ++
                                                            candidate27Grouped2130Genus1ColumnBasis2MergedW2128 ++
                                                          candidate27Grouped2130Genus1ColumnBasis2MergedW2144 ++
                                                        candidate27Grouped2130Genus1ColumnBasis2MergedW2160 ++
                                                      candidate27Grouped2130Genus1ColumnBasis2MergedW2176 ++
                                                    candidate27Grouped2130Genus1ColumnBasis2MergedW2192 ++
                                                  candidate27Grouped2130Genus1ColumnBasis2MergedW2208 ++
                                                candidate27Grouped2130Genus1ColumnBasis2MergedW2224 ++
                                              candidate27Grouped2130Genus1ColumnBasis2MergedW2240 ++
                                            candidate27Grouped2130Genus1ColumnBasis2MergedW2256 ++
                                          candidate27Grouped2130Genus1ColumnBasis2MergedW2272 ++
                                        candidate27Grouped2130Genus1ColumnBasis2MergedW2288 ++
                                      candidate27Grouped2130Genus1ColumnBasis2MergedW2304 ++
                                    candidate27Grouped2130Genus1ColumnBasis2MergedW2320 ++
                                  candidate27Grouped2130Genus1ColumnBasis2MergedW2336 ++
                                candidate27Grouped2130Genus1ColumnBasis2MergedW2352 ++
                              candidate27Grouped2130Genus1ColumnBasis2MergedW2368 ++
                            candidate27Grouped2130Genus1ColumnBasis2MergedW2384 ++
                          candidate27Grouped2130Genus1ColumnBasis2MergedW2400 ++
                        candidate27Grouped2130Genus1ColumnBasis2MergedW2416 ++
                      candidate27Grouped2130Genus1ColumnBasis2MergedW2432 ++
                    candidate27Grouped2130Genus1ColumnBasis2MergedW2448 ++
                  candidate27Grouped2130Genus1ColumnBasis2MergedW2464 ++
                candidate27Grouped2130Genus1ColumnBasis2MergedW2480 ++
              candidate27Grouped2130Genus1ColumnBasis2MergedW2496 ++
            candidate27Grouped2130Genus1ColumnBasis2MergedW2512 ++
          candidate27Grouped2130Genus1ColumnBasis2MergedW2528 ++
        candidate27Grouped2130Genus1ColumnBasis2MergedW2544 :=
  by rfl
theorem candidate27KernelGrouped2130Genus1ColumnSet2Common :
    (candidate27KernelGrouped2130Genus1Factor71ClassesGroup 2).all
        (fun c ↦
          (candidate27KernelGrouped2130Genus1ColumnSet2Base &&& c) ==
            candidate27KernelGrouped2130Genus1ColumnSet2Base) =
      true :=
  by
  rw [candidate27KernelGrouped2130Genus1ColumnSet2Partition]
  simp only [List.all_append, candidate27Grouped2130Genus1ColumnBasis2MergedW0Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW16Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW32Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW48Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW64Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW80Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW96Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW112Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW128Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW144Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW160Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW176Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW192Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW208Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW224Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW240Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW256Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW272Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW288Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW304Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW320Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW336Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW352Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW368Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW384Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW400Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW416Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW432Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW448Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW464Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW480Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW496Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW512Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW528Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW544Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW560Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW576Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW592Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW608Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW624Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW640Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW656Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW672Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW688Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW704Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW720Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW736Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW752Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW768Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW784Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW800Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW816Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW832Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW848Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW864Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW880Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW896Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW912Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW928Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW944Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW960Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW976Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW992Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1008Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1024Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1040Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1056Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1072Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1088Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1104Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1120Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1136Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1152Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1168Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1184Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1200Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1216Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1232Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1248Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1264Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1280Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1296Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1312Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1328Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1344Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1360Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1376Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1392Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1408Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1424Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1440Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1456Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1472Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1488Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1504Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1520Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1536Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1552Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1568Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1584Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1600Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1616Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1632Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1648Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1664Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1680Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1696Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1712Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1728Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1744Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1760Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1776Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1792Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1808Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1824Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1840Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1856Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1872Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1888Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1904Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1920Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1936Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1952Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1968Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1984Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2000Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2016Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2032Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2048Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2064Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2080Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2096Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2112Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2128Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2144Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2160Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2176Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2192Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2208Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2224Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2240Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2256Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2272Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2288Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2304Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2320Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2336Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2352Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2368Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2384Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2400Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2416Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2432Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2448Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2464Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2480Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2496Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2512Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2528Common,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2544Common, Bool.true_and]
theorem candidate27KernelGrouped2130Genus1ColumnSet2Enough :
    (candidate27KernelGrouped2130Genus1Factor71ClassesGroup 2).all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27KernelGrouped2130Genus1ColumnSet2Cols
                c)) =
      true :=
  by
  rw [candidate27KernelGrouped2130Genus1ColumnSet2Partition]
  simp only [List.all_append, candidate27Grouped2130Genus1ColumnBasis2MergedW0Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW16Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW32Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW48Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW64Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW80Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW96Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW112Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW128Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW144Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW160Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW176Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW192Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW208Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW224Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW240Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW256Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW272Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW288Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW304Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW320Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW336Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW352Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW368Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW384Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW400Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW416Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW432Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW448Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW464Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW480Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW496Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW512Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW528Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW544Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW560Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW576Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW592Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW608Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW624Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW640Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW656Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW672Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW688Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW704Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW720Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW736Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW752Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW768Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW784Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW800Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW816Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW832Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW848Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW864Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW880Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW896Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW912Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW928Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW944Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW960Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW976Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW992Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1008Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1024Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1040Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1056Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1072Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1088Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1104Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1120Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1136Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1152Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1168Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1184Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1200Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1216Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1232Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1248Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1264Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1280Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1296Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1312Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1328Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1344Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1360Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1376Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1392Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1408Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1424Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1440Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1456Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1472Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1488Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1504Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1520Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1536Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1552Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1568Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1584Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1600Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1616Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1632Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1648Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1664Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1680Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1696Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1712Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1728Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1744Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1760Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1776Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1792Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1808Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1824Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1840Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1856Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1872Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1888Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1904Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1920Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1936Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1952Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1968Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW1984Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2000Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2016Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2032Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2048Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2064Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2080Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2096Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2112Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2128Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2144Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2160Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2176Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2192Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2208Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2224Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2240Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2256Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2272Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2288Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2304Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2320Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2336Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2352Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2368Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2384Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2400Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2416Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2432Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2448Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2464Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2480Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2496Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2512Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2528Enough,
    candidate27Grouped2130Genus1ColumnBasis2MergedW2544Enough, Bool.true_and]

end Freely290
