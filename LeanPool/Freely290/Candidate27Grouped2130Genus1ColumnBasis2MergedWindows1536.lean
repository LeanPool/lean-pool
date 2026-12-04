/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2

/-! # Candidate 27 grouped 2130 genus 1 column basis 2 merged windows 1536

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1536
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1536 : List ℕ :=
  [0x80000000100004000110e00000000000000000008101ff,
    0x80000012000004000010e00000000000000000020101ff,
    0x80000020200004000010e00000000000000000400101ff,
    0x80000040000004000210e00000000002000000000101ff,
    0x80000100000004000010e00000800010000000000101ff,
    0x80000400000004000810e00000000000000001000101ff,
    0x80000800040004000010e00000000000000080000101ff,
    0x80001000004004000010e00000000000000000000111ff,
    0x80002080000004000010e00000000000002000000101ff,
    0x80004000020004000010e00000000000080000000101ff,
    0x80008000000004000050e00000000008000000000101ff,
    0x80010000000004000010e01000000000000000000121ff,
    0x80080000400004000010e00000000000200000000101ff,
    0x88000000000004000014e00000000100000000000101ff,
    0x90000001000004000010e00000000000000000010101ff,
    0xc0000000000004000018e00000000000010000000101ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1536
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1536C (i : Fin 16) : ℕ :=
  (#[0x80000000100004000110e00000000000000000008101ff,
          0x80000012000004000010e00000000000000000020101ff,
          0x80000020200004000010e00000000000000000400101ff,
          0x80000040000004000210e00000000002000000000101ff,
          0x80000100000004000010e00000800010000000000101ff,
          0x80000400000004000810e00000000000000001000101ff,
          0x80000800040004000010e00000000000000080000101ff,
          0x80001000004004000010e00000000000000000000111ff,
          0x80002080000004000010e00000000000002000000101ff,
          0x80004000020004000010e00000000000080000000101ff,
          0x80008000000004000050e00000000008000000000101ff,
          0x80010000000004000010e01000000000000000000121ff,
          0x80080000400004000010e00000000000200000000101ff,
          0x88000000000004000014e00000000100000000000101ff,
          0x90000001000004000010e00000000000000000010101ff,
          0xc0000000000004000018e00000000000010000000101ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1536
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1536Code (i : Fin 16) : ℕ :=
  (#[518, 520, 525, 552, 555, 527, 534, 223, 540, 546, 554, 295, 548, 559, 519, 543] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1536L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1536Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1536R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1536Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1536Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1536.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1536Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1536.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1536
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1536C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1536L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1536R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1552
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1552 : List ℕ :=
  [0x900000004000000001010e00000000000000400000041ff,
    0x900000004000000002010e00000000000000000800041ff,
    0x900000004000000004010e00000000000004000000041ff,
    0x900000004000000008010e00000000000000000000441ff,
    0x900000004000000010010e00000000200000000000041ff,
    0x900000004000000100010e000000000000000000000c1ff,
    0x900000004000000400010e00000000000000040000041ff,
    0x900000004000002000010e00000000000000020000041ff,
    0x900000004000008000010e00000000000000000040041ff,
    0x900000004000040000010e00000000000000000100041ff,
    0x900000004000100000010e00000000000000200000041ff,
    0x900000004000200000010e00000000004000000000041ff,
    0x900000004000400000010e00000000020000000000041ff,
    0x900000004000800000010e00000000000020000000041ff,
    0x900000004002000000010e00000000000000100000041ff,
    0x1000000000010020000090e00000000000400010000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1552
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1552C (i : Fin 16) : ℕ :=
  (#[0x900000004000000001010e00000000000000400000041ff,
          0x900000004000000002010e00000000000000000800041ff,
          0x900000004000000004010e00000000000004000000041ff,
          0x900000004000000008010e00000000000000000000441ff,
          0x900000004000000010010e00000000200000000000041ff,
          0x900000004000000100010e000000000000000000000c1ff,
          0x900000004000000400010e00000000000000040000041ff,
          0x900000004000002000010e00000000000000020000041ff,
          0x900000004000008000010e00000000000000000040041ff,
          0x900000004000040000010e00000000000000000100041ff,
          0x900000004000100000010e00000000000000200000041ff,
          0x900000004000200000010e00000000004000000000041ff,
          0x900000004000400000010e00000000020000000000041ff,
          0x900000004000800000010e00000000000020000000041ff,
          0x900000004002000000010e00000000000000100000041ff,
          0x1000000000010020000090e00000000000400010000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1552
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1552Code (i : Fin 16) : ℕ :=
  (#[393, 382, 397, 369, 416, 366, 389, 388, 377, 379, 392, 409, 412, 400, 391, 1989] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1552L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1552Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1552R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1552Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1552Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1552.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1552Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1552.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1552
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1552C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1552L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1552R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1568
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1568 : List ℕ :=
  [0x1000000000100020000110e00000000000000010008001ff,
    0x1000000012000020000010e00000000000000010020001ff,
    0x1000000020200020000010e00000000000000010400001ff,
    0x1000000040000020000210e00000000002000010000001ff,
    0x1000000100000020000010e00000800010000010000001ff,
    0x1000000400000020000810e00000000000000011000001ff,
    0x1000000800040020000010e00000000000000090000001ff,
    0x1000001000004020000010e00000000000000010000011ff,
    0x1000002080000020000010e00000000000002010000001ff,
    0x1000004000020020000010e00000000000080010000001ff,
    0x1000008000000020000050e00000000008000010000001ff,
    0x1000010000000020000010e01000000000000010000021ff,
    0x1000080000400020000010e00000000000200010000001ff,
    0x1008000000000020000014e00000000100000010000001ff,
    0x1010000001000020000010e00000000000000010010001ff,
    0x1040000000000020000018e00000000000010010000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1568
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1568C (i : Fin 16) : ℕ :=
  (#[0x1000000000100020000110e00000000000000010008001ff,
          0x1000000012000020000010e00000000000000010020001ff,
          0x1000000020200020000010e00000000000000010400001ff,
          0x1000000040000020000210e00000000002000010000001ff,
          0x1000000100000020000010e00000800010000010000001ff,
          0x1000000400000020000810e00000000000000011000001ff,
          0x1000000800040020000010e00000000000000090000001ff,
          0x1000001000004020000010e00000000000000010000011ff,
          0x1000002080000020000010e00000000000002010000001ff,
          0x1000004000020020000010e00000000000080010000001ff,
          0x1000008000000020000050e00000000008000010000001ff,
          0x1000010000000020000010e01000000000000010000021ff,
          0x1000080000400020000010e00000000000200010000001ff,
          0x1008000000000020000014e00000000100000010000001ff,
          0x1010000001000020000010e00000000000000010010001ff,
          0x1040000000000020000018e00000000000010010000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1568
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1568Code (i : Fin 16) : ℕ :=
  (#[1035, 1179, 1539, 1992, 1995, 1683, 1974, 243, 1980, 1986, 1994, 315, 1988, 1999,
          1107, 1983] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1568L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1568Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1568R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1568Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1568Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1568.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1568Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1568.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1568
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1568C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1568L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1568R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1584
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1584 : List ℕ :=
  [0x1080000000000024000010e00000000000000010000101ff,
    0x2000000000000000001012e00240000000000400000001ff,
    0x2000000000000000002012e00240000000000000800001ff,
    0x2000000000000000004012e00240000000004000000001ff,
    0x2000000000000000008012e00240000000000000000401ff,
    0x2000000000000000010012e00240000200000000000001ff,
    0x2000000000000000100012e00240000000000000000081ff,
    0x2000000000000000400012e00240000000000040000001ff,
    0x2000000000000002000012e00240000000000020000001ff,
    0x2000000000000008000012e00240000000000000040001ff,
    0x2000000000000040000012e00240000000000000100001ff,
    0x2000000000000100000012e00240000000000200000001ff,
    0x2000000000000200000012e00240000004000000000001ff,
    0x2000000000000400000012e00240000020000000000001ff,
    0x2000000000000800000012e00240000000020000000001ff,
    0x2000000000002000000012e00240000000000100000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1584
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1584C (i : Fin 16) : ℕ :=
  (#[0x1080000000000024000010e00000000000000010000101ff,
          0x2000000000000000001012e00240000000000400000001ff,
          0x2000000000000000002012e00240000000000000800001ff,
          0x2000000000000000004012e00240000000004000000001ff,
          0x2000000000000000008012e00240000000000000000401ff,
          0x2000000000000000010012e00240000200000000000001ff,
          0x2000000000000000100012e00240000000000000000081ff,
          0x2000000000000000400012e00240000000000040000001ff,
          0x2000000000000002000012e00240000000000020000001ff,
          0x2000000000000008000012e00240000000000000040001ff,
          0x2000000000000040000012e00240000000000000100001ff,
          0x2000000000000100000012e00240000000000200000001ff,
          0x2000000000000200000012e00240000004000000000001ff,
          0x2000000000000400000012e00240000020000000000001ff,
          0x2000000000000800000012e00240000000020000000001ff,
          0x2000000000002000000012e00240000000000100000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1584
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1584Code (i : Fin 16) : ℕ :=
  (#[531, 2445, 1653, 2733, 717, 4101, 501, 2157, 2085, 1293, 1437, 2373, 3597, 3813,
          2949, 2301] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1584L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1584Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1584R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1584Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1584Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1584.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1584Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1584.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1584
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1584C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1584L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1584R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1600
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1600 : List ℕ :=
  [0x4000000000000000801010e00100100000000400000001ff,
    0x4000000000000000802010e00100100000000000800001ff,
    0x4000000000000000804010e00100100000004000000001ff,
    0x4000000000000000808010e00100100000000000000401ff,
    0x4000000000000000810010e00100100200000000000001ff,
    0x4000000000000000900010e00100100000000000000081ff,
    0x4000000000000000c00010e00100100000000040000001ff,
    0x4000000000000002800010e00100100000000020000001ff,
    0x4000000000000008800010e00100100000000000040001ff,
    0x4000000000000040800010e00100100000000000100001ff,
    0x4000000000000100800010e00100100000000200000001ff,
    0x4000000000000200800010e00100100004000000000001ff,
    0x4000000000000400800010e00100100020000000000001ff,
    0x4000000000000800800010e00100100000020000000001ff,
    0x4000000000002000800010e00100100000000100000001ff,
    0x8000000000001000001010f00800000000000400000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1600
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1600C (i : Fin 16) : ℕ :=
  (#[0x4000000000000000801010e00100100000000400000001ff,
          0x4000000000000000802010e00100100000000000800001ff,
          0x4000000000000000804010e00100100000004000000001ff,
          0x4000000000000000808010e00100100000000000000401ff,
          0x4000000000000000810010e00100100200000000000001ff,
          0x4000000000000000900010e00100100000000000000081ff,
          0x4000000000000000c00010e00100100000000040000001ff,
          0x4000000000000002800010e00100100000000020000001ff,
          0x4000000000000008800010e00100100000000000040001ff,
          0x4000000000000040800010e00100100000000000100001ff,
          0x4000000000000100800010e00100100000000200000001ff,
          0x4000000000000200800010e00100100004000000000001ff,
          0x4000000000000400800010e00100100020000000000001ff,
          0x4000000000000800800010e00100100000020000000001ff,
          0x4000000000002000800010e00100100000000100000001ff,
          0x8000000000001000001010f00800000000000400000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1600
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1600Code (i : Fin 16) : ℕ :=
  (#[2440, 1648, 2728, 712, 4096, 496, 2152, 2080, 1288, 1432, 2368, 3592, 3808, 2944,
          2296, 2446] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1600L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1600Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1600R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1600Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1600Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1600.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1600Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1600.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1600
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1600C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1600L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1600R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1616
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1616 : List ℕ :=
  [0x8000000000001000002010f00800000000000000800001ff,
    0x8000000000001000004010f00800000000004000000001ff,
    0x8000000000001000008010f00800000000000000000401ff,
    0x8000000000001000010010f00800000200000000000001ff,
    0x8000000000001000100010f00800000000000000000081ff,
    0x8000000000001000400010f00800000000000040000001ff,
    0x8000000000001002000010f00800000000000020000001ff,
    0x8000000000001008000010f00800000000000000040001ff,
    0x8000000000001040000010f00800000000000000100001ff,
    0x8000000000001100000010f00800000000000200000001ff,
    0x8000000000001200000010f00800000004000000000001ff,
    0x8000000000001400000010f00800000020000000000001ff,
    0x8000000000001800000010f00800000000020000000001ff,
    0x8000000000003000000010f00800000000000100000001ff,
    0x10000000000010001000090e00000000000440000000001ff,
    0x10000000000100001000110e00000000000040000008001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1616
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1616C (i : Fin 16) : ℕ :=
  (#[0x8000000000001000002010f00800000000000000800001ff,
          0x8000000000001000004010f00800000000004000000001ff,
          0x8000000000001000008010f00800000000000000000401ff,
          0x8000000000001000010010f00800000200000000000001ff,
          0x8000000000001000100010f00800000000000000000081ff,
          0x8000000000001000400010f00800000000000040000001ff,
          0x8000000000001002000010f00800000000000020000001ff,
          0x8000000000001008000010f00800000000000000040001ff,
          0x8000000000001040000010f00800000000000000100001ff,
          0x8000000000001100000010f00800000000000200000001ff,
          0x8000000000001200000010f00800000004000000000001ff,
          0x8000000000001400000010f00800000020000000000001ff,
          0x8000000000001800000010f00800000000020000000001ff,
          0x8000000000003000000010f00800000000000100000001ff,
          0x10000000000010001000090e00000000000440000000001ff,
          0x10000000000100001000110e00000000000040000008001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1616
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1616Code (i : Fin 16) : ℕ :=
  (#[1654, 2734, 718, 4102, 502, 2158, 2086, 1294, 1438, 2374, 3598, 3814, 2950, 2302,
          2997, 1049] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1616L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1616Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1616R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1616Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1616Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1616.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1616Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1616.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1616
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1616C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1616L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1616R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1632
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1632 : List ℕ :=
  [0x10000000012000001000010e00000000000040000020001ff,
    0x10000000020200001000010e00000000000040000400001ff,
    0x10000000040000001000210e00000000002040000000001ff,
    0x10000000100000001000010e00000800010040000000001ff,
    0x10000000400000001000810e00000000000040001000001ff,
    0x10000000800040001000010e00000000000040080000001ff,
    0x10000001000004001000010e00000000000040000000011ff,
    0x10000002080000001000010e00000000000042000000001ff,
    0x10000004000020001000010e000000000000c0000000001ff,
    0x10000008000000001000050e00000000008040000000001ff,
    0x10000010000000001000010e01000000000040000000021ff,
    0x10000080000400001000010e00000000000240000000001ff,
    0x10008000000000001000014e00000000100040000000001ff,
    0x10010000001000001000010e00000000000040000010001ff,
    0x10040000000000001000018e00000000000050000000001ff,
    0x10080000000000005000010e00000000000040000000101ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1632
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1632C (i : Fin 16) : ℕ :=
  (#[0x10000000012000001000010e00000000000040000020001ff,
          0x10000000020200001000010e00000000000040000400001ff,
          0x10000000040000001000210e00000000002040000000001ff,
          0x10000000100000001000010e00000800010040000000001ff,
          0x10000000400000001000810e00000000000040001000001ff,
          0x10000000800040001000010e00000000000040080000001ff,
          0x10000001000004001000010e00000000000040000000011ff,
          0x10000002080000001000010e00000000000042000000001ff,
          0x10000004000020001000010e000000000000c0000000001ff,
          0x10000008000000001000050e00000000008040000000001ff,
          0x10000010000000001000010e01000000000040000000021ff,
          0x10000080000400001000010e00000000000240000000001ff,
          0x10008000000000001000014e00000000100040000000001ff,
          0x10010000001000001000010e00000000000040000010001ff,
          0x10040000000000001000018e00000000000050000000001ff,
          0x10080000000000005000010e00000000000040000000101ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1632
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1632Code (i : Fin 16) : ℕ :=
  (#[1193, 1553, 3000, 3003, 1697, 2201, 257, 2633, 2994, 3002, 329, 2996, 3007, 1121,
          2849, 545] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1632L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1632Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1632R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1632Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1632Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1632.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1632Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1632.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1632
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1632C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1632L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1632R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1648
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1648 : List ℕ :=
  [0x11000000000000021000010e00000000000040010000001ff,
    0x20000000000000000041010e02000020000000400000001ff,
    0x20000000000000000042010e02000020000000000800001ff,
    0x20000000000000000044010e02000020000004000000001ff,
    0x20000000000000000048010e02000020000000000000401ff,
    0x20000000000000000050010e02000020200000000000001ff,
    0x20000000000000000140010e02000020000000000000081ff,
    0x20000000000000000440010e02000020000000040000001ff,
    0x20000000000000002040010e02000020000000020000001ff,
    0x20000000000000008040010e02000020000000000040001ff,
    0x20000000000000040040010e02000020000000000100001ff,
    0x20000000000000100040010e02000020000000200000001ff,
    0x20000000000000200040010e02000020004000000000001ff,
    0x20000000000000400040010e02000020020000000000001ff,
    0x20000000000000800040010e02000020000020000000001ff,
    0x20000000000002000040010e02000020000000100000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1648
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1648C (i : Fin 16) : ℕ :=
  (#[0x11000000000000021000010e00000000000040010000001ff,
          0x20000000000000000041010e02000020000000400000001ff,
          0x20000000000000000042010e02000020000000000800001ff,
          0x20000000000000000044010e02000020000004000000001ff,
          0x20000000000000000048010e02000020000000000000401ff,
          0x20000000000000000050010e02000020200000000000001ff,
          0x20000000000000000140010e02000020000000000000081ff,
          0x20000000000000000440010e02000020000000040000001ff,
          0x20000000000000002040010e02000020000000020000001ff,
          0x20000000000000008040010e02000020000000000040001ff,
          0x20000000000000040040010e02000020000000000100001ff,
          0x20000000000000100040010e02000020000000200000001ff,
          0x20000000000000200040010e02000020004000000000001ff,
          0x20000000000000400040010e02000020020000000000001ff,
          0x20000000000000800040010e02000020000020000000001ff,
          0x20000000000002000040010e02000020000000100000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1648
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1648Code (i : Fin 16) : ℕ :=
  (#[1985, 2439, 1647, 2727, 711, 4095, 495, 2151, 2079, 1287, 1431, 2367, 3591, 3807,
          2943, 2295] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1648L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1648Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1648R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1648Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1648Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1648.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1648Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1648.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1648
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1648C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1648L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1648R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1664
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1664 : List ℕ :=
  [0x80000800000000000001010e04000000000000400000005ff,
    0x80000800000000000002010e04000000000000000800005ff,
    0x80000800000000000004010e04000000000004000000005ff,
    0x80000800000000000008010e04000000000000000000405ff,
    0x80000800000000000010010e04000000200000000000005ff,
    0x80000800000000000100010e04000000000000000000085ff,
    0x80000800000000000400010e04000000000000040000005ff,
    0x80000800000000002000010e04000000000000020000005ff,
    0x80000800000000008000010e04000000000000000040005ff,
    0x80000800000000040000010e04000000000000000100005ff,
    0x80000800000000100000010e04000000000000200000005ff,
    0x80000800000000200000010e04000000004000000000005ff,
    0x80000800000000400000010e04000000020000000000005ff,
    0x80000800000000800000010e04000000000020000000005ff,
    0x80000800000002000000010e04000000000000100000005ff,
    0x400400200000000000001010e00000000040000400000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1664
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1664C (i : Fin 16) : ℕ :=
  (#[0x80000800000000000001010e04000000000000400000005ff,
          0x80000800000000000002010e04000000000000000800005ff,
          0x80000800000000000004010e04000000000004000000005ff,
          0x80000800000000000008010e04000000000000000000405ff,
          0x80000800000000000010010e04000000200000000000005ff,
          0x80000800000000000100010e04000000000000000000085ff,
          0x80000800000000000400010e04000000000000040000005ff,
          0x80000800000000002000010e04000000000000020000005ff,
          0x80000800000000008000010e04000000000000000040005ff,
          0x80000800000000040000010e04000000000000000100005ff,
          0x80000800000000100000010e04000000000000200000005ff,
          0x80000800000000200000010e04000000004000000000005ff,
          0x80000800000000400000010e04000000020000000000005ff,
          0x80000800000000800000010e04000000000020000000005ff,
          0x80000800000002000000010e04000000000000100000005ff,
          0x400400200000000000001010e00000000040000400000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1664
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1664Code (i : Fin 16) : ℕ :=
  (#[105, 94, 109, 81, 128, 78, 101, 100, 89, 91, 104, 121, 124, 112, 103, 2429] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1664L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1664Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1664R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1664Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1664Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1664.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1664Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1664.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1664
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1664C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1664L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1664R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1680
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1680 : List ℕ :=
  [0x400400200000000000002010e00000000040000000800001ff,
    0x400400200000000000004010e00000000040004000000001ff,
    0x400400200000000000008010e00000000040000000000401ff,
    0x400400200000000000010010e00000000240000000000001ff,
    0x400400200000000000100010e00000000040000000000081ff,
    0x400400200000000000400010e00000000040000040000001ff,
    0x400400200000000002000010e00000000040000020000001ff,
    0x400400200000000008000010e00000000040000000040001ff,
    0x400400200000000040000010e00000000040000000100001ff,
    0x400400200000000100000010e00000000040000200000001ff,
    0x400400200000000200000010e00000000044000000000001ff,
    0x400400200000000400000010e00000000060000000000001ff,
    0x400400200000000800000010e00000000040020000000001ff,
    0x400400200000002000000010e00000000040000100000001ff,
    0x800200400000000000001010e00000000080000400000001ff,
    0x800200400000000000002010e00000000080000000800001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1680
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1680C (i : Fin 16) : ℕ :=
  (#[0x400400200000000000002010e00000000040000000800001ff,
          0x400400200000000000004010e00000000040004000000001ff,
          0x400400200000000000008010e00000000040000000000401ff,
          0x400400200000000000010010e00000000240000000000001ff,
          0x400400200000000000100010e00000000040000000000081ff,
          0x400400200000000000400010e00000000040000040000001ff,
          0x400400200000000002000010e00000000040000020000001ff,
          0x400400200000000008000010e00000000040000000040001ff,
          0x400400200000000040000010e00000000040000000100001ff,
          0x400400200000000100000010e00000000040000200000001ff,
          0x400400200000000200000010e00000000044000000000001ff,
          0x400400200000000400000010e00000000060000000000001ff,
          0x400400200000000800000010e00000000040020000000001ff,
          0x400400200000002000000010e00000000040000100000001ff,
          0x800200400000000000001010e00000000080000400000001ff,
          0x800200400000000000002010e00000000080000000800001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1680
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1680Code (i : Fin 16) : ℕ :=
  (#[1637, 2717, 701, 3872, 485, 2141, 2069, 1277, 1421, 2357, 3581, 3797, 2933, 2285,
          2430, 1638] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1680L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1680Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1680R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1680Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1680Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1680.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1680Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1680.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1680
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1680C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1680L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1680R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1696
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1696 : List ℕ :=
  [0x800200400000000000004010e00000000080004000000001ff,
    0x800200400000000000008010e00000000080000000000401ff,
    0x800200400000000000010010e00000000280000000000001ff,
    0x800200400000000000100010e00000000080000000000081ff,
    0x800200400000000000400010e00000000080000040000001ff,
    0x800200400000000002000010e00000000080000020000001ff,
    0x800200400000000008000010e00000000080000000040001ff,
    0x800200400000000040000010e00000000080000000100001ff,
    0x800200400000000100000010e00000000080000200000001ff,
    0x800200400000000200000010e00000000084000000000001ff,
    0x800200400000000400000010e000000000a0000000000001ff,
    0x800200400000000800000010e00000000080020000000001ff,
    0x800200400000002000000010e00000000080000100000001ff,
    0x1040001000000000000001010e00000000001000400000001ff,
    0x1040001000000000000002010e00000000001000000800001ff,
    0x1040001000000000000004010e00000000001004000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1696
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1696C (i : Fin 16) : ℕ :=
  (#[0x800200400000000000004010e00000000080004000000001ff,
          0x800200400000000000008010e00000000080000000000401ff,
          0x800200400000000000010010e00000000280000000000001ff,
          0x800200400000000000100010e00000000080000000000081ff,
          0x800200400000000000400010e00000000080000040000001ff,
          0x800200400000000002000010e00000000080000020000001ff,
          0x800200400000000008000010e00000000080000000040001ff,
          0x800200400000000040000010e00000000080000000100001ff,
          0x800200400000000100000010e00000000080000200000001ff,
          0x800200400000000200000010e00000000084000000000001ff,
          0x800200400000000400000010e000000000a0000000000001ff,
          0x800200400000000800000010e00000000080020000000001ff,
          0x800200400000002000000010e00000000080000100000001ff,
          0x1040001000000000000001010e00000000001000400000001ff,
          0x1040001000000000000002010e00000000001000000800001ff,
          0x1040001000000000000004010e00000000001004000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1696
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1696Code (i : Fin 16) : ℕ :=
  (#[2718, 702, 3944, 486, 2142, 2070, 1278, 1422, 2358, 3582, 3798, 2934, 2286, 2423,
          1631, 2711] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1696L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1696Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1696R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1696Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1696Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1696.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1696Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1696.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1696
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1696C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1696L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1696R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1712
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1712 : List ℕ :=
  [0x1040001000000000000008010e00000000001000000000401ff,
    0x1040001000000000000010010e00000000201000000000001ff,
    0x1040001000000000000100010e00000000001000000000081ff,
    0x1040001000000000000400010e00000000001000040000001ff,
    0x1040001000000000002000010e00000000001000020000001ff,
    0x1040001000000000008000010e00000000001000000040001ff,
    0x1040001000000000040000010e00000000001000000100001ff,
    0x1040001000000000100000010e00000000001000200000001ff,
    0x1040001000000000200000010e00000000005000000000001ff,
    0x1040001000000000400000010e00000000021000000000001ff,
    0x1040001000000000800000010e00000000001020000000001ff,
    0x1040001000000002000000010e00000000001000100000001ff,
    0x2000000000200000000000010e1000c000000000000000003ff,
    0x2000000000200000000000010e1000c000000000000000009ff,
    0x2000000000200000000000010e1000c000000000000001001ff,
    0x2000000000200000000000010e1000c000000000000080001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1712
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1712C (i : Fin 16) : ℕ :=
  (#[0x1040001000000000000008010e00000000001000000000401ff,
          0x1040001000000000000010010e00000000201000000000001ff,
          0x1040001000000000000100010e00000000001000000000081ff,
          0x1040001000000000000400010e00000000001000040000001ff,
          0x1040001000000000002000010e00000000001000020000001ff,
          0x1040001000000000008000010e00000000001000000040001ff,
          0x1040001000000000040000010e00000000001000000100001ff,
          0x1040001000000000100000010e00000000001000200000001ff,
          0x1040001000000000200000010e00000000005000000000001ff,
          0x1040001000000000400000010e00000000021000000000001ff,
          0x1040001000000000800000010e00000000001020000000001ff,
          0x1040001000000002000000010e00000000001000100000001ff,
          0x2000000000200000000000010e1000c000000000000000003ff,
          0x2000000000200000000000010e1000c000000000000000009ff,
          0x2000000000200000000000010e1000c000000000000001001ff,
          0x2000000000200000000000010e1000c000000000000080001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1712
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1712Code (i : Fin 16) : ℕ :=
  (#[695, 3440, 479, 2135, 2063, 1271, 1415, 2351, 3433, 3436, 2927, 2279, 67, 211, 859,
          1363] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1712L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1712Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1712R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1712Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1712Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1712.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1712Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1712.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1712
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1712C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1712L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1712R (by decide +kernel)

end Freely290
