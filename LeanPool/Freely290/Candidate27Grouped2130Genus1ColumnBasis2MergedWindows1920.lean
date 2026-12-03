/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2

/-! # Candidate 27 grouped 2130 genus 1 column basis 2 merged windows 1920

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1920
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1920 : List ℕ :=
  [0x4000012000000200010e60000000000000000020001ff,
    0x4000020200000200010e60000000000000000400001ff,
    0x4000040000000200210e60000000002000000000001ff,
    0x4000100000000200010e60000800010000000000001ff,
    0x4000400000000200810e60000000000000001000001ff,
    0x4000800040000200010e60000000000000080000001ff,
    0x4001000004000200010e60000000000000000000011ff,
    0x4002080000000200010e60000000000002000000001ff,
    0x4004000020000200010e60000000000080000000001ff,
    0x4008000000000200050e60000000008000000000001ff,
    0x4010000000000200010e61000000000000000000021ff,
    0x4080000400000200010e60000000000200000000001ff,
    0x8000000080000000034e00030000100000000000001ff,
    0x8000000800000000414e00000014100000000000001ff,
    0x8000008000000000014e88001000100000000000001ff,
    0x8100000000000000015e00002002100000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1920
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1920C (i : Fin 16) : ℕ :=
  (#[0x4000012000000200010e60000000000000000020001ff,
          0x4000020200000200010e60000000000000000400001ff,
          0x4000040000000200210e60000000002000000000001ff,
          0x4000100000000200010e60000800010000000000001ff,
          0x4000400000000200810e60000000000000001000001ff,
          0x4000800040000200010e60000000000000080000001ff,
          0x4001000004000200010e60000000000000000000011ff,
          0x4002080000000200010e60000000000002000000001ff,
          0x4004000020000200010e60000000000080000000001ff,
          0x4008000000000200050e60000000008000000000001ff,
          0x4010000000000200010e61000000000000000000021ff,
          0x4080000400000200010e60000000000200000000001ff,
          0x8000000080000000034e00030000100000000000001ff,
          0x8000000800000000414e00000014100000000000001ff,
          0x8000008000000000014e88001000100000000000001ff,
          0x8100000000000000015e00002002100000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1920
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1920Code (i : Fin 16) : ℕ :=
  (#[1223, 1583, 3527, 3743, 1727, 2231, 287, 2663, 3095, 3671, 359, 3239, 4028, 4021,
          4026, 4020] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1920L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1920Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1920R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1920Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1920Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1920.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1920Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1920.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1920
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1920C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1920L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1920R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1936
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1936 : List ℕ :=
  [0xa000000000080000014e00080400100000000000001ff,
    0xc000000000000200014e60000000100000000000001ff,
    0x10000001080000000030e00030000000000000010001ff,
    0x10000001800000000410e00000014000000000010001ff,
    0x10000009000000000010e88001000000000000010001ff,
    0x10100001000000000011e00002002000000000010001ff,
    0x12000001000080000010e00080400000000000010001ff,
    0x14000001000000200010e60000000000000000010001ff,
    0x40000000080000000038e00030000000010000000001ff,
    0x40000000800000000418e00000014000010000000001ff,
    0x40000008000000000018e88001000000010000000001ff,
    0x40100000000000000019e00002002000010000000001ff,
    0x42000000000080000018e00080400000010000000001ff,
    0x44000000000000200018e60000000000010000000001ff,
    0x80000000080004000030e00030000000000000000101ff,
    0x80000000800004000410e00000014000000000000101ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1936
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1936C (i : Fin 16) : ℕ :=
  (#[0xa000000000080000014e00080400100000000000001ff,
          0xc000000000000200014e60000000100000000000001ff,
          0x10000001080000000030e00030000000000000010001ff,
          0x10000001800000000410e00000014000000000010001ff,
          0x10000009000000000010e88001000000000000010001ff,
          0x10100001000000000011e00002002000000000010001ff,
          0x12000001000080000010e00080400000000000010001ff,
          0x14000001000000200010e60000000000000000010001ff,
          0x40000000080000000038e00030000000010000000001ff,
          0x40000000800000000418e00000014000010000000001ff,
          0x40000008000000000018e88001000000010000000001ff,
          0x40100000000000000019e00002002000010000000001ff,
          0x42000000000080000018e00080400000010000000001ff,
          0x44000000000000200018e60000000000010000000001ff,
          0x80000000080004000030e00030000000000000000101ff,
          0x80000000800004000410e00000014000000000000101ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1936
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1936Code (i : Fin 16) : ℕ :=
  (#[4025, 4031, 1148, 1141, 1146, 1140, 1145, 1151, 2876, 2869, 2874, 2868, 2873, 2879,
          572, 565] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1936L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1936Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1936R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1936Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1936Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1936.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1936Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1936.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1936
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1936C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1936L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1936R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1952
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1952 : List ℕ :=
  [0x80000008000004000010e88001000000000000000101ff,
    0x80100000000004000011e00002002000000000000101ff,
    0x82000000000084000010e00080400000000000000101ff,
    0x84000000000004200010e60000000000000000000101ff,
    0x900000004010000000090e00000000000400000000041ff,
    0x900000004100000000110e00000000000000000008041ff,
    0x900000016000000000010e00000000000000000020041ff,
    0x900000024200000000010e00000000000000000400041ff,
    0x900000044000000000210e00000000002000000000041ff,
    0x900000104000000000010e00000800010000000000041ff,
    0x900000404000000000810e00000000000000001000041ff,
    0x900000804040000000010e00000000000000080000041ff,
    0x900001004004000000010e00000000000000000000051ff,
    0x900002084000000000010e00000000000002000000041ff,
    0x900004004020000000010e00000000000080000000041ff,
    0x900008004000000000050e00000000008000000000041ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1952
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1952C (i : Fin 16) : ℕ :=
  (#[0x80000008000004000010e88001000000000000000101ff,
          0x80100000000004000011e00002002000000000000101ff,
          0x82000000000084000010e00080400000000000000101ff,
          0x84000000000004200010e60000000000000000000101ff,
          0x900000004010000000090e00000000000400000000041ff,
          0x900000004100000000110e00000000000000000008041ff,
          0x900000016000000000010e00000000000000000020041ff,
          0x900000024200000000010e00000000000000000400041ff,
          0x900000044000000000210e00000000002000000000041ff,
          0x900000104000000000010e00000800010000000000041ff,
          0x900000404000000000810e00000000000000001000041ff,
          0x900000804040000000010e00000000000000080000041ff,
          0x900001004004000000010e00000000000000000000051ff,
          0x900002084000000000010e00000000000002000000041ff,
          0x900004004020000000010e00000000000080000000041ff,
          0x900008004000000000050e00000000008000000000041ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1952
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1952Code (i : Fin 16) : ℕ :=
  (#[570, 564, 569, 575, 405, 374, 376, 381, 408, 411, 383, 390, 221, 396, 402, 410] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1952L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1952Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1952R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1952Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1952Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1952.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1952Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1952.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1952
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1952C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1952L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1952R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1968
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1968 : List ℕ :=
  [0x900010004000000000010e01000000000000000000061ff,
    0x900080004400000000010e00000000000200000000041ff,
    0x908000004000000000014e00000000100000000000041ff,
    0x910000005000000000010e00000000000000000010041ff,
    0x940000004000000000018e00000000000010000000041ff,
    0x980000004000004000010e00000000000000000000141ff,
    0x1000000000080020000030e00030000000000010000001ff,
    0x1000000000800020000410e00000014000000010000001ff,
    0x1000000008000020000010e88001000000000010000001ff,
    0x1000100000000020000011e00002002000000010000001ff,
    0x10020000000000a0000010e00080400000000010000001ff,
    0x1004000000000020200010e60000000000000010000001ff,
    0x1900000004000020000010e00000000000000010000041ff,
    0x2000000000010000000092e00240000000400000000001ff,
    0x2000000000100000000112e00240000000000000008001ff,
    0x2000000012000000000012e00240000000000000020001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1968
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1968C (i : Fin 16) : ℕ :=
  (#[0x900010004000000000010e01000000000000000000061ff,
          0x900080004400000000010e00000000000200000000041ff,
          0x908000004000000000014e00000000100000000000041ff,
          0x910000005000000000010e00000000000000000010041ff,
          0x940000004000000000018e00000000000010000000041ff,
          0x980000004000004000010e00000000000000000000141ff,
          0x1000000000080020000030e00030000000000010000001ff,
          0x1000000000800020000410e00000014000000010000001ff,
          0x1000000008000020000010e88001000000000010000001ff,
          0x1000100000000020000011e00002002000000010000001ff,
          0x10020000000000a0000010e00080400000000010000001ff,
          0x1004000000000020200010e60000000000000010000001ff,
          0x1900000004000020000010e00000000000000010000041ff,
          0x2000000000010000000092e00240000000400000000001ff,
          0x2000000000100000000112e00240000000000000008001ff,
          0x2000000012000000000012e00240000000000000020001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1968
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1968Code (i : Fin 16) : ℕ :=
  (#[293, 404, 415, 375, 399, 367, 2012, 2005, 2010, 2004, 2009, 2015, 387, 3309, 1077,
          1221] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1968L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1968Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1968R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1968Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1968Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1968.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1968Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1968.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1968
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1968C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1968L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1968R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1984
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1984 : List ℕ :=
  [0x2000000020200000000012e00240000000000000400001ff,
    0x2000000040000000000212e00240000002000000000001ff,
    0x2000000100000000000012e00240800010000000000001ff,
    0x2000000400000000000812e00240000000000001000001ff,
    0x2000000800040000000012e00240000000000080000001ff,
    0x2000001000004000000012e00240000000000000000011ff,
    0x2000002080000000000012e00240000000002000000001ff,
    0x2000004000020000000012e00240000000080000000001ff,
    0x2000008000000000000052e00240000008000000000001ff,
    0x2000010000000000000012e01240000000000000000021ff,
    0x2000080000400000000012e00240000000200000000001ff,
    0x2008000000000000000016e00240000100000000000001ff,
    0x2010000001000000000012e00240000000000000010001ff,
    0x204000000000000000001ae00240000000010000000001ff,
    0x2080000000000004000012e00240000000000000000101ff,
    0x3000000000000020000012e00240000000000010000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1984
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1984C (i : Fin 16) : ℕ :=
  (#[0x2000000020200000000012e00240000000000000400001ff,
          0x2000000040000000000212e00240000002000000000001ff,
          0x2000000100000000000012e00240800010000000000001ff,
          0x2000000400000000000812e00240000000000001000001ff,
          0x2000000800040000000012e00240000000000080000001ff,
          0x2000001000004000000012e00240000000000000000011ff,
          0x2000002080000000000012e00240000000002000000001ff,
          0x2000004000020000000012e00240000000080000000001ff,
          0x2000008000000000000052e00240000008000000000001ff,
          0x2000010000000000000012e01240000000000000000021ff,
          0x2000080000400000000012e00240000000200000000001ff,
          0x2008000000000000000016e00240000100000000000001ff,
          0x2010000001000000000012e00240000000000000010001ff,
          0x204000000000000000001ae00240000000010000000001ff,
          0x2080000000000004000012e00240000000000000000101ff,
          0x3000000000000020000012e00240000000000010000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1984
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1984Code (i : Fin 16) : ℕ :=
  (#[1581, 3525, 3741, 1725, 2229, 285, 2661, 3093, 3669, 357, 3237, 4029, 1149, 2877,
          573, 2013] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1984L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1984Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1984R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1984Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1984Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1984.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1984Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1984.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1984
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1984C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1984L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1984R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2000
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2000 : List ℕ :=
  [0x4000000000010000800090e00100100000400000000001ff,
    0x4000000000100000800110e00100100000000000008001ff,
    0x4000000012000000800010e00100100000000000020001ff,
    0x4000000020200000800010e00100100000000000400001ff,
    0x4000000040000000800210e00100100002000000000001ff,
    0x4000000100000000800010e00100900010000000000001ff,
    0x4000000400000000800810e00100100000000001000001ff,
    0x4000000800040000800010e00100100000000080000001ff,
    0x4000001000004000800010e00100100000000000000011ff,
    0x4000002080000000800010e00100100000002000000001ff,
    0x4000004000020000800010e00100100000080000000001ff,
    0x4000008000000000800050e00100100008000000000001ff,
    0x4000010000000000800010e01100100000000000000021ff,
    0x4000080000400000800010e00100100000200000000001ff,
    0x4008000000000000800014e00100100100000000000001ff,
    0x4010000001000000800010e00100100000000000010001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2000
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2000C (i : Fin 16) : ℕ :=
  (#[0x4000000000010000800090e00100100000400000000001ff,
          0x4000000000100000800110e00100100000000000008001ff,
          0x4000000012000000800010e00100100000000000020001ff,
          0x4000000020200000800010e00100100000000000400001ff,
          0x4000000040000000800210e00100100002000000000001ff,
          0x4000000100000000800010e00100900010000000000001ff,
          0x4000000400000000800810e00100100000000001000001ff,
          0x4000000800040000800010e00100100000000080000001ff,
          0x4000001000004000800010e00100100000000000000011ff,
          0x4000002080000000800010e00100100000002000000001ff,
          0x4000004000020000800010e00100100000080000000001ff,
          0x4000008000000000800050e00100100008000000000001ff,
          0x4000010000000000800010e01100100000000000000021ff,
          0x4000080000400000800010e00100100000200000000001ff,
          0x4008000000000000800014e00100100100000000000001ff,
          0x4010000001000000800010e00100100000000000010001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2000
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2000Code (i : Fin 16) : ℕ :=
  (#[3304, 1072, 1216, 1576, 3520, 3736, 1720, 2224, 280, 2656, 3088, 3664, 352, 3232,
          4024, 1144] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2000L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2000Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2000R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2000Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2000Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2000.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2000Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2000.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2000
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2000C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2000L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2000R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2016
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2016 : List ℕ :=
  [0x4040000000000000800018e00100100000010000000001ff,
    0x4080000000000004800010e00100100000000000000101ff,
    0x5000000000000020800010e00100100000000010000001ff,
    0x8000000000011000000090f00800000000400000000001ff,
    0x8000000000101000000110f00800000000000000008001ff,
    0x8000000012001000000010f00800000000000000020001ff,
    0x8000000020201000000010f00800000000000000400001ff,
    0x8000000040001000000210f00800000002000000000001ff,
    0x8000000100001000000010f00800800010000000000001ff,
    0x8000000400001000000810f00800000000000001000001ff,
    0x8000000800041000000010f00800000000000080000001ff,
    0x8000001000005000000010f00800000000000000000011ff,
    0x8000002080001000000010f00800000000002000000001ff,
    0x8000004000021000000010f00800000000080000000001ff,
    0x8000008000001000000050f00800000008000000000001ff,
    0x8000010000001000000010f01800000000000000000021ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2016
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2016C (i : Fin 16) : ℕ :=
  (#[0x4040000000000000800018e00100100000010000000001ff,
          0x4080000000000004800010e00100100000000000000101ff,
          0x5000000000000020800010e00100100000000010000001ff,
          0x8000000000011000000090f00800000000400000000001ff,
          0x8000000000101000000110f00800000000000000008001ff,
          0x8000000012001000000010f00800000000000000020001ff,
          0x8000000020201000000010f00800000000000000400001ff,
          0x8000000040001000000210f00800000002000000000001ff,
          0x8000000100001000000010f00800800010000000000001ff,
          0x8000000400001000000810f00800000000000001000001ff,
          0x8000000800041000000010f00800000000000080000001ff,
          0x8000001000005000000010f00800000000000000000011ff,
          0x8000002080001000000010f00800000000002000000001ff,
          0x8000004000021000000010f00800000000080000000001ff,
          0x8000008000001000000050f00800000008000000000001ff,
          0x8000010000001000000010f01800000000000000000021ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2016
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2016Code (i : Fin 16) : ℕ :=
  (#[2872, 568, 2008, 3310, 1078, 1222, 1582, 3526, 3742, 1726, 2230, 286, 2662, 3094,
          3670, 358] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2016L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2016Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2016R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2016Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2016Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2016.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2016Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2016.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2016
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2016C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2016L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2016R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2032
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2032 : List ℕ :=
  [0x8000080000401000000010f00800000000200000000001ff,
    0x8008000000001000000014f00800000100000000000001ff,
    0x8010000001001000000010f00800000000000000010001ff,
    0x8040000000001000000018f00800000000010000000001ff,
    0x8080000000001004000010f00800000000000000000101ff,
    0x9000000000001020000010f00800000000000010000001ff,
    0x10000000000080001000030e00030000000040000000001ff,
    0x10000000000800001000410e00000014000040000000001ff,
    0x10000000008000001000010e88001000000040000000001ff,
    0x10000100000000001000011e00002002000040000000001ff,
    0x10002000000000081000010e00080400000040000000001ff,
    0x10004000000000001200010e60000000000040000000001ff,
    0x10900000004000001000010e00000000000040000000041ff,
    0x12000000000000001000012e00240000000040000000001ff,
    0x14000000000000001800010e00100100000040000000001ff,
    0x18000000000001001000010f00800000000040000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2032
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2032C (i : Fin 16) : ℕ :=
  (#[0x8000080000401000000010f00800000000200000000001ff,
          0x8008000000001000000014f00800000100000000000001ff,
          0x8010000001001000000010f00800000000000000010001ff,
          0x8040000000001000000018f00800000000010000000001ff,
          0x8080000000001004000010f00800000000000000000101ff,
          0x9000000000001020000010f00800000000000010000001ff,
          0x10000000000080001000030e00030000000040000000001ff,
          0x10000000000800001000410e00000014000040000000001ff,
          0x10000000008000001000010e88001000000040000000001ff,
          0x10000100000000001000011e00002002000040000000001ff,
          0x10002000000000081000010e00080400000040000000001ff,
          0x10004000000000001200010e60000000000040000000001ff,
          0x10900000004000001000010e00000000000040000000041ff,
          0x12000000000000001000012e00240000000040000000001ff,
          0x14000000000000001800010e00100100000040000000001ff,
          0x18000000000001001000010f00800000000040000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2032
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2032Code (i : Fin 16) : ℕ :=
  (#[3238, 4030, 1150, 2878, 574, 2014, 3020, 3013, 3018, 3012, 3017, 3023, 401, 3021,
          3016, 3022] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2032L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2032Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2032R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2032Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2032Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2032.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2032Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2032.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2032
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2032C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2032L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2032R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2048
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2048 : List ℕ :=
  [0x20000000000010000040090e02000020000400000000001ff,
    0x20000000000100000040110e02000020000000000008001ff,
    0x20000000012000000040010e02000020000000000020001ff,
    0x20000000020200000040010e02000020000000000400001ff,
    0x20000000040000000040210e02000020002000000000001ff,
    0x20000000100000000040010e02000820010000000000001ff,
    0x20000000400000000040810e02000020000000001000001ff,
    0x20000000800040000040010e02000020000000080000001ff,
    0x20000001000004000040010e02000020000000000000011ff,
    0x20000002080000000040010e02000020000002000000001ff,
    0x20000004000020000040010e02000020000080000000001ff,
    0x20000008000000000040050e02000020008000000000001ff,
    0x20000010000000000040010e03000020000000000000021ff,
    0x20000080000400000040010e02000020000200000000001ff,
    0x20008000000000000040014e02000020100000000000001ff,
    0x20010000001000000040010e02000020000000000010001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2048
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2048C (i : Fin 16) : ℕ :=
  (#[0x20000000000010000040090e02000020000400000000001ff,
          0x20000000000100000040110e02000020000000000008001ff,
          0x20000000012000000040010e02000020000000000020001ff,
          0x20000000020200000040010e02000020000000000400001ff,
          0x20000000040000000040210e02000020002000000000001ff,
          0x20000000100000000040010e02000820010000000000001ff,
          0x20000000400000000040810e02000020000000001000001ff,
          0x20000000800040000040010e02000020000000080000001ff,
          0x20000001000004000040010e02000020000000000000011ff,
          0x20000002080000000040010e02000020000002000000001ff,
          0x20000004000020000040010e02000020000080000000001ff,
          0x20000008000000000040050e02000020008000000000001ff,
          0x20000010000000000040010e03000020000000000000021ff,
          0x20000080000400000040010e02000020000200000000001ff,
          0x20008000000000000040014e02000020100000000000001ff,
          0x20010000001000000040010e02000020000000000010001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2048
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2048Code (i : Fin 16) : ℕ :=
  (#[3303, 1071, 1215, 1575, 3519, 3735, 1719, 2223, 279, 2655, 3087, 3663, 351, 3231,
          4023, 1143] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2048L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2048Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2048R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2048Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2048Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2048.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2048Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2048.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2048
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2048C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2048L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2048R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2064
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2064 : List ℕ :=
  [0x20040000000000000040018e02000020000010000000001ff,
    0x20080000000000004040010e02000020000000000000101ff,
    0x21000000000000020040010e02000020000000010000001ff,
    0x30000000000000001040010e02000020000040000000001ff,
    0x80000800000010000000090e04000000000400000000005ff,
    0x80000800000100000000110e04000000000000000008005ff,
    0x80000800012000000000010e04000000000000000020005ff,
    0x80000800020200000000010e04000000000000000400005ff,
    0x80000800040000000000210e04000000002000000000005ff,
    0x80000800100000000000010e04000800010000000000005ff,
    0x80000800400000000000810e04000000000000001000005ff,
    0x80000800800040000000010e04000000000000080000005ff,
    0x80000801000004000000010e04000000000000000000015ff,
    0x80000802080000000000010e04000000000002000000005ff,
    0x80000804000020000000010e04000000000080000000005ff,
    0x80000808000000000000050e04000000008000000000005ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2064
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2064C (i : Fin 16) : ℕ :=
  (#[0x20040000000000000040018e02000020000010000000001ff,
          0x20080000000000004040010e02000020000000000000101ff,
          0x21000000000000020040010e02000020000000010000001ff,
          0x30000000000000001040010e02000020000040000000001ff,
          0x80000800000010000000090e04000000000400000000005ff,
          0x80000800000100000000110e04000000000000000008005ff,
          0x80000800012000000000010e04000000000000000020005ff,
          0x80000800020200000000010e04000000000000000400005ff,
          0x80000800040000000000210e04000000002000000000005ff,
          0x80000800100000000000010e04000800010000000000005ff,
          0x80000800400000000000810e04000000000000001000005ff,
          0x80000800800040000000010e04000000000000080000005ff,
          0x80000801000004000000010e04000000000000000000015ff,
          0x80000802080000000000010e04000000000002000000005ff,
          0x80000804000020000000010e04000000000080000000005ff,
          0x80000808000000000000050e04000000008000000000005ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2064
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2064Code (i : Fin 16) : ℕ :=
  (#[2871, 567, 2007, 3015, 117, 86, 88, 93, 120, 123, 95, 102, 75, 108, 114, 122] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2064L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2064Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2064R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2064Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2064Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2064.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2064Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2064.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2064
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2064C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2064L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2064R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2080
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2080 : List ℕ :=
  [0x80000810000000000000010e05000000000000000000025ff,
    0x80000880000400000000010e04000000000200000000005ff,
    0x80008800000000000000014e04000000100000000000005ff,
    0x80010800001000000000010e04000000000000000010005ff,
    0x80040800000000000000018e04000000000010000000005ff,
    0x80080800000000004000010e04000000000000000000105ff,
    0x81000800000000020000010e04000000000000010000005ff,
    0x90000800000000001000010e04000000000040000000005ff,
    0x400400200000010000000090e00000000040400000000001ff,
    0x400400200000100000000110e00000000040000000008001ff,
    0x400400200012000000000010e00000000040000000020001ff,
    0x400400200020200000000010e00000000040000000400001ff,
    0x400400200040000000000210e00000000042000000000001ff,
    0x400400200100000000000010e00000800050000000000001ff,
    0x400400200400000000000810e00000000040000001000001ff,
    0x400400200800040000000010e00000000040000080000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2080
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2080C (i : Fin 16) : ℕ :=
  (#[0x80000810000000000000010e05000000000000000000025ff,
          0x80000880000400000000010e04000000000200000000005ff,
          0x80008800000000000000014e04000000100000000000005ff,
          0x80010800001000000000010e04000000000000000010005ff,
          0x80040800000000000000018e04000000000010000000005ff,
          0x80080800000000004000010e04000000000000000000105ff,
          0x81000800000000020000010e04000000000000010000005ff,
          0x90000800000000001000010e04000000000040000000005ff,
          0x400400200000010000000090e00000000040400000000001ff,
          0x400400200000100000000110e00000000040000000008001ff,
          0x400400200012000000000010e00000000040000000020001ff,
          0x400400200020200000000010e00000000040000000400001ff,
          0x400400200040000000000210e00000000042000000000001ff,
          0x400400200100000000000010e00000800050000000000001ff,
          0x400400200400000000000810e00000000040000001000001ff,
          0x400400200800040000000010e00000000040000080000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2080
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2080Code (i : Fin 16) : ℕ :=
  (#[76, 116, 127, 87, 111, 79, 99, 113, 3293, 1061, 1205, 1565, 3509, 3725, 1709, 2213] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2080L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2080Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2080R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2080Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2080Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2080.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2080Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2080.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2080
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2080C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2080L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2080R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2096
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2096 : List ℕ :=
  [0x400400201000004000000010e00000000040000000000011ff,
    0x400400202080000000000010e00000000040002000000001ff,
    0x400400204000020000000010e00000000040080000000001ff,
    0x400400208000000000000050e00000000048000000000001ff,
    0x400400210000000000000010e01000000040000000000021ff,
    0x400400280000400000000010e00000000040200000000001ff,
    0x400408200000000000000014e00000000140000000000001ff,
    0x400410200001000000000010e00000000040000000010001ff,
    0x400440200000000000000018e00000000040010000000001ff,
    0x400480200000000004000010e00000000040000000000101ff,
    0x401400200000000020000010e00000000040000010000001ff,
    0x410400200000000001000010e00000000040040000000001ff,
    0x800200400000010000000090e00000000080400000000001ff,
    0x800200400000100000000110e00000000080000000008001ff,
    0x800200400012000000000010e00000000080000000020001ff,
    0x800200400020200000000010e00000000080000000400001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2096
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2096C (i : Fin 16) : ℕ :=
  (#[0x400400201000004000000010e00000000040000000000011ff,
          0x400400202080000000000010e00000000040002000000001ff,
          0x400400204000020000000010e00000000040080000000001ff,
          0x400400208000000000000050e00000000048000000000001ff,
          0x400400210000000000000010e01000000040000000000021ff,
          0x400400280000400000000010e00000000040200000000001ff,
          0x400408200000000000000014e00000000140000000000001ff,
          0x400410200001000000000010e00000000040000000010001ff,
          0x400440200000000000000018e00000000040010000000001ff,
          0x400480200000000004000010e00000000040000000000101ff,
          0x401400200000000020000010e00000000040000010000001ff,
          0x410400200000000001000010e00000000040040000000001ff,
          0x800200400000010000000090e00000000080400000000001ff,
          0x800200400000100000000110e00000000080000000008001ff,
          0x800200400012000000000010e00000000080000000020001ff,
          0x800200400020200000000010e00000000080000000400001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2096
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2096Code (i : Fin 16) : ℕ :=
  (#[269, 2645, 3077, 3653, 341, 3221, 3871, 1133, 2861, 557, 1997, 3005, 3294, 1062,
          1206, 1566] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2096L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2096Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2096R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2096Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2096Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2096.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2096Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2096.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2096
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2096C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2096L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2096R (by decide +kernel)

end Freely290
