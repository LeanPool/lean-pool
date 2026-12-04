/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2

/-! # Candidate 27 grouped 2130 genus 1 column basis 2 merged windows 768

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 768
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW768 : List ℕ :=
  [0x8000000000010e88001000000800000000001ff, 0x8000000000010e88001000400000000000001ff,
    0x8000000000010e88001000800000000000001ff, 0x8000000000010e88001001000000000000001ff,
    0x12000000001010e00000000000000400020001ff,
    0x12000000002010e00000000000000000820001ff,
    0x12000000004010e00000000000004000020001ff,
    0x12000000008010e00000000000000000020401ff,
    0x12000000010010e00000000200000000020001ff,
    0x12000000100010e00000000000000000020081ff,
    0x12000000400010e00000000000000040020001ff,
    0x12000002000010e00000000000000020020001ff,
    0x12000008000010e00000000000000000060001ff,
    0x12000040000010e00000000000000000120001ff,
    0x12000100000010e00000000000000200020001ff,
    0x12000200000010e00000000004000000020001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 768
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW768C (i : Fin 16) : ℕ :=
  (#[0x8000000000010e88001000000800000000001ff, 0x8000000000010e88001000400000000000001ff,
          0x8000000000010e88001000800000000000001ff,
          0x8000000000010e88001001000000000000001ff,
          0x12000000001010e00000000000000400020001ff,
          0x12000000002010e00000000000000000820001ff,
          0x12000000004010e00000000000004000020001ff,
          0x12000000008010e00000000000000000020401ff,
          0x12000000010010e00000000200000000020001ff,
          0x12000000100010e00000000000000000020081ff,
          0x12000000400010e00000000000000040020001ff,
          0x12000002000010e00000000000000020020001ff,
          0x12000008000010e00000000000000000060001ff,
          0x12000040000010e00000000000000000120001ff,
          0x12000100000010e00000000000000200020001ff,
          0x12000200000010e00000000004000000020001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 768
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW768Code (i : Fin 16) : ℕ :=
  (#[3378, 4170, 4242, 4314, 1185, 1174, 1189, 664, 1208, 448, 1181, 1180, 1169, 1171,
          1184, 1201] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW768L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW768Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW768R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW768Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW768Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW768.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW768Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW768.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW768
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW768C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW768L
    candidate27Grouped2130Genus1ColumnBasis2MergedW768R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 784
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW784 : List ℕ :=
  [0x12000400000010e00000000020000000020001ff, 0x12000800000010e00000000000020000020001ff,
    0x12002000000010e00000000000000100020001ff,
    0x20200000001010e00000000000000400400001ff,
    0x20200000002010e00000000000000000c00001ff,
    0x20200000004010e00000000000004000400001ff,
    0x20200000008010e00000000000000000400401ff,
    0x20200000010010e00000000200000000400001ff,
    0x20200000100010e00000000000000000400081ff,
    0x20200000400010e00000000000000040400001ff,
    0x20200002000010e00000000000000020400001ff,
    0x20200008000010e00000000000000000440001ff,
    0x20200040000010e00000000000000000500001ff,
    0x20200100000010e00000000000000200400001ff,
    0x20200200000010e00000000004000000400001ff,
    0x20200400000010e00000000020000000400001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 784
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW784C (i : Fin 16) : ℕ :=
  (#[0x12000400000010e00000000020000000020001ff,
          0x12000800000010e00000000000020000020001ff,
          0x12002000000010e00000000000000100020001ff,
          0x20200000001010e00000000000000400400001ff,
          0x20200000002010e00000000000000000c00001ff,
          0x20200000004010e00000000000004000400001ff,
          0x20200000008010e00000000000000000400401ff,
          0x20200000010010e00000000200000000400001ff,
          0x20200000100010e00000000000000000400081ff,
          0x20200000400010e00000000000000040400001ff,
          0x20200002000010e00000000000000020400001ff,
          0x20200008000010e00000000000000000440001ff,
          0x20200040000010e00000000000000000500001ff,
          0x20200100000010e00000000000000200400001ff,
          0x20200200000010e00000000004000000400001ff,
          0x20200400000010e00000000020000000400001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 784
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW784Code (i : Fin 16) : ℕ :=
  (#[1204, 1192, 1183, 1545, 1534, 1549, 669, 1568, 453, 1541, 1540, 1245, 1389, 1544,
          1561, 1564] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW784L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW784Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW784R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW784Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW784Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW784.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW784Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW784.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW784
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW784C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW784L
    candidate27Grouped2130Genus1ColumnBasis2MergedW784R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 800
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW800 : List ℕ :=
  [0x20200800000010e00000000000020000400001ff, 0x20202000000010e00000000000000100400001ff,
    0x40000000001210e00000000002000400000001ff,
    0x40000000002210e00000000002000000800001ff,
    0x40000000004210e00000000002004000000001ff,
    0x40000000008210e00000000002000000000401ff,
    0x40000000010210e00000000202000000000001ff,
    0x40000000100210e00000000002000000000081ff,
    0x40000000400210e00000000002000040000001ff,
    0x40000002000210e00000000002000020000001ff,
    0x40000008000210e00000000002000000040001ff,
    0x40000040000210e00000000002000000100001ff,
    0x40000100000210e00000000002000200000001ff,
    0x40000200000210e00000000006000000000001ff,
    0x40000400000210e00000000022000000000001ff,
    0x40000800000210e00000000002020000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 800
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW800C (i : Fin 16) : ℕ :=
  (#[0x20200800000010e00000000000020000400001ff,
          0x20202000000010e00000000000000100400001ff,
          0x40000000001210e00000000002000400000001ff,
          0x40000000002210e00000000002000000800001ff,
          0x40000000004210e00000000002004000000001ff,
          0x40000000008210e00000000002000000000401ff,
          0x40000000010210e00000000202000000000001ff,
          0x40000000100210e00000000002000000000081ff,
          0x40000000400210e00000000002000040000001ff,
          0x40000002000210e00000000002000020000001ff,
          0x40000008000210e00000000002000000040001ff,
          0x40000040000210e00000000002000000100001ff,
          0x40000100000210e00000000002000200000001ff,
          0x40000200000210e00000000006000000000001ff,
          0x40000400000210e00000000022000000000001ff,
          0x40000800000210e00000000002020000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 800
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW800Code (i : Fin 16) : ℕ :=
  (#[1552, 1543, 2424, 1632, 2712, 696, 3512, 480, 2136, 2064, 1272, 1416, 2352, 3505,
          3508, 2928] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW800L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW800Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW800R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW800Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW800Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW800.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW800Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW800.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW800
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW800C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW800L
    candidate27Grouped2130Genus1ColumnBasis2MergedW800R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 816
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW816 : List ℕ :=
  [0x40002000000210e00000000002000100000001ff,
    0x100000000001010e00000800010000400000001ff,
    0x100000000002010e00000800010000000800001ff,
    0x100000000004010e00000800010004000000001ff,
    0x100000000008010e00000800010000000000401ff,
    0x100000000010010e00000800210000000000001ff,
    0x100000000100010e00000800010000000000081ff,
    0x100000000400010e00000800010000040000001ff,
    0x100000002000010e00000800010000020000001ff,
    0x100000008000010e00000800010000000040001ff,
    0x100000040000010e00000800010000000100001ff,
    0x100000100000010e00000800010000200000001ff,
    0x100000200000010e00000800014000000000001ff,
    0x100000400000010e00000800030000000000001ff,
    0x100000800000010e00000800010020000000001ff,
    0x100002000000010e00000800010000100000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 816
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW816C (i : Fin 16) : ℕ :=
  (#[0x40002000000210e00000000002000100000001ff,
          0x100000000001010e00000800010000400000001ff,
          0x100000000002010e00000800010000000800001ff,
          0x100000000004010e00000800010004000000001ff,
          0x100000000008010e00000800010000000000401ff,
          0x100000000010010e00000800210000000000001ff,
          0x100000000100010e00000800010000000000081ff,
          0x100000000400010e00000800010000040000001ff,
          0x100000002000010e00000800010000020000001ff,
          0x100000008000010e00000800010000000040001ff,
          0x100000040000010e00000800010000000100001ff,
          0x100000100000010e00000800010000200000001ff,
          0x100000200000010e00000800014000000000001ff,
          0x100000400000010e00000800030000000000001ff,
          0x100000800000010e00000800010020000000001ff,
          0x100002000000010e00000800010000100000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 816
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW816Code (i : Fin 16) : ℕ :=
  (#[2280, 2427, 1635, 2715, 699, 3728, 483, 2139, 2067, 1275, 1419, 2355, 3579, 3724,
          2931, 2283] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW816L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW816Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW816R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW816Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW816Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW816.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW816Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW816.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW816
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW816C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW816L
    candidate27Grouped2130Genus1ColumnBasis2MergedW816R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 832
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW832 : List ℕ :=
  [0x400000000001810e00000000000000401000001ff,
    0x400000000002810e00000000000000001800001ff,
    0x400000000004810e00000000000004001000001ff,
    0x400000000008810e00000000000000001000401ff,
    0x400000000010810e00000000200000001000001ff,
    0x400000000100810e00000000000000001000081ff,
    0x400000000400810e00000000000000041000001ff,
    0x400000002000810e00000000000000021000001ff,
    0x400000008000810e00000000000000001040001ff,
    0x400000040000810e00000000000000001100001ff,
    0x400000100000810e00000000000000201000001ff,
    0x400000200000810e00000000004000001000001ff,
    0x400000400000810e00000000020000001000001ff,
    0x400000800000810e00000000000020001000001ff,
    0x400002000000810e00000000000000101000001ff,
    0x800040000001010e00000000000000480000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 832
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW832C (i : Fin 16) : ℕ :=
  (#[0x400000000001810e00000000000000401000001ff,
          0x400000000002810e00000000000000001800001ff,
          0x400000000004810e00000000000004001000001ff,
          0x400000000008810e00000000000000001000401ff,
          0x400000000010810e00000000200000001000001ff,
          0x400000000100810e00000000000000001000081ff,
          0x400000000400810e00000000000000041000001ff,
          0x400000002000810e00000000000000021000001ff,
          0x400000008000810e00000000000000001040001ff,
          0x400000040000810e00000000000000001100001ff,
          0x400000100000810e00000000000000201000001ff,
          0x400000200000810e00000000004000001000001ff,
          0x400000400000810e00000000020000001000001ff,
          0x400000800000810e00000000000020001000001ff,
          0x400002000000810e00000000000000101000001ff,
          0x800040000001010e00000000000000480000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 832
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW832Code (i : Fin 16) : ℕ :=
  (#[1689, 1607, 1693, 671, 1712, 455, 1685, 1684, 1247, 1391, 1688, 1705, 1708, 1696,
          1687, 2193] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW832L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW832Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW832R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW832Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW832Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW832.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW832Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW832.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW832
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW832C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW832L
    candidate27Grouped2130Genus1ColumnBasis2MergedW832R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 848
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW848 : List ℕ :=
  [0x800040000002010e00000000000000080800001ff,
    0x800040000004010e00000000000004080000001ff,
    0x800040000008010e00000000000000080000401ff,
    0x800040000010010e00000000200000080000001ff,
    0x800040000100010e00000000000000080000081ff,
    0x800040000400010e000000000000000c0000001ff,
    0x800040002000010e000000000000000a0000001ff,
    0x800040008000010e00000000000000080040001ff,
    0x800040040000010e00000000000000080100001ff,
    0x800040100000010e00000000000000280000001ff,
    0x800040200000010e00000000004000080000001ff,
    0x800040400000010e00000000020000080000001ff,
    0x800040800000010e00000000000020080000001ff,
    0x800042000000010e00000000000000180000001ff,
    0x1000004000001010e00000000000000400000011ff,
    0x1000004000002010e00000000000000000800011ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 848
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW848C (i : Fin 16) : ℕ :=
  (#[0x800040000002010e00000000000000080800001ff,
          0x800040000004010e00000000000004080000001ff,
          0x800040000008010e00000000000000080000401ff,
          0x800040000010010e00000000200000080000001ff,
          0x800040000100010e00000000000000080000081ff,
          0x800040000400010e000000000000000c0000001ff,
          0x800040002000010e000000000000000a0000001ff,
          0x800040008000010e00000000000000080040001ff,
          0x800040040000010e00000000000000080100001ff,
          0x800040100000010e00000000000000280000001ff,
          0x800040200000010e00000000004000080000001ff,
          0x800040400000010e00000000020000080000001ff,
          0x800040800000010e00000000000020080000001ff,
          0x800042000000010e00000000000000180000001ff,
          0x1000004000001010e00000000000000400000011ff,
          0x1000004000002010e00000000000000000800011ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 848
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW848Code (i : Fin 16) : ℕ :=
  (#[1614, 2197, 678, 2216, 462, 2118, 2046, 1254, 1398, 2192, 2209, 2212, 2200, 2191,
          249, 238] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW848L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW848Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW848R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW848Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW848Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW848.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW848Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW848.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW848
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW848C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW848L
    candidate27Grouped2130Genus1ColumnBasis2MergedW848R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 864
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW864 : List ℕ :=
  [0x1000004000004010e00000000000004000000011ff,
    0x1000004000008010e00000000000000000000411ff,
    0x1000004000010010e00000000200000000000011ff,
    0x1000004000100010e00000000000000000000091ff,
    0x1000004000400010e00000000000000040000011ff,
    0x1000004002000010e00000000000000020000011ff,
    0x1000004008000010e00000000000000000040011ff,
    0x1000004040000010e00000000000000000100011ff,
    0x1000004100000010e00000000000000200000011ff,
    0x1000004200000010e00000000004000000000011ff,
    0x1000004400000010e00000000020000000000011ff,
    0x1000004800000010e00000000000020000000011ff,
    0x1000006000000010e00000000000000100000011ff,
    0x2080000000001010e00000000000002400000001ff,
    0x2080000000002010e00000000000002000800001ff,
    0x2080000000004010e00000000000006000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 864
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW864C (i : Fin 16) : ℕ :=
  (#[0x1000004000004010e00000000000004000000011ff,
          0x1000004000008010e00000000000000000000411ff,
          0x1000004000010010e00000000200000000000011ff,
          0x1000004000100010e00000000000000000000091ff,
          0x1000004000400010e00000000000000040000011ff,
          0x1000004002000010e00000000000000020000011ff,
          0x1000004008000010e00000000000000000040011ff,
          0x1000004040000010e00000000000000000100011ff,
          0x1000004100000010e00000000000000200000011ff,
          0x1000004200000010e00000000004000000000011ff,
          0x1000004400000010e00000000020000000000011ff,
          0x1000004800000010e00000000000020000000011ff,
          0x1000006000000010e00000000000000100000011ff,
          0x2080000000001010e00000000000002400000001ff,
          0x2080000000002010e00000000000002000800001ff,
          0x2080000000004010e00000000000006000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 864
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW864Code (i : Fin 16) : ℕ :=
  (#[253, 225, 272, 222, 245, 244, 233, 235, 248, 265, 268, 256, 247, 2412, 1620, 2629] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW864L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW864Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW864R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW864Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW864Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW864.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW864Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW864.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW864
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW864C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW864L
    candidate27Grouped2130Genus1ColumnBasis2MergedW864R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 880
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW880 : List ℕ :=
  [0x2080000000008010e00000000000002000000401ff,
    0x2080000000010010e00000000200002000000001ff,
    0x2080000000100010e00000000000002000000081ff,
    0x2080000000400010e00000000000002040000001ff,
    0x2080000002000010e00000000000002020000001ff,
    0x2080000008000010e00000000000002000040001ff,
    0x2080000040000010e00000000000002000100001ff,
    0x2080000100000010e00000000000002200000001ff,
    0x2080000200000010e00000000004002000000001ff,
    0x2080000400000010e00000000020002000000001ff,
    0x2080000800000010e00000000000022000000001ff,
    0x2080002000000010e00000000000002100000001ff,
    0x4000020000001010e00000000000080400000001ff,
    0x4000020000002010e00000000000080000800001ff,
    0x4000020000004010e00000000000084000000001ff,
    0x4000020000008010e00000000000080000000401ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 880
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW880C (i : Fin 16) : ℕ :=
  (#[0x2080000000008010e00000000000002000000401ff,
          0x2080000000010010e00000000200002000000001ff,
          0x2080000000100010e00000000000002000000081ff,
          0x2080000000400010e00000000000002040000001ff,
          0x2080000002000010e00000000000002020000001ff,
          0x2080000008000010e00000000000002000040001ff,
          0x2080000040000010e00000000000002000100001ff,
          0x2080000100000010e00000000000002200000001ff,
          0x2080000200000010e00000000004002000000001ff,
          0x2080000400000010e00000000020002000000001ff,
          0x2080000800000010e00000000000022000000001ff,
          0x2080002000000010e00000000000002100000001ff,
          0x4000020000001010e00000000000080400000001ff,
          0x4000020000002010e00000000000080000800001ff,
          0x4000020000004010e00000000000084000000001ff,
          0x4000020000008010e00000000000080000000401ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 880
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW880Code (i : Fin 16) : ℕ :=
  (#[684, 2648, 468, 2124, 2052, 1260, 1404, 2340, 2641, 2644, 2632, 2268, 2418, 1626,
          2706, 690] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW880L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW880Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW880R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW880Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW880Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW880.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW880Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW880.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW880
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW880C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW880L
    candidate27Grouped2130Genus1ColumnBasis2MergedW880R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 896
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW896 : List ℕ :=
  [0x4000020000010010e00000000200080000000001ff,
    0x4000020000100010e00000000000080000000081ff,
    0x4000020000400010e00000000000080040000001ff,
    0x4000020002000010e00000000000080020000001ff,
    0x4000020008000010e00000000000080000040001ff,
    0x4000020040000010e00000000000080000100001ff,
    0x4000020100000010e00000000000080200000001ff,
    0x4000020200000010e00000000004080000000001ff,
    0x4000020400000010e00000000020080000000001ff,
    0x4000020800000010e000000000000a0000000001ff,
    0x4000022000000010e00000000000080100000001ff,
    0x8000000000001050e00000000008000400000001ff,
    0x8000000000002050e00000000008000000800001ff,
    0x8000000000004050e00000000008004000000001ff,
    0x8000000000008050e00000000008000000000401ff,
    0x8000000000010050e00000000208000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 896
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW896C (i : Fin 16) : ℕ :=
  (#[0x4000020000010010e00000000200080000000001ff,
          0x4000020000100010e00000000000080000000081ff,
          0x4000020000400010e00000000000080040000001ff,
          0x4000020002000010e00000000000080020000001ff,
          0x4000020008000010e00000000000080000040001ff,
          0x4000020040000010e00000000000080000100001ff,
          0x4000020100000010e00000000000080200000001ff,
          0x4000020200000010e00000000004080000000001ff,
          0x4000020400000010e00000000020080000000001ff,
          0x4000020800000010e000000000000a0000000001ff,
          0x4000022000000010e00000000000080100000001ff,
          0x8000000000001050e00000000008000400000001ff,
          0x8000000000002050e00000000008000000800001ff,
          0x8000000000004050e00000000008004000000001ff,
          0x8000000000008050e00000000008000000000401ff,
          0x8000000000010050e00000000208000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 896
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW896Code (i : Fin 16) : ℕ :=
  (#[3080, 474, 2130, 2058, 1266, 1410, 2346, 3073, 3076, 2922, 2274, 2426, 1634, 2714,
          698, 3656] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW896L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW896Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW896R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW896Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW896Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW896.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW896Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW896.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW896
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW896C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW896L
    candidate27Grouped2130Genus1ColumnBasis2MergedW896R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 912
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW912 : List ℕ :=
  [0x8000000000100050e00000000008000000000081ff,
    0x8000000000400050e00000000008000040000001ff,
    0x8000000002000050e00000000008000020000001ff,
    0x8000000008000050e00000000008000000040001ff,
    0x8000000040000050e00000000008000000100001ff,
    0x8000000100000050e00000000008000200000001ff,
    0x8000000200000050e0000000000c000000000001ff,
    0x8000000400000050e00000000028000000000001ff,
    0x8000000800000050e00000000008020000000001ff,
    0x8000002000000050e00000000008000100000001ff,
    0x10000000000001010e01000000000000400000021ff,
    0x10000000000002010e01000000000000000800021ff,
    0x10000000000004010e01000000000004000000021ff,
    0x10000000000008010e01000000000000000000421ff,
    0x10000000000010010e01000000200000000000021ff,
    0x10000000000100010e010000000000000000000a1ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 912
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW912C (i : Fin 16) : ℕ :=
  (#[0x8000000000100050e00000000008000000000081ff,
          0x8000000000400050e00000000008000040000001ff,
          0x8000000002000050e00000000008000020000001ff,
          0x8000000008000050e00000000008000000040001ff,
          0x8000000040000050e00000000008000000100001ff,
          0x8000000100000050e00000000008000200000001ff,
          0x8000000200000050e0000000000c000000000001ff,
          0x8000000400000050e00000000028000000000001ff,
          0x8000000800000050e00000000008020000000001ff,
          0x8000002000000050e00000000008000100000001ff,
          0x10000000000001010e01000000000000400000021ff,
          0x10000000000002010e01000000000000000800021ff,
          0x10000000000004010e01000000000004000000021ff,
          0x10000000000008010e01000000000000000000421ff,
          0x10000000000010010e01000000200000000000021ff,
          0x10000000000100010e010000000000000000000a1ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 912
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW912Code (i : Fin 16) : ℕ :=
  (#[482, 2138, 2066, 1274, 1418, 2354, 3578, 3652, 2930, 2282, 321, 310, 325, 297, 344,
          294] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW912L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW912Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW912R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW912Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW912Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW912.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW912Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW912.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW912
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW912C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW912L
    candidate27Grouped2130Genus1ColumnBasis2MergedW912R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 928
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW928 : List ℕ :=
  [0x10000000000400010e01000000000000040000021ff,
    0x10000000002000010e01000000000000020000021ff,
    0x10000000008000010e01000000000000000040021ff,
    0x10000000040000010e01000000000000000100021ff,
    0x10000000100000010e01000000000000200000021ff,
    0x10000000200000010e01000000004000000000021ff,
    0x10000000400000010e01000000020000000000021ff,
    0x10000000800000010e01000000000020000000021ff,
    0x10000002000000010e01000000000000100000021ff,
    0x80000400000001010e00000000000200400000001ff,
    0x80000400000002010e00000000000200000800001ff,
    0x80000400000004010e00000000000204000000001ff,
    0x80000400000008010e00000000000200000000401ff,
    0x80000400000010010e00000000200200000000001ff,
    0x80000400000100010e00000000000200000000081ff,
    0x80000400000400010e00000000000200040000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 928
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW928C (i : Fin 16) : ℕ :=
  (#[0x10000000000400010e01000000000000040000021ff,
          0x10000000002000010e01000000000000020000021ff,
          0x10000000008000010e01000000000000000040021ff,
          0x10000000040000010e01000000000000000100021ff,
          0x10000000100000010e01000000000000200000021ff,
          0x10000000200000010e01000000004000000000021ff,
          0x10000000400000010e01000000020000000000021ff,
          0x10000000800000010e01000000000020000000021ff,
          0x10000002000000010e01000000000000100000021ff,
          0x80000400000001010e00000000000200400000001ff,
          0x80000400000002010e00000000000200000800001ff,
          0x80000400000004010e00000000000204000000001ff,
          0x80000400000008010e00000000000200000000401ff,
          0x80000400000010010e00000000200200000000001ff,
          0x80000400000100010e00000000000200000000081ff,
          0x80000400000400010e00000000000200040000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 928
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW928Code (i : Fin 16) : ℕ :=
  (#[317, 316, 305, 307, 320, 337, 340, 328, 319, 2420, 1628, 2708, 692, 3224, 476,
          2132] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW928L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW928Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW928R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW928Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW928Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW928.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW928Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW928.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW928
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW928C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW928L
    candidate27Grouped2130Genus1ColumnBasis2MergedW928R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 944
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW944 : List ℕ :=
  [0x80000400002000010e00000000000200020000001ff,
    0x80000400008000010e00000000000200000040001ff,
    0x80000400040000010e00000000000200000100001ff,
    0x80000400100000010e00000000000200200000001ff,
    0x80000400200000010e00000000004200000000001ff,
    0x80000400400000010e00000000020200000000001ff,
    0x80000400800000010e00000000000220000000001ff,
    0x80000402000000010e00000000000200100000001ff,
    0x100000000000000011e00002002000000000000003ff,
    0x100000000000000011e00002002000000000000009ff,
    0x100000000000000011e00002002000000000001001ff,
    0x100000000000000011e00002002000000000080001ff,
    0x100000000000000011e00002002000000000200001ff,
    0x100000000000000011e00002002000000008000001ff,
    0x100000000000000011e00002002000000800000001ff,
    0x100000000000000011e00002002000001000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 944
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW944C (i : Fin 16) : ℕ :=
  (#[0x80000400002000010e00000000000200020000001ff,
          0x80000400008000010e00000000000200000040001ff,
          0x80000400040000010e00000000000200000100001ff,
          0x80000400100000010e00000000000200200000001ff,
          0x80000400200000010e00000000004200000000001ff,
          0x80000400400000010e00000000020200000000001ff,
          0x80000400800000010e00000000000220000000001ff,
          0x80000402000000010e00000000000200100000001ff,
          0x100000000000000011e00002002000000000000003ff,
          0x100000000000000011e00002002000000000000009ff,
          0x100000000000000011e00002002000000000001001ff,
          0x100000000000000011e00002002000000000080001ff,
          0x100000000000000011e00002002000000000200001ff,
          0x100000000000000011e00002002000000008000001ff,
          0x100000000000000011e00002002000000800000001ff,
          0x100000000000000011e00002002000001000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 944
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW944Code (i : Fin 16) : ℕ :=
  (#[2060, 1268, 1412, 2348, 3217, 3220, 2924, 2276, 60, 204, 852, 1356, 1500, 1932, 2508,
          2580] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW944L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW944Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW944R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW944Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW944Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW944.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW944Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW944.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW944
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW944C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW944L
    candidate27Grouped2130Genus1ColumnBasis2MergedW944R (by decide +kernel)

end Freely290
