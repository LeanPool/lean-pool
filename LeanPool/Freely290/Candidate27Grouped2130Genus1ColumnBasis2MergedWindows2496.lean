/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2

/-! # Candidate 27 grouped 2130 genus 1 column basis 2 merged windows 2496

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2496
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2496 : List ℕ :=
  [0x80000000040000080000080030e00030000000000000002001ff,
    0x80000000040000800000080410e00000014000000000002001ff,
    0x80000000040008000000080010e88001000000000000002001ff,
    0x80000000140000000000080011e00002002000000000002001ff,
    0x80000002040000000080080010e00080400000000000002001ff,
    0x80000004040000000000280010e60000000000000000002001ff,
    0x80000900040004000000080010e00000000000000000002041ff,
    0x80002000040000000000080012e00240000000000000002001ff,
    0x80004000040000000000880010e00100100000000000002001ff,
    0x80008000040000001000080010f00800000000000000002001ff,
    0x800200000400000000000c0010e02000020000000000002001ff,
    0x80080000840000000000080010e04000000000000000002005ff,
    0x80400400240000000000080010e00000000040000000002001ff,
    0x80800200440000000000080010e00000000080000000002001ff,
    0x81040001040000000000080010e00000000001000000002001ff,
    0x84000020040000000000080010e00000200000000000002801ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2496
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2496C (i : Fin 16) : ℕ :=
  (#[0x80000000040000080000080030e00030000000000000002001ff,
          0x80000000040000800000080410e00000014000000000002001ff,
          0x80000000040008000000080010e88001000000000000002001ff,
          0x80000000140000000000080011e00002002000000000002001ff,
          0x80000002040000000080080010e00080400000000000002001ff,
          0x80000004040000000000280010e60000000000000000002001ff,
          0x80000900040004000000080010e00000000000000000002041ff,
          0x80002000040000000000080012e00240000000000000002001ff,
          0x80004000040000000000880010e00100100000000000002001ff,
          0x80008000040000001000080010f00800000000000000002001ff,
          0x800200000400000000000c0010e02000020000000000002001ff,
          0x80080000840000000000080010e04000000000000000002005ff,
          0x80400400240000000000080010e00000000040000000002001ff,
          0x80800200440000000000080010e00000000080000000002001ff,
          0x81040001040000000000080010e00000000001000000002001ff,
          0x84000020040000000000080010e00000200000000000002801ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2496
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2496Code (i : Fin 16) : ℕ :=
  (#[932, 925, 930, 924, 929, 935, 372, 933, 928, 934, 927, 84, 917, 918, 911, 732] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2496L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2496Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2496R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2496Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2496Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2496.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2496Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2496.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2496
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2496C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2496L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2496R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2512
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2512 : List ℕ :=
  [0x90000000060000000000080010e00000080000000002002001ff,
    0xa0200000040000000000080010e00000040000000000006001ff,
    0xc0100000040000008000080010e00000000000000000002201ff,
    0x100000000000000080000020030e00430008000000000000001ff,
    0x100000000000000800000020410e0040001c000000000000001ff,
    0x100000000000008000000020010e88401008000000000000001ff,
    0x100000000100000000000020011e0040200a000000000000001ff,
    0x100000002000000000080020010e00480408000000000000001ff,
    0x100000004000000000000220010e60400008000000000000001ff,
    0x100000900000004000000020010e00400008000000000000041ff,
    0x100002000000000000000020012e00640008000000000000001ff,
    0x100004000000000000000820010e00500108000000000000001ff,
    0x100008000000000001000020010f00c00008000000000000001ff,
    0x100020000000000000000060010e02400028000000000000001ff,
    0x100080000800000000000020010e04400008000000000000005ff,
    0x100400400200000000000020010e00400008040000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2512
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2512C (i : Fin 16) : ℕ :=
  (#[0x90000000060000000000080010e00000080000000002002001ff,
          0xa0200000040000000000080010e00000040000000000006001ff,
          0xc0100000040000008000080010e00000000000000000002201ff,
          0x100000000000000080000020030e00430008000000000000001ff,
          0x100000000000000800000020410e0040001c000000000000001ff,
          0x100000000000008000000020010e88401008000000000000001ff,
          0x100000000100000000000020011e0040200a000000000000001ff,
          0x100000002000000000080020010e00480408000000000000001ff,
          0x100000004000000000000220010e60400008000000000000001ff,
          0x100000900000004000000020010e00400008000000000000041ff,
          0x100002000000000000000020012e00640008000000000000001ff,
          0x100004000000000000000820010e00500108000000000000001ff,
          0x100008000000000001000020010f00c00008000000000000001ff,
          0x100020000000000000000060010e02400028000000000000001ff,
          0x100080000800000000000020010e04400008000000000000005ff,
          0x100400400200000000000020010e00400008040000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2512
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2512Code (i : Fin 16) : ℕ :=
  (#[888, 877, 588, 4532, 4454, 4530, 4382, 4529, 4535, 422, 4533, 4528, 4534, 4527, 134,
          3878] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2512L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2512Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2512R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2512Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2512Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2512.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2512Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2512.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2512
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2512C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2512L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2512R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2528
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2528 : List ℕ :=
  [0x100800200400000000000020010e00400008080000000000001ff,
    0x101040001000000000000020010e00400008001000000000001ff,
    0x104000020000000000000020010e00400208000000000000801ff,
    0x110000000020000000000020010e00400088000000002000001ff,
    0x120200000000000000000020010e00400048000000000004001ff,
    0x140100000000000008000020010e00400008000000000000201ff,
    0x1800000000400000000000a0010e00400008000000000002001ff,
    0x2000000000200080000000030e1003c000000000000000001ff,
    0x2000000000200800000000410e1000c014000000000000001ff,
    0x2000000000208000000000010e9800d000000000000000001ff,
    0x2000000100200000000000011e1000e002000000000000001ff,
    0x2000002000200000080000010e1008c400000000000000001ff,
    0x2000004000200000000200010e7000c000000000000000001ff,
    0x2000900000204000000000010e1000c000000000000000041ff,
    0x2002000000200000000000012e1024c000000000000000001ff,
    0x2004000000200000000800010e1010c100000000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2528
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2528C (i : Fin 16) : ℕ :=
  (#[0x100800200400000000000020010e00400008080000000000001ff,
          0x101040001000000000000020010e00400008001000000000001ff,
          0x104000020000000000000020010e00400208000000000000801ff,
          0x110000000020000000000020010e00400088000000002000001ff,
          0x120200000000000000000020010e00400048000000000004001ff,
          0x140100000000000008000020010e00400008000000000000201ff,
          0x1800000000400000000000a0010e00400008000000000002001ff,
          0x2000000000200080000000030e1003c000000000000000001ff,
          0x2000000000200800000000410e1000c014000000000000001ff,
          0x2000000000208000000000010e9800d000000000000000001ff,
          0x2000000100200000000000011e1000e002000000000000001ff,
          0x2000002000200000080000010e1008c400000000000000001ff,
          0x2000004000200000000200010e7000c000000000000000001ff,
          0x2000900000204000000000010e1000c000000000000000041ff,
          0x2002000000200000000000012e1024c000000000000000001ff,
          0x2004000000200000000800010e1010c100000000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2528
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2528Code (i : Fin 16) : ℕ :=
  (#[3950, 3446, 782, 1790, 998, 638, 926, 4892, 4459, 4819, 4387, 4747, 4895, 427, 4893,
          4675] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2528L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2528Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2528R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2528Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2528Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2528.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2528Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2528.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2528
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2528C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2528L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2528R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2544
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2544 : List ℕ :=
  [0x2008000000200001000000010f1080c000000000000000001ff,
    0x2020000000200000000040010e1200c020000000000000001ff,
    0x2080000800200000000000010e1400c000000000000000005ff,
    0x2400400200200000000000010e1000c000040000000000001ff,
    0x2800200400200000000000010e1000c000080000000000001ff,
    0x3040001000200000000000010e1000c000001000000000001ff,
    0x6000020000200000000000010e1000c200000000000000801ff,
    0x12000000020200000000000010e1000c080000000002000001ff,
    0x22200000000200000000000010e1000c040000000000004001ff,
    0x42100000000200008000000010e1000c000000000000000201ff,
    0x82000000040200000000080010e1000c000000000000002001ff,
    0x102000000000200000000020010e1040c008000000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2544
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2544C (i : Fin 12) : ℕ :=
  (#[0x2008000000200001000000010f1080c000000000000000001ff,
          0x2020000000200000000040010e1200c020000000000000001ff,
          0x2080000800200000000000010e1400c000000000000000005ff,
          0x2400400200200000000000010e1000c000040000000000001ff,
          0x2800200400200000000000010e1000c000080000000000001ff,
          0x3040001000200000000000010e1000c000001000000000001ff,
          0x6000020000200000000000010e1000c200000000000000801ff,
          0x12000000020200000000000010e1000c080000000002000001ff,
          0x22200000000200000000000010e1000c040000000000004001ff,
          0x42100000000200008000000010e1000c000000000000000201ff,
          0x82000000040200000000080010e1000c000000000000002001ff,
          0x102000000000200000000020010e1040c008000000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 2544
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW2544Code (i : Fin 12) : ℕ :=
  (#[4894, 4603, 139, 3883, 3955, 3451, 787, 1795, 1003, 643, 931, 4531] : Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW2544L (i : Fin 12) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW2544Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW2544R (i : Fin 12) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW2544Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2544Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2544.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW2544Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW2544.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW2544
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW2544C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW2544L
    candidate27Grouped2130Genus1ColumnBasis2MergedW2544R (by decide +kernel)

end Freely290
