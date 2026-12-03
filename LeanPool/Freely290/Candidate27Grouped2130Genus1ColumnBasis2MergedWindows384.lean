/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2

/-! # Candidate 27 grouped 2130 genus 1 column basis 2 merged windows 384

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 384
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW384 : List ℕ :=
  [0x800100010e00000000000020000000081ff, 0x800400010e00000000000020040000001ff,
    0x802000010e00000000000020020000001ff, 0x808000010e00000000000020000040001ff,
    0x840000010e00000000000020000100001ff, 0x900000010e00000000000020200000001ff,
    0xa00000010e00000000004020000000001ff, 0xc00000010e00000000020020000000001ff,
    0x2000001010e00000000000000500000001ff, 0x2000002010e00000000000000100800001ff,
    0x2000004010e00000000000004100000001ff, 0x2000008010e00000000000000100000401ff,
    0x2000010010e00000000200000100000001ff, 0x2000100010e00000000000000100000081ff,
    0x2000400010e00000000000000140000001ff, 0x2002000010e00000000000000120000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 384
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW384C (i : Fin 16) : ℕ :=
  (#[0x800100010e00000000000020000000081ff, 0x800400010e00000000000020040000001ff,
          0x802000010e00000000000020020000001ff, 0x808000010e00000000000020000040001ff,
          0x840000010e00000000000020000100001ff, 0x900000010e00000000000020200000001ff,
          0xa00000010e00000000004020000000001ff, 0xc00000010e00000000020020000000001ff,
          0x2000001010e00000000000000500000001ff, 0x2000002010e00000000000000100800001ff,
          0x2000004010e00000000000004100000001ff, 0x2000008010e00000000000000100000401ff,
          0x2000010010e00000000200000100000001ff, 0x2000100010e00000000000000100000081ff,
          0x2000400010e00000000000000140000001ff,
          0x2002000010e00000000000000120000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 384
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW384Code (i : Fin 16) : ℕ :=
  (#[472, 2128, 2056, 1264, 1408, 2344, 2929, 2932, 2265, 1615, 2269, 679, 2288, 463,
          2119, 2047] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW384L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW384Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW384R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW384Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW384Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW384.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW384Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW384.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW384
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW384C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW384L
    candidate27Grouped2130Genus1ColumnBasis2MergedW384R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 400
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW400 : List ℕ :=
  [0x2008000010e00000000000000100040001ff, 0x2040000010e00000000000000100100001ff,
    0x2100000010e00000000000000300000001ff, 0x2200000010e00000000004000100000001ff,
    0x2400000010e00000000020000100000001ff, 0x2800000010e00000000000020100000001ff,
    0x10000000090e00000000000400000000003ff, 0x10000000090e00000000000400000000009ff,
    0x10000000090e00000000000400000001001ff, 0x10000000090e00000000000400000080001ff,
    0x10000000090e00000000000400000200001ff, 0x10000000090e00000000000400008000001ff,
    0x10000000090e00000000000400800000001ff, 0x10000000090e00000000000401000000001ff,
    0x10000000090e00000000000408000000001ff, 0x10000000090e00000000000500000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 400
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW400C (i : Fin 16) : ℕ :=
  (#[0x2008000010e00000000000000100040001ff, 0x2040000010e00000000000000100100001ff,
          0x2100000010e00000000000000300000001ff, 0x2200000010e00000000004000100000001ff,
          0x2400000010e00000000020000100000001ff, 0x2800000010e00000000000020100000001ff,
          0x10000000090e00000000000400000000003ff,
          0x10000000090e00000000000400000000009ff,
          0x10000000090e00000000000400000001001ff,
          0x10000000090e00000000000400000080001ff,
          0x10000000090e00000000000400000200001ff,
          0x10000000090e00000000000400008000001ff,
          0x10000000090e00000000000400800000001ff,
          0x10000000090e00000000000401000000001ff,
          0x10000000090e00000000000408000000001ff,
          0x10000000090e00000000000500000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 400
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW400Code (i : Fin 16) : ℕ :=
  (#[1255, 1399, 2264, 2281, 2284, 2272, 45, 189, 837, 1341, 1485, 1917, 2493, 2565, 2781,
          3141] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW400L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW400Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW400R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW400Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW400Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW400.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW400Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW400.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW400
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW400C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW400L
    candidate27Grouped2130Genus1ColumnBasis2MergedW400R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 416
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW416 : List ℕ :=
  [0x10000000090e00000000000c00000000001ff, 0x10000000090e00000000400400000000001ff,
    0x10000000090e00000000800400000000001ff, 0x10000000090e00000001000400000000001ff,
    0x100000000110e00000000000000000008003ff, 0x100000000110e00000000000000000008009ff,
    0x100000000110e00000000000000000009001ff, 0x100000000110e00000000000000000088001ff,
    0x100000000110e00000000000000000208001ff, 0x100000000110e00000000000000008008001ff,
    0x100000000110e00000000000000800008001ff, 0x100000000110e00000000000001000008001ff,
    0x100000000110e00000000000008000008001ff, 0x100000000110e00000000000100000008001ff,
    0x100000000110e00000000000800000008001ff, 0x100000000110e00000000400000000008001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 416
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW416C (i : Fin 16) : ℕ :=
  (#[0x10000000090e00000000000c00000000001ff, 0x10000000090e00000000400400000000001ff,
          0x10000000090e00000000800400000000001ff,
          0x10000000090e00000001000400000000001ff,
          0x100000000110e00000000000000000008003ff,
          0x100000000110e00000000000000000008009ff,
          0x100000000110e00000000000000000009001ff,
          0x100000000110e00000000000000000088001ff,
          0x100000000110e00000000000000000208001ff,
          0x100000000110e00000000000000008008001ff,
          0x100000000110e00000000000000800008001ff,
          0x100000000110e00000000000001000008001ff,
          0x100000000110e00000000000008000008001ff,
          0x100000000110e00000000000100000008001ff,
          0x100000000110e00000000000800000008001ff,
          0x100000000110e00000000400000000008001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 416
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW416Code (i : Fin 16) : ℕ :=
  (#[3286, 3297, 3298, 3299, 14, 158, 806, 1026, 1028, 1034, 1042, 1043, 1046, 1051, 1054,
          1065] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW416L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW416Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW416R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW416Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW416Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW416.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW416Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW416.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW416
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW416C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW416L
    candidate27Grouped2130Genus1ColumnBasis2MergedW416R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 432
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW432 : List ℕ :=
  [0x100000000110e00000000800000000008001ff, 0x100000000110e00000001000000000008001ff,
    0x12000000000010e00000000000000000020003ff,
    0x12000000000010e00000000000000000020009ff,
    0x12000000000010e00000000000000000021001ff,
    0x12000000000010e000000000000000000a0001ff,
    0x12000000000010e00000000000000000220001ff,
    0x12000000000010e00000000000000008020001ff,
    0x12000000000010e00000000000000800020001ff,
    0x12000000000010e00000000000001000020001ff,
    0x12000000000010e00000000000008000020001ff,
    0x12000000000010e00000000000100000020001ff,
    0x12000000000010e00000000000800000020001ff,
    0x12000000000010e00000000400000000020001ff,
    0x12000000000010e00000000800000000020001ff,
    0x12000000000010e00000001000000000020001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 432
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW432C (i : Fin 16) : ℕ :=
  (#[0x100000000110e00000000800000000008001ff, 0x100000000110e00000001000000000008001ff,
          0x12000000000010e00000000000000000020003ff,
          0x12000000000010e00000000000000000020009ff,
          0x12000000000010e00000000000000000021001ff,
          0x12000000000010e000000000000000000a0001ff,
          0x12000000000010e00000000000000000220001ff,
          0x12000000000010e00000000000000008020001ff,
          0x12000000000010e00000000000000800020001ff,
          0x12000000000010e00000000000001000020001ff,
          0x12000000000010e00000000000008000020001ff,
          0x12000000000010e00000000000100000020001ff,
          0x12000000000010e00000000000800000020001ff,
          0x12000000000010e00000000400000000020001ff,
          0x12000000000010e00000000800000000020001ff,
          0x12000000000010e00000001000000000020001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 432
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW432Code (i : Fin 16) : ℕ :=
  (#[1066, 1067, 16, 160, 808, 1170, 1172, 1178, 1186, 1187, 1190, 1195, 1198, 1209, 1210,
          1211] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW432L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW432Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW432R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW432Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW432Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW432.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW432Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW432.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW432
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW432C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW432L
    candidate27Grouped2130Genus1ColumnBasis2MergedW432R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 448
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW448 : List ℕ :=
  [0x20200000000010e00000000000000000400003ff, 0x20200000000010e00000000000000000400009ff,
    0x20200000000010e00000000000000000401001ff,
    0x20200000000010e00000000000000000480001ff,
    0x20200000000010e00000000000000000600001ff,
    0x20200000000010e00000000000000008400001ff,
    0x20200000000010e00000000000000800400001ff,
    0x20200000000010e00000000000001000400001ff,
    0x20200000000010e00000000000008000400001ff,
    0x20200000000010e00000000000100000400001ff,
    0x20200000000010e00000000000800000400001ff,
    0x20200000000010e00000000400000000400001ff,
    0x20200000000010e00000000800000000400001ff,
    0x20200000000010e00000001000000000400001ff,
    0x40000000000210e00000000002000000000003ff,
    0x40000000000210e00000000002000000000009ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 448
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW448C (i : Fin 16) : ℕ :=
  (#[0x20200000000010e00000000000000000400003ff,
          0x20200000000010e00000000000000000400009ff,
          0x20200000000010e00000000000000000401001ff,
          0x20200000000010e00000000000000000480001ff,
          0x20200000000010e00000000000000000600001ff,
          0x20200000000010e00000000000000008400001ff,
          0x20200000000010e00000000000000800400001ff,
          0x20200000000010e00000000000001000400001ff,
          0x20200000000010e00000000000008000400001ff,
          0x20200000000010e00000000000100000400001ff,
          0x20200000000010e00000000000800000400001ff,
          0x20200000000010e00000000400000000400001ff,
          0x20200000000010e00000000800000000400001ff,
          0x20200000000010e00000001000000000400001ff,
          0x40000000000210e00000000002000000000003ff,
          0x40000000000210e00000000002000000000009ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 448
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW448Code (i : Fin 16) : ℕ :=
  (#[21, 165, 813, 1317, 1461, 1538, 1546, 1547, 1550, 1555, 1558, 1569, 1570, 1571, 48,
          192] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW448L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW448Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW448R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW448Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW448Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW448.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW448Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW448.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW448
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW448C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW448L
    candidate27Grouped2130Genus1ColumnBasis2MergedW448R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 464
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW464 : List ℕ :=
  [0x40000000000210e00000000002000000001001ff, 0x40000000000210e00000000002000000080001ff,
    0x40000000000210e00000000002000000200001ff,
    0x40000000000210e00000000002000008000001ff,
    0x40000000000210e00000000002000800000001ff,
    0x40000000000210e00000000002001000000001ff,
    0x40000000000210e00000000002008000000001ff,
    0x40000000000210e00000000002100000000001ff,
    0x40000000000210e00000000002800000000001ff,
    0x40000000000210e00000000402000000000001ff,
    0x40000000000210e00000000802000000000001ff,
    0x40000000000210e00000001002000000000001ff,
    0x100000000000010e00000800010000000000003ff,
    0x100000000000010e00000800010000000000009ff,
    0x100000000000010e00000800010000000001001ff,
    0x100000000000010e00000800010000000080001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 464
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW464C (i : Fin 16) : ℕ :=
  (#[0x40000000000210e00000000002000000001001ff,
          0x40000000000210e00000000002000000080001ff,
          0x40000000000210e00000000002000000200001ff,
          0x40000000000210e00000000002000008000001ff,
          0x40000000000210e00000000002000800000001ff,
          0x40000000000210e00000000002001000000001ff,
          0x40000000000210e00000000002008000000001ff,
          0x40000000000210e00000000002100000000001ff,
          0x40000000000210e00000000002800000000001ff,
          0x40000000000210e00000000402000000000001ff,
          0x40000000000210e00000000802000000000001ff,
          0x40000000000210e00000001002000000000001ff,
          0x100000000000010e00000800010000000000003ff,
          0x100000000000010e00000800010000000000009ff,
          0x100000000000010e00000800010000000001001ff,
          0x100000000000010e00000800010000000080001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 464
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW464Code (i : Fin 16) : ℕ :=
  (#[840, 1344, 1488, 1920, 2496, 2568, 2784, 3144, 3360, 3513, 3514, 3515, 51, 195, 843,
          1347] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW464L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW464Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW464R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW464Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW464Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW464.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW464Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW464.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW464
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW464C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW464L
    candidate27Grouped2130Genus1ColumnBasis2MergedW464R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 480
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW480 : List ℕ :=
  [0x100000000000010e00000800010000000200001ff,
    0x100000000000010e00000800010000008000001ff,
    0x100000000000010e00000800010000800000001ff,
    0x100000000000010e00000800010001000000001ff,
    0x100000000000010e00000800010008000000001ff,
    0x100000000000010e00000800010100000000001ff,
    0x100000000000010e00000800010800000000001ff,
    0x100000000000010e00000800410000000000001ff,
    0x100000000000010e00000800810000000000001ff,
    0x100000000000010e00000801010000000000001ff,
    0x400000000000810e00000000000000001000003ff,
    0x400000000000810e00000000000000001000009ff,
    0x400000000000810e00000000000000001001001ff,
    0x400000000000810e00000000000000001080001ff,
    0x400000000000810e00000000000000001200001ff,
    0x400000000000810e00000000000000009000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 480
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW480C (i : Fin 16) : ℕ :=
  (#[0x100000000000010e00000800010000000200001ff,
          0x100000000000010e00000800010000008000001ff,
          0x100000000000010e00000800010000800000001ff,
          0x100000000000010e00000800010001000000001ff,
          0x100000000000010e00000800010008000000001ff,
          0x100000000000010e00000800010100000000001ff,
          0x100000000000010e00000800010800000000001ff,
          0x100000000000010e00000800410000000000001ff,
          0x100000000000010e00000800810000000000001ff,
          0x100000000000010e00000801010000000000001ff,
          0x400000000000810e00000000000000001000003ff,
          0x400000000000810e00000000000000001000009ff,
          0x400000000000810e00000000000000001001001ff,
          0x400000000000810e00000000000000001080001ff,
          0x400000000000810e00000000000000001200001ff,
          0x400000000000810e00000000000000009000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 480
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW480Code (i : Fin 16) : ℕ :=
  (#[1491, 1923, 2499, 2571, 2787, 3147, 3363, 3729, 3730, 3731, 23, 167, 815, 1319, 1463,
          1682] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW480L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW480Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW480R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW480Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW480Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW480.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW480Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW480.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW480
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW480C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW480L
    candidate27Grouped2130Genus1ColumnBasis2MergedW480R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 496
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW496 : List ℕ :=
  [0x400000000000810e00000000000000801000001ff,
    0x400000000000810e00000000000001001000001ff,
    0x400000000000810e00000000000008001000001ff,
    0x400000000000810e00000000000100001000001ff,
    0x400000000000810e00000000000800001000001ff,
    0x400000000000810e00000000400000001000001ff,
    0x400000000000810e00000000800000001000001ff,
    0x400000000000810e00000001000000001000001ff,
    0x800040000000010e00000000000000080000003ff,
    0x800040000000010e00000000000000080000009ff,
    0x800040000000010e00000000000000080001001ff,
    0x800040000000010e00000000000000080080001ff,
    0x800040000000010e00000000000000080200001ff,
    0x800040000000010e00000000000000088000001ff,
    0x800040000000010e00000000000000880000001ff,
    0x800040000000010e00000000000001080000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 496
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW496C (i : Fin 16) : ℕ :=
  (#[0x400000000000810e00000000000000801000001ff,
          0x400000000000810e00000000000001001000001ff,
          0x400000000000810e00000000000008001000001ff,
          0x400000000000810e00000000000100001000001ff,
          0x400000000000810e00000000000800001000001ff,
          0x400000000000810e00000000400000001000001ff,
          0x400000000000810e00000000800000001000001ff,
          0x400000000000810e00000001000000001000001ff,
          0x800040000000010e00000000000000080000003ff,
          0x800040000000010e00000000000000080000009ff,
          0x800040000000010e00000000000000080001001ff,
          0x800040000000010e00000000000000080080001ff,
          0x800040000000010e00000000000000080200001ff,
          0x800040000000010e00000000000000088000001ff,
          0x800040000000010e00000000000000880000001ff,
          0x800040000000010e00000000000001080000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 496
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW496Code (i : Fin 16) : ℕ :=
  (#[1690, 1691, 1694, 1699, 1702, 1713, 1714, 1715, 30, 174, 822, 1326, 1470, 1902, 2194,
          2195] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW496L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW496Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW496R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW496Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW496Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW496.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW496Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW496.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW496
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW496C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW496L
    candidate27Grouped2130Genus1ColumnBasis2MergedW496R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 512
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW512 : List ℕ :=
  [0x800040000000010e00000000000008080000001ff,
    0x800040000000010e00000000000100080000001ff,
    0x800040000000010e00000000000800080000001ff,
    0x800040000000010e00000000400000080000001ff,
    0x800040000000010e00000000800000080000001ff,
    0x800040000000010e00000001000000080000001ff,
    0x1000004000000010e00000000000000000000013ff,
    0x1000004000000010e00000000000000000000019ff,
    0x1000004000000010e00000000000000000001011ff,
    0x1000004000000010e00000000000000000080011ff,
    0x1000004000000010e00000000000000000200011ff,
    0x1000004000000010e00000000000000008000011ff,
    0x1000004000000010e00000000000000800000011ff,
    0x1000004000000010e00000000000001000000011ff,
    0x1000004000000010e00000000000008000000011ff,
    0x1000004000000010e00000000000100000000011ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 512
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW512C (i : Fin 16) : ℕ :=
  (#[0x800040000000010e00000000000008080000001ff,
          0x800040000000010e00000000000100080000001ff,
          0x800040000000010e00000000000800080000001ff,
          0x800040000000010e00000000400000080000001ff,
          0x800040000000010e00000000800000080000001ff,
          0x800040000000010e00000001000000080000001ff,
          0x1000004000000010e00000000000000000000013ff,
          0x1000004000000010e00000000000000000000019ff,
          0x1000004000000010e00000000000000000001011ff,
          0x1000004000000010e00000000000000000080011ff,
          0x1000004000000010e00000000000000000200011ff,
          0x1000004000000010e00000000000000008000011ff,
          0x1000004000000010e00000000000000800000011ff,
          0x1000004000000010e00000000000001000000011ff,
          0x1000004000000010e00000000000008000000011ff,
          0x1000004000000010e00000000000100000000011ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 512
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW512Code (i : Fin 16) : ℕ :=
  (#[2198, 2203, 2206, 2217, 2218, 2219, 3, 147, 227, 234, 236, 242, 250, 251, 254, 259] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW512L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW512Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW512R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW512Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW512Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW512.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW512Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW512.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW512
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW512C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW512L
    candidate27Grouped2130Genus1ColumnBasis2MergedW512R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 528
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW528 : List ℕ :=
  [0x1000004000000010e00000000000800000000011ff,
    0x1000004000000010e00000000400000000000011ff,
    0x1000004000000010e00000000800000000000011ff,
    0x1000004000000010e00000001000000000000011ff,
    0x2080000000000010e00000000000002000000003ff,
    0x2080000000000010e00000000000002000000009ff,
    0x2080000000000010e00000000000002000001001ff,
    0x2080000000000010e00000000000002000080001ff,
    0x2080000000000010e00000000000002000200001ff,
    0x2080000000000010e00000000000002008000001ff,
    0x2080000000000010e00000000000002800000001ff,
    0x2080000000000010e00000000000003000000001ff,
    0x2080000000000010e0000000000000a000000001ff,
    0x2080000000000010e00000000000102000000001ff,
    0x2080000000000010e00000000000802000000001ff,
    0x2080000000000010e00000000400002000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 528
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW528C (i : Fin 16) : ℕ :=
  (#[0x1000004000000010e00000000000800000000011ff,
          0x1000004000000010e00000000400000000000011ff,
          0x1000004000000010e00000000800000000000011ff,
          0x1000004000000010e00000001000000000000011ff,
          0x2080000000000010e00000000000002000000003ff,
          0x2080000000000010e00000000000002000000009ff,
          0x2080000000000010e00000000000002000001001ff,
          0x2080000000000010e00000000000002000080001ff,
          0x2080000000000010e00000000000002000200001ff,
          0x2080000000000010e00000000000002008000001ff,
          0x2080000000000010e00000000000002800000001ff,
          0x2080000000000010e00000000000003000000001ff,
          0x2080000000000010e0000000000000a000000001ff,
          0x2080000000000010e00000000000102000000001ff,
          0x2080000000000010e00000000000802000000001ff,
          0x2080000000000010e00000000400002000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 528
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW528Code (i : Fin 16) : ℕ :=
  (#[262, 273, 274, 275, 36, 180, 828, 1332, 1476, 1908, 2484, 2556, 2630, 2635, 2638,
          2649] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW528L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW528Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW528R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW528Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW528Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW528.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW528Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW528.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW528
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW528C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW528L
    candidate27Grouped2130Genus1ColumnBasis2MergedW528R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 544
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW544 : List ℕ :=
  [0x2080000000000010e00000000800002000000001ff,
    0x2080000000000010e00000001000002000000001ff,
    0x4000020000000010e00000000000080000000003ff,
    0x4000020000000010e00000000000080000000009ff,
    0x4000020000000010e00000000000080000001001ff,
    0x4000020000000010e00000000000080000080001ff,
    0x4000020000000010e00000000000080000200001ff,
    0x4000020000000010e00000000000080008000001ff,
    0x4000020000000010e00000000000080800000001ff,
    0x4000020000000010e00000000000081000000001ff,
    0x4000020000000010e00000000000088000000001ff,
    0x4000020000000010e00000000000180000000001ff,
    0x4000020000000010e00000000000880000000001ff,
    0x4000020000000010e00000000400080000000001ff,
    0x4000020000000010e00000000800080000000001ff,
    0x4000020000000010e00000001000080000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 544
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW544C (i : Fin 16) : ℕ :=
  (#[0x2080000000000010e00000000800002000000001ff,
          0x2080000000000010e00000001000002000000001ff,
          0x4000020000000010e00000000000080000000003ff,
          0x4000020000000010e00000000000080000000009ff,
          0x4000020000000010e00000000000080000001001ff,
          0x4000020000000010e00000000000080000080001ff,
          0x4000020000000010e00000000000080000200001ff,
          0x4000020000000010e00000000000080008000001ff,
          0x4000020000000010e00000000000080800000001ff,
          0x4000020000000010e00000000000081000000001ff,
          0x4000020000000010e00000000000088000000001ff,
          0x4000020000000010e00000000000180000000001ff,
          0x4000020000000010e00000000000880000000001ff,
          0x4000020000000010e00000000400080000000001ff,
          0x4000020000000010e00000000800080000000001ff,
          0x4000020000000010e00000001000080000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 544
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW544Code (i : Fin 16) : ℕ :=
  (#[2650, 2651, 42, 186, 834, 1338, 1482, 1914, 2490, 2562, 2778, 3067, 3070, 3081, 3082,
          3083] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW544L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW544Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW544R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW544Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW544Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW544.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW544Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW544.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW544
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW544C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW544L
    candidate27Grouped2130Genus1ColumnBasis2MergedW544R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 560
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW560 : List ℕ :=
  [0x8000000000000050e00000000008000000000003ff,
    0x8000000000000050e00000000008000000000009ff,
    0x8000000000000050e00000000008000000001001ff,
    0x8000000000000050e00000000008000000080001ff,
    0x8000000000000050e00000000008000000200001ff,
    0x8000000000000050e00000000008000008000001ff,
    0x8000000000000050e00000000008000800000001ff,
    0x8000000000000050e00000000008001000000001ff,
    0x8000000000000050e00000000008008000000001ff,
    0x8000000000000050e00000000008100000000001ff,
    0x8000000000000050e00000000008800000000001ff,
    0x8000000000000050e00000000408000000000001ff,
    0x8000000000000050e00000000808000000000001ff,
    0x8000000000000050e00000001008000000000001ff,
    0x10000000000000010e01000000000000000000023ff,
    0x10000000000000010e01000000000000000000029ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 560
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW560C (i : Fin 16) : ℕ :=
  (#[0x8000000000000050e00000000008000000000003ff,
          0x8000000000000050e00000000008000000000009ff,
          0x8000000000000050e00000000008000000001001ff,
          0x8000000000000050e00000000008000000080001ff,
          0x8000000000000050e00000000008000000200001ff,
          0x8000000000000050e00000000008000008000001ff,
          0x8000000000000050e00000000008000800000001ff,
          0x8000000000000050e00000000008001000000001ff,
          0x8000000000000050e00000000008008000000001ff,
          0x8000000000000050e00000000008100000000001ff,
          0x8000000000000050e00000000008800000000001ff,
          0x8000000000000050e00000000408000000000001ff,
          0x8000000000000050e00000000808000000000001ff,
          0x8000000000000050e00000001008000000000001ff,
          0x10000000000000010e01000000000000000000023ff,
          0x10000000000000010e01000000000000000000029ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 560
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW560Code (i : Fin 16) : ℕ :=
  (#[50, 194, 842, 1346, 1490, 1922, 2498, 2570, 2786, 3146, 3362, 3657, 3658, 3659, 4,
          148] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW560L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW560Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW560R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW560Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW560Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW560.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW560Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW560.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW560
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW560C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW560L
    candidate27Grouped2130Genus1ColumnBasis2MergedW560R (by decide +kernel)

end Freely290
