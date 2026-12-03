/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2

/-! # Candidate 27 grouped 2130 genus 1 column basis 2 merged windows 1344

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1344
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1344 : List ℕ :=
  [0x8000000010010e88001000200000000000001ff, 0x8000000100010e88001000000000000000081ff,
    0x8000000400010e88001000000000040000001ff, 0x8000002000010e88001000000000020000001ff,
    0x8000008000010e88001000000000000040001ff, 0x8000040000010e88001000000000000100001ff,
    0x8000100000010e88001000000000200000001ff, 0x8000200000010e88001000004000000000001ff,
    0x8000400000010e88001000020000000000001ff, 0x8000800000010e88001000000020000000001ff,
    0x8002000000010e88001000000000100000001ff, 0x12010000000090e00000000000400000020001ff,
    0x12100000000110e00000000000000000028001ff,
    0x20210000000090e00000000000400000400001ff,
    0x20300000000110e00000000000000000408001ff,
    0x32200000000010e00000000000000000420001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1344
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1344C (i : Fin 16) : ℕ :=
  (#[0x8000000010010e88001000200000000000001ff, 0x8000000100010e88001000000000000000081ff,
          0x8000000400010e88001000000000040000001ff,
          0x8000002000010e88001000000000020000001ff,
          0x8000008000010e88001000000000000040001ff,
          0x8000040000010e88001000000000000100001ff,
          0x8000100000010e88001000000000200000001ff,
          0x8000200000010e88001000004000000000001ff,
          0x8000400000010e88001000020000000000001ff,
          0x8000800000010e88001000000020000000001ff,
          0x8002000000010e88001000000000100000001ff,
          0x12010000000090e00000000000400000020001ff,
          0x12100000000110e00000000000000000028001ff,
          0x20210000000090e00000000000400000400001ff,
          0x20300000000110e00000000000000000408001ff,
          0x32200000000010e00000000000000000420001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1344
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1344Code (i : Fin 16) : ℕ :=
  (#[4098, 498, 2154, 2082, 1290, 1434, 2370, 3594, 3810, 2946, 2298, 1197, 1024, 1557,
          1029, 1173] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1344L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1344Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1344R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1344Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1344Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1344.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1344Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1344.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1344
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1344C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1344L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1344R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1360
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1360 : List ℕ :=
  [0x40010000000290e00000000002400000000001ff, 0x40100000000310e00000000002000000008001ff,
    0x52000000000210e00000000002000000020001ff,
    0x60200000000210e00000000002000000400001ff,
    0x100010000000090e00000800010400000000001ff,
    0x100100000000110e00000800010000000008001ff,
    0x112000000000010e00000800010000000020001ff,
    0x120200000000010e00000800010000000400001ff,
    0x140000000000210e00000800012000000000001ff,
    0x400010000000890e00000000000400001000001ff,
    0x400100000000910e00000000000000001008001ff,
    0x412000000000810e00000000000000001020001ff,
    0x420200000000810e00000000000000001400001ff,
    0x440000000000a10e00000000002000001000001ff,
    0x500000000000810e00000800010000001000001ff,
    0x800050000000090e00000000000400080000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1360
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1360C (i : Fin 16) : ℕ :=
  (#[0x40010000000290e00000000002400000000001ff,
          0x40100000000310e00000000002000000008001ff,
          0x52000000000210e00000000002000000020001ff,
          0x60200000000210e00000000002000000400001ff,
          0x100010000000090e00000800010400000000001ff,
          0x100100000000110e00000800010000000008001ff,
          0x112000000000010e00000800010000000020001ff,
          0x120200000000010e00000800010000000400001ff,
          0x140000000000210e00000800012000000000001ff,
          0x400010000000890e00000000000400001000001ff,
          0x400100000000910e00000000000000001008001ff,
          0x412000000000810e00000000000000001020001ff,
          0x420200000000810e00000000000000001400001ff,
          0x440000000000a10e00000000002000001000001ff,
          0x500000000000810e00000800010000001000001ff,
          0x800050000000090e00000000000400080000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1360
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1360Code (i : Fin 16) : ℕ :=
  (#[3288, 1056, 1200, 1560, 3291, 1059, 1203, 1563, 3507, 1701, 1031, 1175, 1535, 1704,
          1707, 2205] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1360L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1360Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1360R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1360Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1360Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1360.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1360Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1360.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1360
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1360C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1360L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1360R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1376
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1376 : List ℕ :=
  [0x800140000000110e00000000000000080008001ff,
    0x812040000000010e00000000000000080020001ff,
    0x820240000000010e00000000000000080400001ff,
    0x840040000000210e00000000002000080000001ff,
    0x900040000000010e00000800010000080000001ff,
    0xc00040000000810e00000000000000081000001ff,
    0x1000014000000090e00000000000400000000011ff,
    0x1000104000000110e00000000000000000008011ff,
    0x1012004000000010e00000000000000000020011ff,
    0x1020204000000010e00000000000000000400011ff,
    0x1040004000000210e00000000002000000000011ff,
    0x1100004000000010e00000800010000000000011ff,
    0x1400004000000810e00000000000000001000011ff,
    0x1800044000000010e00000000000000080000011ff,
    0x2080010000000090e00000000000402000000001ff,
    0x2080100000000110e00000000000002000008001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1376
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1376C (i : Fin 16) : ℕ :=
  (#[0x800140000000110e00000000000000080008001ff,
          0x812040000000010e00000000000000080020001ff,
          0x820240000000010e00000000000000080400001ff,
          0x840040000000210e00000000002000080000001ff,
          0x900040000000010e00000800010000080000001ff,
          0xc00040000000810e00000000000000081000001ff,
          0x1000014000000090e00000000000400000000011ff,
          0x1000104000000110e00000000000000000008011ff,
          0x1012004000000010e00000000000000000020011ff,
          0x1020204000000010e00000000000000000400011ff,
          0x1040004000000210e00000000002000000000011ff,
          0x1100004000000010e00000800010000000000011ff,
          0x1400004000000810e00000000000000001000011ff,
          0x1800044000000010e00000000000000080000011ff,
          0x2080010000000090e00000000000402000000001ff,
          0x2080100000000110e00000000000002000008001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1376
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1376Code (i : Fin 16) : ℕ :=
  (#[1038, 1182, 1542, 2208, 2211, 1686, 261, 230, 232, 237, 264, 267, 239, 246, 2637,
          1044] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1376L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1376Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1376R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1376Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1376Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1376.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1376Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1376.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1376
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1376C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1376L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1376R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1392
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1392 : List ℕ :=
  [0x2092000000000010e00000000000002000020001ff,
    0x20a0200000000010e00000000000002000400001ff,
    0x20c0000000000210e00000000002002000000001ff,
    0x2180000000000010e00000800010002000000001ff,
    0x2480000000000810e00000000000002001000001ff,
    0x2880040000000010e00000000000002080000001ff,
    0x3080004000000010e00000000000002000000011ff,
    0x4000030000000090e00000000000480000000001ff,
    0x4000120000000110e00000000000080000008001ff,
    0x4012020000000010e00000000000080000020001ff,
    0x4020220000000010e00000000000080000400001ff,
    0x4040020000000210e00000000002080000000001ff,
    0x4100020000000010e00000800010080000000001ff,
    0x4400020000000810e00000000000080001000001ff,
    0x4800060000000010e00000000000080080000001ff,
    0x5000024000000010e00000000000080000000011ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1392
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1392C (i : Fin 16) : ℕ :=
  (#[0x2092000000000010e00000000000002000020001ff,
          0x20a0200000000010e00000000000002000400001ff,
          0x20c0000000000210e00000000002002000000001ff,
          0x2180000000000010e00000800010002000000001ff,
          0x2480000000000810e00000000000002001000001ff,
          0x2880040000000010e00000000000002080000001ff,
          0x3080004000000010e00000000000002000000011ff,
          0x4000030000000090e00000000000480000000001ff,
          0x4000120000000110e00000000000080000008001ff,
          0x4012020000000010e00000000000080000020001ff,
          0x4020220000000010e00000000000080000400001ff,
          0x4040020000000210e00000000002080000000001ff,
          0x4100020000000010e00000800010080000000001ff,
          0x4400020000000810e00000000000080001000001ff,
          0x4800060000000010e00000000000080080000001ff,
          0x5000024000000010e00000000000080000000011ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1392
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1392Code (i : Fin 16) : ℕ :=
  (#[1188, 1548, 2640, 2643, 1692, 2196, 252, 3069, 1050, 1194, 1554, 3072, 3075, 1698,
          2202, 258] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1392L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1392Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1392R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1392Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1392Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1392.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1392Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1392.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1392
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1392C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1392L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1392R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1408
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1408 : List ℕ :=
  [0x6080020000000010e00000000000082000000001ff,
    0x80000100000000d0e00000000008400000000001ff,
    0x8000100000000150e00000000008000000008001ff,
    0x8012000000000050e00000000008000000020001ff,
    0x8020200000000050e00000000008000000400001ff,
    0x8040000000000250e0000000000a000000000001ff,
    0x8100000000000050e00000800018000000000001ff,
    0x8400000000000850e00000000008000001000001ff,
    0x8800040000000050e00000000008000080000001ff,
    0x9000004000000050e00000000008000000000011ff,
    0xa080000000000050e00000000008002000000001ff,
    0xc000020000000050e00000000008080000000001ff,
    0x10000010000000090e01000000000400000000021ff,
    0x10000100000000110e01000000000000000008021ff,
    0x10012000000000010e01000000000000000020021ff,
    0x10020200000000010e01000000000000000400021ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1408
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1408C (i : Fin 16) : ℕ :=
  (#[0x6080020000000010e00000000000082000000001ff,
          0x80000100000000d0e00000000008400000000001ff,
          0x8000100000000150e00000000008000000008001ff,
          0x8012000000000050e00000000008000000020001ff,
          0x8020200000000050e00000000008000000400001ff,
          0x8040000000000250e0000000000a000000000001ff,
          0x8100000000000050e00000800018000000000001ff,
          0x8400000000000850e00000000008000001000001ff,
          0x8800040000000050e00000000008000080000001ff,
          0x9000004000000050e00000000008000000000011ff,
          0xa080000000000050e00000000008002000000001ff,
          0xc000020000000050e00000000008080000000001ff,
          0x10000010000000090e01000000000400000000021ff,
          0x10000100000000110e01000000000000000008021ff,
          0x10012000000000010e01000000000000000020021ff,
          0x10020200000000010e01000000000000000400021ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1408
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1408Code (i : Fin 16) : ℕ :=
  (#[2634, 3290, 1058, 1202, 1562, 3506, 3651, 1706, 2210, 266, 2642, 3074, 333, 302, 304,
          309] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1408L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1408Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1408R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1408Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1408Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1408.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1408Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1408.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1408
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1408C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1408L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1408R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1424
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1424 : List ℕ :=
  [0x10040000000000210e01000000002000000000021ff,
    0x10100000000000010e01000800010000000000021ff,
    0x10400000000000810e01000000000000001000021ff,
    0x10800040000000010e01000000000000080000021ff,
    0x11000004000000010e01000000000000000000031ff,
    0x12080000000000010e01000000000002000000021ff,
    0x14000020000000010e01000000000080000000021ff,
    0x18000000000000050e01000000008000000000021ff,
    0x80000410000000090e00000000000600000000001ff,
    0x80000500000000110e00000000000200000008001ff,
    0x80012400000000010e00000000000200000020001ff,
    0x80020600000000010e00000000000200000400001ff,
    0x80040400000000210e00000000002200000000001ff,
    0x80100400000000010e00000800010200000000001ff,
    0x80400400000000810e00000000000200001000001ff,
    0x80800440000000010e00000000000200080000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1424
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1424C (i : Fin 16) : ℕ :=
  (#[0x10040000000000210e01000000002000000000021ff,
          0x10100000000000010e01000800010000000000021ff,
          0x10400000000000810e01000000000000001000021ff,
          0x10800040000000010e01000000000000080000021ff,
          0x11000004000000010e01000000000000000000031ff,
          0x12080000000000010e01000000000002000000021ff,
          0x14000020000000010e01000000000080000000021ff,
          0x18000000000000050e01000000008000000000021ff,
          0x80000410000000090e00000000000600000000001ff,
          0x80000500000000110e00000000000200000008001ff,
          0x80012400000000010e00000000000200000020001ff,
          0x80020600000000010e00000000000200000400001ff,
          0x80040400000000210e00000000002200000000001ff,
          0x80100400000000010e00000800010200000000001ff,
          0x80400400000000810e00000000000200001000001ff,
          0x80800440000000010e00000000000200080000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1424
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1424Code (i : Fin 16) : ℕ :=
  (#[336, 339, 311, 318, 220, 324, 330, 338, 3213, 1052, 1196, 1556, 3216, 3219, 1700,
          2204] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1424L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1424Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1424R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1424Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1424Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1424.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1424Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1424.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1424
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1424C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1424L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1424R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1440
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1440 : List ℕ :=
  [0x81000404000000010e00000000000200000000011ff,
    0x82080400000000010e00000000000202000000001ff,
    0x84000420000000010e00000000000280000000001ff,
    0x88000400000000050e00000000008200000000001ff,
    0x90000400000000010e01000000000200000000021ff,
    0x100000000000001011e00002002000000400000001ff,
    0x100000000000002011e00002002000000000800001ff,
    0x100000000000004011e00002002000004000000001ff,
    0x100000000000008011e00002002000000000000401ff,
    0x100000000000010011e00002002200000000000001ff,
    0x100000000000100011e00002002000000000000081ff,
    0x100000000000400011e00002002000000040000001ff,
    0x100000000002000011e00002002000000020000001ff,
    0x100000000008000011e00002002000000000040001ff,
    0x100000000040000011e00002002000000000100001ff,
    0x100000000100000011e00002002000000200000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1440
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1440C (i : Fin 16) : ℕ :=
  (#[0x81000404000000010e00000000000200000000011ff,
          0x82080400000000010e00000000000202000000001ff,
          0x84000420000000010e00000000000280000000001ff,
          0x88000400000000050e00000000008200000000001ff,
          0x90000400000000010e01000000000200000000021ff,
          0x100000000000001011e00002002000000400000001ff,
          0x100000000000002011e00002002000000000800001ff,
          0x100000000000004011e00002002000004000000001ff,
          0x100000000000008011e00002002000000000000401ff,
          0x100000000000010011e00002002200000000000001ff,
          0x100000000000100011e00002002000000000000081ff,
          0x100000000000400011e00002002000000040000001ff,
          0x100000000002000011e00002002000000020000001ff,
          0x100000000008000011e00002002000000000040001ff,
          0x100000000040000011e00002002000000000100001ff,
          0x100000000100000011e00002002000000200000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1440
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1440Code (i : Fin 16) : ℕ :=
  (#[260, 2636, 3068, 3218, 332, 2436, 1644, 2724, 708, 4092, 492, 2148, 2076, 1284, 1428,
          2364] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1440L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1440Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1440R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1440Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1440Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1440.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1440Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1440.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1440
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1440C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1440L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1440R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1456
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1456 : List ℕ :=
  [0x100000000200000011e00002002004000000000001ff,
    0x100000000400000011e00002002020000000000001ff,
    0x100000000800000011e00002002000020000000001ff,
    0x100000002000000011e00002002000000100000001ff,
    0x2000000000080001010e00080400000000400000001ff,
    0x2000000000080002010e00080400000000000800001ff,
    0x2000000000080004010e00080400000004000000001ff,
    0x2000000000080008010e00080400000000000000401ff,
    0x2000000000080010010e00080400200000000000001ff,
    0x2000000000080100010e00080400000000000000081ff,
    0x2000000000080400010e00080400000000040000001ff,
    0x2000000000082000010e00080400000000020000001ff,
    0x2000000000088000010e00080400000000000040001ff,
    0x20000000000c0000010e00080400000000000100001ff,
    0x2000000000180000010e00080400000000200000001ff,
    0x2000000000280000010e00080400004000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1456
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1456C (i : Fin 16) : ℕ :=
  (#[0x100000000200000011e00002002004000000000001ff,
          0x100000000400000011e00002002020000000000001ff,
          0x100000000800000011e00002002000020000000001ff,
          0x100000002000000011e00002002000000100000001ff,
          0x2000000000080001010e00080400000000400000001ff,
          0x2000000000080002010e00080400000000000800001ff,
          0x2000000000080004010e00080400000004000000001ff,
          0x2000000000080008010e00080400000000000000401ff,
          0x2000000000080010010e00080400200000000000001ff,
          0x2000000000080100010e00080400000000000000081ff,
          0x2000000000080400010e00080400000000040000001ff,
          0x2000000000082000010e00080400000000020000001ff,
          0x2000000000088000010e00080400000000000040001ff,
          0x20000000000c0000010e00080400000000000100001ff,
          0x2000000000180000010e00080400000000200000001ff,
          0x2000000000280000010e00080400004000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1456
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1456Code (i : Fin 16) : ℕ :=
  (#[3588, 3804, 2940, 2292, 2441, 1649, 2729, 713, 4097, 497, 2153, 2081, 1289, 1433,
          2369, 3593] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1456L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1456Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1456R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1456Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1456Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1456.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1456Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1456.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1456
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1456C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1456L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1456R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1472
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1472 : List ℕ :=
  [0x2000000000480000010e00080400020000000000001ff,
    0x2000000000880000010e00080400000020000000001ff,
    0x2000000002080000010e00080400000000100000001ff,
    0x4000000000000201010e60000000000000400000001ff,
    0x4000000000000202010e60000000000000000800001ff,
    0x4000000000000204010e60000000000004000000001ff,
    0x4000000000000208010e60000000000000000000401ff,
    0x4000000000000210010e60000000200000000000001ff,
    0x4000000000000300010e60000000000000000000081ff,
    0x4000000000000600010e60000000000000040000001ff,
    0x4000000000002200010e60000000000000020000001ff,
    0x4000000000008200010e60000000000000000040001ff,
    0x4000000000040200010e60000000000000000100001ff,
    0x4000000000100200010e60000000000000200000001ff,
    0x4000000000200200010e60000000004000000000001ff,
    0x4000000000400200010e60000000020000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1472
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1472C (i : Fin 16) : ℕ :=
  (#[0x2000000000480000010e00080400020000000000001ff,
          0x2000000000880000010e00080400000020000000001ff,
          0x2000000002080000010e00080400000000100000001ff,
          0x4000000000000201010e60000000000000400000001ff,
          0x4000000000000202010e60000000000000000800001ff,
          0x4000000000000204010e60000000000004000000001ff,
          0x4000000000000208010e60000000000000000000401ff,
          0x4000000000000210010e60000000200000000000001ff,
          0x4000000000000300010e60000000000000000000081ff,
          0x4000000000000600010e60000000000000040000001ff,
          0x4000000000002200010e60000000000000020000001ff,
          0x4000000000008200010e60000000000000000040001ff,
          0x4000000000040200010e60000000000000000100001ff,
          0x4000000000100200010e60000000000000200000001ff,
          0x4000000000200200010e60000000004000000000001ff,
          0x4000000000400200010e60000000020000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1472
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1472Code (i : Fin 16) : ℕ :=
  (#[3809, 2945, 2297, 2447, 1655, 2735, 719, 4103, 503, 2159, 2087, 1295, 1439, 2375,
          3599, 3815] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1472L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1472Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1472R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1472Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1472Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1472.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1472Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1472.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1472
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1472C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1472L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1472R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1488
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1488 : List ℕ :=
  [0x4000000000800200010e60000000000020000000001ff,
    0x4000000002000200010e60000000000000100000001ff,
    0x8000000010000000094e00000000100400000000001ff,
    0x8000000100000000114e00000000100000000008001ff,
    0x8000012000000000014e00000000100000000020001ff,
    0x8000020200000000014e00000000100000000400001ff,
    0x8000040000000000214e00000000102000000000001ff,
    0x8000100000000000014e00000800110000000000001ff,
    0x8000400000000000814e00000000100000001000001ff,
    0x8000800040000000014e00000000100000080000001ff,
    0x8001000004000000014e00000000100000000000011ff,
    0x8002080000000000014e00000000100002000000001ff,
    0x8004000020000000014e00000000100080000000001ff,
    0x8008000000000000054e00000000108000000000001ff,
    0x8010000000000000014e01000000100000000000021ff,
    0x8080000400000000014e00000000100200000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1488
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1488C (i : Fin 16) : ℕ :=
  (#[0x4000000000800200010e60000000000020000000001ff,
          0x4000000002000200010e60000000000000100000001ff,
          0x8000000010000000094e00000000100400000000001ff,
          0x8000000100000000114e00000000100000000008001ff,
          0x8000012000000000014e00000000100000000020001ff,
          0x8000020200000000014e00000000100000000400001ff,
          0x8000040000000000214e00000000102000000000001ff,
          0x8000100000000000014e00000800110000000000001ff,
          0x8000400000000000814e00000000100000001000001ff,
          0x8000800040000000014e00000000100000080000001ff,
          0x8001000004000000014e00000000100000000000011ff,
          0x8002080000000000014e00000000100002000000001ff,
          0x8004000020000000014e00000000100080000000001ff,
          0x8008000000000000054e00000000108000000000001ff,
          0x8010000000000000014e01000000100000000000021ff,
          0x8080000400000000014e00000000100200000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1488
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1488Code (i : Fin 16) : ℕ :=
  (#[2951, 2303, 3295, 1063, 1207, 1567, 3511, 3727, 1711, 2215, 271, 2647, 3079, 3655,
          343, 3223] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1488L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1488Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1488R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1488Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1488Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1488.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1488Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1488.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1488
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1488C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1488L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1488R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1504
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1504 : List ℕ :=
  [0x10000001010000000090e00000000000400000010001ff,
    0x10000001100000000110e00000000000000000018001ff,
    0x10000013000000000010e00000000000000000030001ff,
    0x10000021200000000010e00000000000000000410001ff,
    0x10000041000000000210e00000000002000000010001ff,
    0x10000101000000000010e00000800010000000010001ff,
    0x10000401000000000810e00000000000000001010001ff,
    0x10000801040000000010e00000000000000080010001ff,
    0x10001001004000000010e00000000000000000010011ff,
    0x10002081000000000010e00000000000002000010001ff,
    0x10004001020000000010e00000000000080000010001ff,
    0x10008001000000000050e00000000008000000010001ff,
    0x10010001000000000010e01000000000000000010021ff,
    0x10080001400000000010e00000000000200000010001ff,
    0x18000001000000000014e00000000100000000010001ff,
    0x40000000010000000098e00000000000410000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1504
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1504C (i : Fin 16) : ℕ :=
  (#[0x10000001010000000090e00000000000400000010001ff,
          0x10000001100000000110e00000000000000000018001ff,
          0x10000013000000000010e00000000000000000030001ff,
          0x10000021200000000010e00000000000000000410001ff,
          0x10000041000000000210e00000000002000000010001ff,
          0x10000101000000000010e00000800010000000010001ff,
          0x10000401000000000810e00000000000000001010001ff,
          0x10000801040000000010e00000000000000080010001ff,
          0x10001001004000000010e00000000000000000010011ff,
          0x10002081000000000010e00000000000002000010001ff,
          0x10004001020000000010e00000000000080000010001ff,
          0x10008001000000000050e00000000008000000010001ff,
          0x10010001000000000010e01000000000000000010021ff,
          0x10080001400000000010e00000000000200000010001ff,
          0x18000001000000000014e00000000100000000010001ff,
          0x40000000010000000098e00000000000410000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1504
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1504Code (i : Fin 16) : ℕ :=
  (#[1125, 1023, 1096, 1101, 1128, 1131, 1103, 1110, 231, 1116, 1122, 1130, 303, 1124,
          1135, 2853] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1504L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1504Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1504R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1504Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1504Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1504.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1504Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1504.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1504
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1504C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1504L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1504R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1520
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1520 : List ℕ :=
  [0x40000000100000000118e00000000000010000008001ff,
    0x40000012000000000018e00000000000010000020001ff,
    0x40000020200000000018e00000000000010000400001ff,
    0x40000040000000000218e00000000002010000000001ff,
    0x40000100000000000018e00000800010010000000001ff,
    0x40000400000000000818e00000000000010001000001ff,
    0x40000800040000000018e00000000000010080000001ff,
    0x40001000004000000018e00000000000010000000011ff,
    0x40002080000000000018e00000000000012000000001ff,
    0x40004000020000000018e00000000000090000000001ff,
    0x40008000000000000058e00000000008010000000001ff,
    0x40010000000000000018e01000000000010000000021ff,
    0x40080000400000000018e00000000000210000000001ff,
    0x4800000000000000001ce00000000100010000000001ff,
    0x50000001000000000018e00000000000010000010001ff,
    0x80000000010004000090e00000000000400000000101ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1520
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1520C (i : Fin 16) : ℕ :=
  (#[0x40000000100000000118e00000000000010000008001ff,
          0x40000012000000000018e00000000000010000020001ff,
          0x40000020200000000018e00000000000010000400001ff,
          0x40000040000000000218e00000000002010000000001ff,
          0x40000100000000000018e00000800010010000000001ff,
          0x40000400000000000818e00000000000010001000001ff,
          0x40000800040000000018e00000000000010080000001ff,
          0x40001000004000000018e00000000000010000000011ff,
          0x40002080000000000018e00000000000012000000001ff,
          0x40004000020000000018e00000000000090000000001ff,
          0x40008000000000000058e00000000008010000000001ff,
          0x40010000000000000018e01000000000010000000021ff,
          0x40080000400000000018e00000000000210000000001ff,
          0x4800000000000000001ce00000000100010000000001ff,
          0x50000001000000000018e00000000000010000010001ff,
          0x80000000010004000090e00000000000400000000101ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1520
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1520Code (i : Fin 16) : ℕ :=
  (#[1047, 1191, 1551, 2856, 2859, 1695, 2199, 255, 2631, 2850, 2858, 327, 2852, 2863,
          1119, 549] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1520L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1520Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1520R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1520Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1520Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1520.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1520Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1520.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1520
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1520C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1520L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1520R (by decide +kernel)

end Freely290
