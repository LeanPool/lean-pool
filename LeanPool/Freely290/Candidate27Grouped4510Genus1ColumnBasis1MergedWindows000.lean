/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped4510Genus1ColumnBasis1

/-! # Candidate 27 grouped 4510 genus 1 column basis 1 merged windows 000

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 0 in
the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW0 : List ℕ :=
  [0x2003e00000000000000fc000000000000003e00000002207fff,
    0x2003e00000000000000fc000000000000005e04000000207fff,
    0x2003e00000000000000fc000000000000009e00000000607fff,
    0x2003e00000000000000fc000000000000011e00008000207fff,
    0x2003e00000000000000fc000000000000021e01000000207fff,
    0x2003e00000000000000fc000000000000041e00000400207fff,
    0x2003e00000000000000fc000000000000081e20000000207fff,
    0x2003e00000000000000fc000000000000101e00800000207fff,
    0x2003e00000000000000fc000000000000201e00002000207fff,
    0x2003e00000000000000fc000000000000401e00000001207fff,
    0x2003e00000000000000fc000000000000801e00000004207fff,
    0x2003e00000000000000fc000000010000001e00000000217fff,
    0x2003e00000000000000fc000100000000001e00020000207fff,
    0x2003e00000000000000fc000000000000007e04000002007fff,
    0x2003e00000000000000fc00000000000000be00000002407fff,
    0x2003e00000000000000fc00000000000000de04000000407fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 0 c
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW0C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000000000fc000000000000003e00000002207fff,
          0x2003e00000000000000fc000000000000005e04000000207fff,
          0x2003e00000000000000fc000000000000009e00000000607fff,
          0x2003e00000000000000fc000000000000011e00008000207fff,
          0x2003e00000000000000fc000000000000021e01000000207fff,
          0x2003e00000000000000fc000000000000041e00000400207fff,
          0x2003e00000000000000fc000000000000081e20000000207fff,
          0x2003e00000000000000fc000000000000101e00800000207fff,
          0x2003e00000000000000fc000000000000201e00002000207fff,
          0x2003e00000000000000fc000000000000401e00000001207fff,
          0x2003e00000000000000fc000000000000801e00000004207fff,
          0x2003e00000000000000fc000000010000001e00000000217fff,
          0x2003e00000000000000fc000100000000001e00020000207fff,
          0x2003e00000000000000fc000000000000007e04000002007fff,
          0x2003e00000000000000fc00000000000000be00000002407fff,
          0x2003e00000000000000fc00000000000000de04000000407fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 0
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW0Code (i : Fin 16) : ℕ :=
  (#[262, 287, 259, 276, 285, 271, 290, 284, 274, 261, 263, 48, 278, 455, 304, 329] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW0L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW0Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW0R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW0Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW0Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW0.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW0Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW0.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW0
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW0C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW0L
    candidate27Grouped4510Genus1ColumnBasis1MergedW0R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 16
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW16 : List ℕ :=
  [0x2003e00000000000000fc000000000000013e00008002007fff,
    0x2003e00000000000000fc000000000000015e04008000007fff,
    0x2003e00000000000000fc000000000000019e00008000407fff,
    0x2003e00000000000000fc000000000000023e01000002007fff,
    0x2003e00000000000000fc000000000000025e05000000007fff,
    0x2003e00000000000000fc000000000000029e01000000407fff,
    0x2003e00000000000000fc000000000000031e01008000007fff,
    0x2003e00000000000000fc000000000000043e00000402007fff,
    0x2003e00000000000000fc000000000000045e04000400007fff,
    0x2003e00000000000000fc000000000000049e00000400407fff,
    0x2003e00000000000000fc000000000000051e00008400007fff,
    0x2003e00000000000000fc000000000000061e01000400007fff,
    0x2003e00000000000000fc000000000000083e20000002007fff,
    0x2003e00000000000000fc000000000000085e24000000007fff,
    0x2003e00000000000000fc000000000000089e20000000407fff,
    0x2003e00000000000000fc000000000000091e20008000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 16 c
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW16C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000000000fc000000000000013e00008002007fff,
          0x2003e00000000000000fc000000000000015e04008000007fff,
          0x2003e00000000000000fc000000000000019e00008000407fff,
          0x2003e00000000000000fc000000000000023e01000002007fff,
          0x2003e00000000000000fc000000000000025e05000000007fff,
          0x2003e00000000000000fc000000000000029e01000000407fff,
          0x2003e00000000000000fc000000000000031e01008000007fff,
          0x2003e00000000000000fc000000000000043e00000402007fff,
          0x2003e00000000000000fc000000000000045e04000400007fff,
          0x2003e00000000000000fc000000000000049e00000400407fff,
          0x2003e00000000000000fc000000000000051e00008400007fff,
          0x2003e00000000000000fc000000000000061e01000400007fff,
          0x2003e00000000000000fc000000000000083e20000002007fff,
          0x2003e00000000000000fc000000000000085e24000000007fff,
          0x2003e00000000000000fc000000000000089e20000000407fff,
          0x2003e00000000000000fc000000000000091e20008000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 16
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW16Code (i : Fin 16) : ℕ :=
  (#[444, 1043, 318, 453, 1421, 327, 1041, 439, 833, 313, 822, 831, 458, 1508, 332,
          1046] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW16L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW16Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW16R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW16Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW16Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW16.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW16Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW16.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW16
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW16C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW16L
    candidate27Grouped4510Genus1ColumnBasis1MergedW16R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 32
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW32 : List ℕ :=
  [0x2003e00000000000000fc0000000000000a1e21000000007fff,
    0x2003e00000000000000fc0000000000000c1e20000400007fff,
    0x2003e00000000000000fc000000000000103e00800002007fff,
    0x2003e00000000000000fc000000000000105e04800000007fff,
    0x2003e00000000000000fc000000000000109e00800000407fff,
    0x2003e00000000000000fc000000000000111e00808000007fff,
    0x2003e00000000000000fc000000000000121e01800000007fff,
    0x2003e00000000000000fc000000000000141e00800400007fff,
    0x2003e00000000000000fc000000000000181e20800000007fff,
    0x2003e00000000000000fc000000000000203e00002002007fff,
    0x2003e00000000000000fc000000000000205e04002000007fff,
    0x2003e00000000000000fc000000000000209e00002000407fff,
    0x2003e00000000000000fc000000000000211e0000a000007fff,
    0x2003e00000000000000fc000000000000221e01002000007fff,
    0x2003e00000000000000fc000000000000241e00002400007fff,
    0x2003e00000000000000fc000000000000281e20002000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 32 c
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW32C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000000000fc0000000000000a1e21000000007fff,
          0x2003e00000000000000fc0000000000000c1e20000400007fff,
          0x2003e00000000000000fc000000000000103e00800002007fff,
          0x2003e00000000000000fc000000000000105e04800000007fff,
          0x2003e00000000000000fc000000000000109e00800000407fff,
          0x2003e00000000000000fc000000000000111e00808000007fff,
          0x2003e00000000000000fc000000000000121e01800000007fff,
          0x2003e00000000000000fc000000000000141e00800400007fff,
          0x2003e00000000000000fc000000000000181e20800000007fff,
          0x2003e00000000000000fc000000000000203e00002002007fff,
          0x2003e00000000000000fc000000000000205e04002000007fff,
          0x2003e00000000000000fc000000000000209e00002000407fff,
          0x2003e00000000000000fc000000000000211e0000a000007fff,
          0x2003e00000000000000fc000000000000221e01002000007fff,
          0x2003e00000000000000fc000000000000241e00002400007fff,
          0x2003e00000000000000fc000000000000281e20002000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 32
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW32Code (i : Fin 16) : ℕ :=
  (#[1424, 836, 452, 1379, 326, 1040, 1377, 830, 1382, 442, 959, 316, 948, 957, 820,
          962] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW32L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW32Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW32R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW32Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW32Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW32.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW32Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW32.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW32
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW32C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW32L
    candidate27Grouped4510Genus1ColumnBasis1MergedW32R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 48
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW48 : List ℕ :=
  [0x2003e00000000000000fc000000000000301e00802000007fff,
    0x2003e00000000000000fc000000000000403e00000003007fff,
    0x2003e00000000000000fc000000000000405e04000001007fff,
    0x2003e00000000000000fc000000000000409e00000001407fff,
    0x2003e00000000000000fc000000000000411e00008001007fff,
    0x2003e00000000000000fc000000000000421e01000001007fff,
    0x2003e00000000000000fc000000000000441e00000401007fff,
    0x2003e00000000000000fc000000000000481e20000001007fff,
    0x2003e00000000000000fc000000000000501e00800001007fff,
    0x2003e00000000000000fc000000000000601e00002001007fff,
    0x2003e00000000000000fc000000000000803e00000006007fff,
    0x2003e00000000000000fc000000000000805e04000004007fff,
    0x2003e00000000000000fc000000000000809e00000004407fff,
    0x2003e00000000000000fc000000000000811e00008004007fff,
    0x2003e00000000000000fc000000000000821e01000004007fff,
    0x2003e00000000000000fc000000000000841e00000404007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 48 c
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW48C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000000000fc000000000000301e00802000007fff,
          0x2003e00000000000000fc000000000000403e00000003007fff,
          0x2003e00000000000000fc000000000000405e04000001007fff,
          0x2003e00000000000000fc000000000000409e00000001407fff,
          0x2003e00000000000000fc000000000000411e00008001007fff,
          0x2003e00000000000000fc000000000000421e01000001007fff,
          0x2003e00000000000000fc000000000000441e00000401007fff,
          0x2003e00000000000000fc000000000000481e20000001007fff,
          0x2003e00000000000000fc000000000000501e00800001007fff,
          0x2003e00000000000000fc000000000000601e00002001007fff,
          0x2003e00000000000000fc000000000000803e00000006007fff,
          0x2003e00000000000000fc000000000000805e04000004007fff,
          0x2003e00000000000000fc000000000000809e00000004407fff,
          0x2003e00000000000000fc000000000000811e00008004007fff,
          0x2003e00000000000000fc000000000000821e01000004007fff,
          0x2003e00000000000000fc000000000000841e00000404007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 48
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW48Code (i : Fin 16) : ℕ :=
  (#[956, 388, 413, 303, 402, 411, 397, 416, 410, 400, 431, 497, 305, 486, 495, 481] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW48L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW48Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW48R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW48Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW48Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW48.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW48Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW48.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW48
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW48C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW48L
    candidate27Grouped4510Genus1ColumnBasis1MergedW48R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 64
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW64 : List ℕ :=
  [0x2003e00000000000000fc000000000000881e20000004007fff,
    0x2003e00000000000000fc000000000000901e00800004007fff,
    0x2003e00000000000000fc000000000000a01e00002004007fff,
    0x2003e00000000000000fc000000000000c01e00000005007fff,
    0x2003e00000000000000fc000000010000003e00000002017fff,
    0x2003e00000000000000fc000000010000005e04000000017fff,
    0x2003e00000000000000fc000000010000009e00000000417fff,
    0x2003e00000000000000fc000000010000011e00008000017fff,
    0x2003e00000000000000fc000000010000021e01000000017fff,
    0x2003e00000000000000fc000000010000041e00000400017fff,
    0x2003e00000000000000fc000000010000081e20000000017fff,
    0x2003e00000000000000fc000000010000101e00800000017fff,
    0x2003e00000000000000fc000000010000201e00002000017fff,
    0x2003e00000000000000fc000000010000401e00000001017fff,
    0x2003e00000000000000fc000000010000801e00000004017fff,
    0x2003e00000000000000fc000100000000003e00020002007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 64 c
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW64C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000000000fc000000000000881e20000004007fff,
          0x2003e00000000000000fc000000000000901e00800004007fff,
          0x2003e00000000000000fc000000000000a01e00002004007fff,
          0x2003e00000000000000fc000000000000c01e00000005007fff,
          0x2003e00000000000000fc000000010000003e00000002017fff,
          0x2003e00000000000000fc000000010000005e04000000017fff,
          0x2003e00000000000000fc000000010000009e00000000417fff,
          0x2003e00000000000000fc000000010000011e00008000017fff,
          0x2003e00000000000000fc000000010000021e01000000017fff,
          0x2003e00000000000000fc000000010000041e00000400017fff,
          0x2003e00000000000000fc000000010000081e20000000017fff,
          0x2003e00000000000000fc000000010000101e00800000017fff,
          0x2003e00000000000000fc000000010000201e00002000017fff,
          0x2003e00000000000000fc000000010000401e00000001017fff,
          0x2003e00000000000000fc000000010000801e00000004017fff,
          0x2003e00000000000000fc000100000000003e00020002007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 64
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW64Code (i : Fin 16) : ℕ :=
  (#[500, 494, 484, 389, 52, 77, 49, 66, 75, 61, 80, 74, 64, 51, 53, 446] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW64L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW64Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW64R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW64Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW64Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW64.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW64Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW64.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW64
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW64C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW64L
    candidate27Grouped4510Genus1ColumnBasis1MergedW64R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 80
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW80 : List ℕ :=
  [0x2003e00000000000000fc000100000000005e04020000007fff,
    0x2003e00000000000000fc000100000000009e00020000407fff,
    0x2003e00000000000000fc000100000000011e00028000007fff,
    0x2003e00000000000000fc000100000000021e01020000007fff,
    0x2003e00000000000000fc000100000000041e00020400007fff,
    0x2003e00000000000000fc000100000000081e20020000007fff,
    0x2003e00000000000000fc000100000000101e00820000007fff,
    0x2003e00000000000000fc000100000000201e00022000007fff,
    0x2003e00000000000000fc000100000000401e00020001007fff,
    0x2003e00000000000000fc000100000000801e00020004007fff,
    0x2003e00000000000000fc000100010000001e00020000017fff,
    0x2003e00000000000001fc000000000010001e00000800207fff,
    0x2003e00000000000002fc001000000000001e00000000227fff,
    0x2003e00000000080000fc000080000000001e00001000207fff,
    0x2003e00000001000000fc020000000000001e00080000207fff,
    0x2003e00000000000001fc000000000010003e00000802007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 80 c
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW80C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000000000fc000100000000005e04020000007fff,
          0x2003e00000000000000fc000100000000009e00020000407fff,
          0x2003e00000000000000fc000100000000011e00028000007fff,
          0x2003e00000000000000fc000100000000021e01020000007fff,
          0x2003e00000000000000fc000100000000041e00020400007fff,
          0x2003e00000000000000fc000100000000081e20020000007fff,
          0x2003e00000000000000fc000100000000101e00820000007fff,
          0x2003e00000000000000fc000100000000201e00022000007fff,
          0x2003e00000000000000fc000100000000401e00020001007fff,
          0x2003e00000000000000fc000100000000801e00020004007fff,
          0x2003e00000000000000fc000100010000001e00020000017fff,
          0x2003e00000000000001fc000000000010001e00000800207fff,
          0x2003e00000000000002fc001000000000001e00000000227fff,
          0x2003e00000000080000fc000080000000001e00001000207fff,
          0x2003e00000001000000fc020000000000001e00080000207fff,
          0x2003e00000000000001fc000000000010003e00000802007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 80
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW80Code (i : Fin 16) : ℕ :=
  (#[1127, 320, 1034, 1125, 824, 1130, 1124, 950, 404, 488, 68, 272, 90, 273, 280, 440] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW80L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW80Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW80R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW80Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW80Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW80.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW80Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW80.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW80
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW80C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW80L
    candidate27Grouped4510Genus1ColumnBasis1MergedW80R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 96
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW96 : List ℕ :=
  [0x2003e00000000000001fc000000000010005e04000800007fff,
    0x2003e00000000000001fc000000000010009e00000800407fff,
    0x2003e00000000000001fc000000000010011e00008800007fff,
    0x2003e00000000000001fc000000000010021e01000800007fff,
    0x2003e00000000000001fc000000000010041e00000c00007fff,
    0x2003e00000000000001fc000000000010081e20000800007fff,
    0x2003e00000000000001fc000000000010101e00800800007fff,
    0x2003e00000000000001fc000000000010201e00002800007fff,
    0x2003e00000000000001fc000000000010401e00000801007fff,
    0x2003e00000000000001fc000000000010801e00000804007fff,
    0x2003e00000000000001fc000000010010001e00000800017fff,
    0x2003e00000000000001fc000100000010001e00020800007fff,
    0x2003e00000000000002fc001000000000003e00000002027fff,
    0x2003e00000000000002fc001000000000005e04000000027fff,
    0x2003e00000000000002fc001000000000009e00000000427fff,
    0x2003e00000000000002fc001000000000011e00008000027fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 96 c
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW96C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000000001fc000000000010005e04000800007fff,
          0x2003e00000000000001fc000000000010009e00000800407fff,
          0x2003e00000000000001fc000000000010011e00008800007fff,
          0x2003e00000000000001fc000000000010021e01000800007fff,
          0x2003e00000000000001fc000000000010041e00000c00007fff,
          0x2003e00000000000001fc000000000010081e20000800007fff,
          0x2003e00000000000001fc000000000010101e00800800007fff,
          0x2003e00000000000001fc000000000010201e00002800007fff,
          0x2003e00000000000001fc000000000010401e00000801007fff,
          0x2003e00000000000001fc000000000010801e00000804007fff,
          0x2003e00000000000001fc000000010010001e00000800017fff,
          0x2003e00000000000001fc000100000010001e00020800007fff,
          0x2003e00000000000002fc001000000000003e00000002027fff,
          0x2003e00000000000002fc001000000000005e04000000027fff,
          0x2003e00000000000002fc001000000000009e00000000427fff,
          0x2003e00000000000002fc001000000000011e00008000027fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 96
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW96Code (i : Fin 16) : ℕ :=
  (#[875, 314, 864, 873, 818, 878, 872, 862, 398, 482, 62, 866, 94, 119, 91, 108] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW96L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW96Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW96R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW96Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW96Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW96.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW96Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW96.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW96
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW96C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW96L
    candidate27Grouped4510Genus1ColumnBasis1MergedW96R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 112
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW112 : List ℕ :=
  [0x2003e00000000000002fc001000000000021e01000000027fff,
    0x2003e00000000000002fc001000000000041e00000400027fff,
    0x2003e00000000000002fc001000000000081e20000000027fff,
    0x2003e00000000000002fc001000000000101e00800000027fff,
    0x2003e00000000000002fc001000000000201e00002000027fff,
    0x2003e00000000000002fc001000000000401e00000001027fff,
    0x2003e00000000000002fc001000000000801e00000004027fff,
    0x2003e00000000000002fc001000010000001e00000000037fff,
    0x2003e00000000000002fc001100000000001e00020000027fff,
    0x2003e00000000080000fc000080000000003e00001002007fff,
    0x2003e00000000080000fc000080000000005e04001000007fff,
    0x2003e00000000080000fc000080000000009e00001000407fff,
    0x2003e00000000080000fc000080000000011e00009000007fff,
    0x2003e00000000080000fc000080000000021e01001000007fff,
    0x2003e00000000080000fc000080000000041e00001400007fff,
    0x2003e00000000080000fc000080000000081e20001000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 112
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW112C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000000002fc001000000000021e01000000027fff,
          0x2003e00000000000002fc001000000000041e00000400027fff,
          0x2003e00000000000002fc001000000000081e20000000027fff,
          0x2003e00000000000002fc001000000000101e00800000027fff,
          0x2003e00000000000002fc001000000000201e00002000027fff,
          0x2003e00000000000002fc001000000000401e00000001027fff,
          0x2003e00000000000002fc001000000000801e00000004027fff,
          0x2003e00000000000002fc001000010000001e00000000037fff,
          0x2003e00000000000002fc001100000000001e00020000027fff,
          0x2003e00000000080000fc000080000000003e00001002007fff,
          0x2003e00000000080000fc000080000000005e04001000007fff,
          0x2003e00000000080000fc000080000000009e00001000407fff,
          0x2003e00000000080000fc000080000000011e00009000007fff,
          0x2003e00000000080000fc000080000000021e01001000007fff,
          0x2003e00000000080000fc000080000000041e00001400007fff,
          0x2003e00000000080000fc000080000000081e20001000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 112
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW112Code (i : Fin 16) : ℕ :=
  (#[117, 103, 122, 116, 106, 93, 95, 44, 110, 441, 917, 315, 906, 915, 819, 920] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW112L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW112Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW112R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW112Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW112Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW112.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW112Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW112.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW112
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW112C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW112L
    candidate27Grouped4510Genus1ColumnBasis1MergedW112R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 128
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW128 : List ℕ :=
  [0x2003e00000000080000fc000080000000101e00801000007fff,
    0x2003e00000000080000fc000080000000201e00003000007fff,
    0x2003e00000000080000fc000080000000401e00001001007fff,
    0x2003e00000000080000fc000080000000801e00001004007fff,
    0x2003e00000000080000fc000080010000001e00001000017fff,
    0x2003e00000000080000fc000180000000001e00021000007fff,
    0x2003e00000001000000fc020000000000003e00080002007fff,
    0x2003e00000001000000fc020000000000005e04080000007fff,
    0x2003e00000001000000fc020000000000009e00080000407fff,
    0x2003e00000001000000fc020000000000011e00088000007fff,
    0x2003e00000001000000fc020000000000021e01080000007fff,
    0x2003e00000001000000fc020000000000041e00080400007fff,
    0x2003e00000001000000fc020000000000081e20080000007fff,
    0x2003e00000001000000fc020000000000101e00880000007fff,
    0x2003e00000001000000fc020000000000201e00082000007fff,
    0x2003e00000001000000fc020000000000401e00080001007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 128
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW128C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000080000fc000080000000101e00801000007fff,
          0x2003e00000000080000fc000080000000201e00003000007fff,
          0x2003e00000000080000fc000080000000401e00001001007fff,
          0x2003e00000000080000fc000080000000801e00001004007fff,
          0x2003e00000000080000fc000080010000001e00001000017fff,
          0x2003e00000000080000fc000180000000001e00021000007fff,
          0x2003e00000001000000fc020000000000003e00080002007fff,
          0x2003e00000001000000fc020000000000005e04080000007fff,
          0x2003e00000001000000fc020000000000009e00080000407fff,
          0x2003e00000001000000fc020000000000011e00088000007fff,
          0x2003e00000001000000fc020000000000021e01080000007fff,
          0x2003e00000001000000fc020000000000041e00080400007fff,
          0x2003e00000001000000fc020000000000081e20080000007fff,
          0x2003e00000001000000fc020000000000101e00880000007fff,
          0x2003e00000001000000fc020000000000201e00082000007fff,
          0x2003e00000001000000fc020000000000401e00080001007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 128
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW128Code (i : Fin 16) : ℕ :=
  (#[914, 904, 399, 483, 63, 908, 448, 1211, 322, 1036, 1209, 826, 1214, 1208, 952, 406] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW128L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW128Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW128R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW128Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW128Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW128.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW128Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW128.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW128
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW128C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW128L
    candidate27Grouped4510Genus1ColumnBasis1MergedW128R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 144
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW144 : List ℕ :=
  [0x2003e00000001000000fc020000000000801e00080004007fff,
    0x2003e00000001000000fc020000010000001e00080000017fff,
    0x2003e00000001000000fc020100000000001e000a0000007fff,
    0x2043e00000000000040fc200000000000001e00000000a07fff,
    0x800002003e00400000000000fc000800000000001e02000000207fff,
    0x2003e00000000000003fc001000000010001e00000800027fff,
    0x2003e00000000040010fc000040200000001e00000200207fff,
    0x2003e00000000080001fc000080000010001e00001800007fff,
    0x2003e00000000080002fc001080000000001e00001000027fff,
    0x2003e00000001000001fc020000000010001e00080800007fff,
    0x2003e00000001000002fc021000000000001e00080000027fff,
    0x2003e00000001080000fc020080000000001e00081000007fff,
    0x2003e00000002000100fc000000100100001e08000000207fff,
    0x2003e00000120000000fc000002000400001e00000040207fff,
    0x2013e00000000200000fc000000000044001e00000000287fff,
    0x2043e00000000000040fc200000000000003e00000002807fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 144
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW144C (i : Fin 16) : ℕ :=
  (#[0x2003e00000001000000fc020000000000801e00080004007fff,
          0x2003e00000001000000fc020000010000001e00080000017fff,
          0x2003e00000001000000fc020100000000001e000a0000007fff,
          0x2043e00000000000040fc200000000000001e00000000a07fff,
          0x800002003e00400000000000fc000800000000001e02000000207fff,
          0x2003e00000000000003fc001000000010001e00000800027fff,
          0x2003e00000000040010fc000040200000001e00000200207fff,
          0x2003e00000000080001fc000080000010001e00001800007fff,
          0x2003e00000000080002fc001080000000001e00001000027fff,
          0x2003e00000001000001fc020000000010001e00080800007fff,
          0x2003e00000001000002fc021000000000001e00080000027fff,
          0x2003e00000001080000fc020080000000001e00081000007fff,
          0x2003e00000002000100fc000000100100001e08000000207fff,
          0x2003e00000120000000fc000002000400001e00000040207fff,
          0x2013e00000000200000fc000000000044001e00000000287fff,
          0x2043e00000000000040fc200000000000003e00000002807fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 144
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW144Code (i : Fin 16) : ℕ :=
  (#[490, 70, 1120, 260, 286, 104, 270, 861, 105, 868, 112, 910, 288, 267, 174, 346] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW144L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW144Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW144R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW144Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW144Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW144.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW144Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW144.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW144
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW144C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW144L
    candidate27Grouped4510Genus1ColumnBasis1MergedW144R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 160
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW160 : List ℕ :=
  [0x2043e00000000000040fc200000000000005e04000000807fff,
    0x2043e00000000000040fc200000000000009e00000000c07fff,
    0x2043e00000000000040fc200000000000011e00008000807fff,
    0x2043e00000000000040fc200000000000021e01000000807fff,
    0x2043e00000000000040fc200000000000041e00000400807fff,
    0x2043e00000000000040fc200000000000081e20000000807fff,
    0x2043e00000000000040fc200000000000101e00800000807fff,
    0x2043e00000000000040fc200000000000201e00002000807fff,
    0x2043e00000000000040fc200000000000401e00000001807fff,
    0x2043e00000000000040fc200000000000801e00000004807fff,
    0x2043e00000000000040fc200000010000001e00000000817fff,
    0x2043e00000000000040fc200100000000001e00020000807fff,
    0x2083e00000000400000fc000001008000001e00400000207fff,
    0x800002003e00400000000000fc000800000000003e02000002007fff,
    0x800002003e00400000000000fc000800000000005e06000000007fff,
    0x800002003e00400000000000fc000800000000009e02000000407fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 160
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW160C (i : Fin 16) : ℕ :=
  (#[0x2043e00000000000040fc200000000000005e04000000807fff,
          0x2043e00000000000040fc200000000000009e00000000c07fff,
          0x2043e00000000000040fc200000000000011e00008000807fff,
          0x2043e00000000000040fc200000000000021e01000000807fff,
          0x2043e00000000000040fc200000000000041e00000400807fff,
          0x2043e00000000000040fc200000000000081e20000000807fff,
          0x2043e00000000000040fc200000000000101e00800000807fff,
          0x2043e00000000000040fc200000000000201e00002000807fff,
          0x2043e00000000000040fc200000000000401e00000001807fff,
          0x2043e00000000000040fc200000000000801e00000004807fff,
          0x2043e00000000000040fc200000010000001e00000000817fff,
          0x2043e00000000000040fc200100000000001e00020000807fff,
          0x2083e00000000400000fc000001008000001e00400000207fff,
          0x800002003e00400000000000fc000800000000003e02000002007fff,
          0x800002003e00400000000000fc000800000000005e06000000007fff,
          0x800002003e00400000000000fc000800000000009e02000000407fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 160
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW160Code (i : Fin 16) : ℕ :=
  (#[371, 302, 360, 369, 355, 374, 368, 358, 345, 347, 50, 362, 283, 454, 1463, 328] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW160L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW160Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW160R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW160Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW160Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW160.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW160Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW160.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW160
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW160C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW160L
    candidate27Grouped4510Genus1ColumnBasis1MergedW160R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 176
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW176 : List ℕ :=
  [0x800002003e00400000000000fc000800000000011e02008000007fff,
    0x800002003e00400000000000fc000800000000021e03000000007fff,
    0x800002003e00400000000000fc000800000000041e02000400007fff,
    0x800002003e00400000000000fc000800000000081e22000000007fff,
    0x800002003e00400000000000fc000800000000101e02800000007fff,
    0x800002003e00400000000000fc000800000000201e02002000007fff,
    0x800002003e00400000000000fc000800000000401e02000001007fff,
    0x800002003e00400000000000fc000800000000801e02000004007fff,
    0x800002003e00400000000000fc000800010000001e02000000017fff,
    0x800002003e00400000000000fc000900000000001e02020000007fff,
    0x2003e00000000040010fc000040200000003e00000202007fff,
    0x2003e00000000040010fc000040200000005e04000200007fff,
    0x2003e00000000040010fc000040200000009e00000200407fff,
    0x2003e00000000040010fc000040200000011e00008200007fff,
    0x2003e00000000040010fc000040200000021e01000200007fff,
    0x2003e00000000040010fc000040200000041e00000600007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 176
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW176C (i : Fin 16) : ℕ :=
  (#[0x800002003e00400000000000fc000800000000011e02008000007fff,
          0x800002003e00400000000000fc000800000000021e03000000007fff,
          0x800002003e00400000000000fc000800000000041e02000400007fff,
          0x800002003e00400000000000fc000800000000081e22000000007fff,
          0x800002003e00400000000000fc000800000000101e02800000007fff,
          0x800002003e00400000000000fc000800000000201e02002000007fff,
          0x800002003e00400000000000fc000800000000401e02000001007fff,
          0x800002003e00400000000000fc000800000000801e02000004007fff,
          0x800002003e00400000000000fc000800010000001e02000000017fff,
          0x800002003e00400000000000fc000900000000001e02020000007fff,
          0x2003e00000000040010fc000040200000003e00000202007fff,
          0x2003e00000000040010fc000040200000005e04000200007fff,
          0x2003e00000000040010fc000040200000009e00000200407fff,
          0x2003e00000000040010fc000040200000011e00008200007fff,
          0x2003e00000000040010fc000040200000021e01000200007fff,
          0x2003e00000000040010fc000040200000041e00000600007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 176
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW176Code (i : Fin 16) : ℕ :=
  (#[1042, 1420, 832, 1466, 1378, 958, 412, 496, 76, 1126, 438, 791, 312, 780, 789, 775] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW176L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW176Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW176R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW176Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW176Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW176.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW176Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW176.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW176
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW176C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW176L
    candidate27Grouped4510Genus1ColumnBasis1MergedW176R (by decide +kernel)

end Freely290
