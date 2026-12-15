/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2

/-! # Candidate 27 grouped 2130 genus 1 column basis 2 merged windows 576

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 576
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW576 : List ℕ :=
  [0x10000000000000010e01000000000000000001021ff,
    0x10000000000000010e01000000000000000080021ff,
    0x10000000000000010e01000000000000000200021ff,
    0x10000000000000010e01000000000000008000021ff,
    0x10000000000000010e01000000000000800000021ff,
    0x10000000000000010e01000000000001000000021ff,
    0x10000000000000010e01000000000008000000021ff,
    0x10000000000000010e01000000000100000000021ff,
    0x10000000000000010e01000000000800000000021ff,
    0x10000000000000010e01000000400000000000021ff,
    0x10000000000000010e01000000800000000000021ff,
    0x10000000000000010e01000001000000000000021ff,
    0x80000400000000010e00000000000200000000003ff,
    0x80000400000000010e00000000000200000000009ff,
    0x80000400000000010e00000000000200000001001ff,
    0x80000400000000010e00000000000200000080001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 576
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW576C (i : Fin 16) : ℕ :=
  (#[0x10000000000000010e01000000000000000001021ff,
          0x10000000000000010e01000000000000000080021ff,
          0x10000000000000010e01000000000000000200021ff,
          0x10000000000000010e01000000000000008000021ff,
          0x10000000000000010e01000000000000800000021ff,
          0x10000000000000010e01000000000001000000021ff,
          0x10000000000000010e01000000000008000000021ff,
          0x10000000000000010e01000000000100000000021ff,
          0x10000000000000010e01000000000800000000021ff,
          0x10000000000000010e01000000400000000000021ff,
          0x10000000000000010e01000000800000000000021ff,
          0x10000000000000010e01000001000000000000021ff,
          0x80000400000000010e00000000000200000000003ff,
          0x80000400000000010e00000000000200000000009ff,
          0x80000400000000010e00000000000200000001001ff,
          0x80000400000000010e00000000000200000080001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 576
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW576Code (i : Fin 16) : ℕ :=
  (#[299, 306, 308, 314, 322, 323, 326, 331, 334, 345, 346, 347, 44, 188, 836, 1340] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW576L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW576Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW576R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW576Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW576Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW576.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW576Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW576.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW576
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW576C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW576L
    candidate27Grouped2130Genus1ColumnBasis2MergedW576R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 592
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW592 : List ℕ :=
  [0x80000400000000010e00000000000200000200001ff,
    0x80000400000000010e00000000000200008000001ff,
    0x80000400000000010e00000000000200800000001ff,
    0x80000400000000010e00000000000201000000001ff,
    0x80000400000000010e00000000000208000000001ff,
    0x80000400000000010e00000000000300000000001ff,
    0x80000400000000010e00000000000a00000000001ff,
    0x80000400000000010e00000000400200000000001ff,
    0x80000400000000010e00000000800200000000001ff,
    0x80000400000000010e00000001000200000000001ff,
    0x8000000000000000014e00000000100000000000003ff,
    0x8000000000000000014e00000000100000000000009ff,
    0x8000000000000000014e00000000100000000001001ff,
    0x8000000000000000014e00000000100000000080001ff,
    0x8000000000000000014e00000000100000000200001ff,
    0x8000000000000000014e00000000100000008000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 592
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW592C (i : Fin 16) : ℕ :=
  (#[0x80000400000000010e00000000000200000200001ff,
          0x80000400000000010e00000000000200008000001ff,
          0x80000400000000010e00000000000200800000001ff,
          0x80000400000000010e00000000000201000000001ff,
          0x80000400000000010e00000000000208000000001ff,
          0x80000400000000010e00000000000300000000001ff,
          0x80000400000000010e00000000000a00000000001ff,
          0x80000400000000010e00000000400200000000001ff,
          0x80000400000000010e00000000800200000000001ff,
          0x80000400000000010e00000001000200000000001ff,
          0x8000000000000000014e00000000100000000000003ff,
          0x8000000000000000014e00000000100000000000009ff,
          0x8000000000000000014e00000000100000000001001ff,
          0x8000000000000000014e00000000100000000080001ff,
          0x8000000000000000014e00000000100000000200001ff,
          0x8000000000000000014e00000000100000008000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 592
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW592Code (i : Fin 16) : ℕ :=
  (#[1484, 1916, 2492, 2564, 2780, 3140, 3214, 3225, 3226, 3227, 55, 199, 847, 1351, 1495,
          1927] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW592L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW592Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW592R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW592Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW592Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW592.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW592Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW592.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW592
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW592C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW592L
    candidate27Grouped2130Genus1ColumnBasis2MergedW592R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 608
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW608 : List ℕ :=
  [0x8000000000000000014e00000000100000800000001ff,
    0x8000000000000000014e00000000100001000000001ff,
    0x8000000000000000014e00000000100008000000001ff,
    0x8000000000000000014e00000000100100000000001ff,
    0x8000000000000000014e00000000100800000000001ff,
    0x8000000000000000014e00000000500000000000001ff,
    0x8000000000000000014e00000000900000000000001ff,
    0x8000000000000000014e00000001100000000000001ff,
    0x10000001000000000010e00000000000000000010003ff,
    0x10000001000000000010e00000000000000000010009ff,
    0x10000001000000000010e00000000000000000011001ff,
    0x10000001000000000010e00000000000000000090001ff,
    0x10000001000000000010e00000000000000000210001ff,
    0x10000001000000000010e00000000000000008010001ff,
    0x10000001000000000010e00000000000000800010001ff,
    0x10000001000000000010e00000000000001000010001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 608
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW608C (i : Fin 16) : ℕ :=
  (#[0x8000000000000000014e00000000100000800000001ff,
          0x8000000000000000014e00000000100001000000001ff,
          0x8000000000000000014e00000000100008000000001ff,
          0x8000000000000000014e00000000100100000000001ff,
          0x8000000000000000014e00000000100800000000001ff,
          0x8000000000000000014e00000000500000000000001ff,
          0x8000000000000000014e00000000900000000000001ff,
          0x8000000000000000014e00000001100000000000001ff,
          0x10000001000000000010e00000000000000000010003ff,
          0x10000001000000000010e00000000000000000010009ff,
          0x10000001000000000010e00000000000000000011001ff,
          0x10000001000000000010e00000000000000000090001ff,
          0x10000001000000000010e00000000000000000210001ff,
          0x10000001000000000010e00000000000000008010001ff,
          0x10000001000000000010e00000000000000800010001ff,
          0x10000001000000000010e00000000000001000010001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 608
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW608Code (i : Fin 16) : ℕ :=
  (#[2503, 2575, 2791, 3151, 3367, 4017, 4018, 4019, 15, 159, 807, 1098, 1100, 1106, 1114,
          1115] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW608L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW608Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW608R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW608Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW608Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW608.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW608Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW608.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW608
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW608C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW608L
    candidate27Grouped2130Genus1ColumnBasis2MergedW608R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 624
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW624 : List ℕ :=
  [0x10000001000000000010e00000000000008000010001ff,
    0x10000001000000000010e00000000000100000010001ff,
    0x10000001000000000010e00000000000800000010001ff,
    0x10000001000000000010e00000000400000000010001ff,
    0x10000001000000000010e00000000800000000010001ff,
    0x10000001000000000010e00000001000000000010001ff,
    0x40000000000000000018e00000000000010000000003ff,
    0x40000000000000000018e00000000000010000000009ff,
    0x40000000000000000018e00000000000010000001001ff,
    0x40000000000000000018e00000000000010000080001ff,
    0x40000000000000000018e00000000000010000200001ff,
    0x40000000000000000018e00000000000010008000001ff,
    0x40000000000000000018e00000000000010800000001ff,
    0x40000000000000000018e00000000000011000000001ff,
    0x40000000000000000018e00000000000018000000001ff,
    0x40000000000000000018e00000000000110000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 624
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW624C (i : Fin 16) : ℕ :=
  (#[0x10000001000000000010e00000000000008000010001ff,
          0x10000001000000000010e00000000000100000010001ff,
          0x10000001000000000010e00000000000800000010001ff,
          0x10000001000000000010e00000000400000000010001ff,
          0x10000001000000000010e00000000800000000010001ff,
          0x10000001000000000010e00000001000000000010001ff,
          0x40000000000000000018e00000000000010000000003ff,
          0x40000000000000000018e00000000000010000000009ff,
          0x40000000000000000018e00000000000010000001001ff,
          0x40000000000000000018e00000000000010000080001ff,
          0x40000000000000000018e00000000000010000200001ff,
          0x40000000000000000018e00000000000010008000001ff,
          0x40000000000000000018e00000000000010800000001ff,
          0x40000000000000000018e00000000000011000000001ff,
          0x40000000000000000018e00000000000018000000001ff,
          0x40000000000000000018e00000000000110000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 624
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW624Code (i : Fin 16) : ℕ :=
  (#[1118, 1123, 1126, 1137, 1138, 1139, 39, 183, 831, 1335, 1479, 1911, 2487, 2559, 2775,
          2851] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW624L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW624Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW624R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW624Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW624Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW624.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW624Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW624.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW624
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW624C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW624L
    candidate27Grouped2130Genus1ColumnBasis2MergedW624R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 640
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW640 : List ℕ :=
  [0x40000000000000000018e00000000000810000000001ff,
    0x40000000000000000018e00000000400010000000001ff,
    0x40000000000000000018e00000000800010000000001ff,
    0x40000000000000000018e00000001000010000000001ff,
    0x80000000000004000010e00000000000000000000103ff,
    0x80000000000004000010e00000000000000000000109ff,
    0x80000000000004000010e00000000000000000001101ff,
    0x80000000000004000010e00000000000000000080101ff,
    0x80000000000004000010e00000000000000000200101ff,
    0x80000000000004000010e00000000000000008000101ff,
    0x80000000000004000010e00000000000000800000101ff,
    0x80000000000004000010e00000000000001000000101ff,
    0x80000000000004000010e00000000000008000000101ff,
    0x80000000000004000010e00000000000100000000101ff,
    0x80000000000004000010e00000000000800000000101ff,
    0x80000000000004000010e00000000400000000000101ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 640
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW640C (i : Fin 16) : ℕ :=
  (#[0x40000000000000000018e00000000000810000000001ff,
          0x40000000000000000018e00000000400010000000001ff,
          0x40000000000000000018e00000000800010000000001ff,
          0x40000000000000000018e00000001000010000000001ff,
          0x80000000000004000010e00000000000000000000103ff,
          0x80000000000004000010e00000000000000000000109ff,
          0x80000000000004000010e00000000000000000001101ff,
          0x80000000000004000010e00000000000000000080101ff,
          0x80000000000004000010e00000000000000000200101ff,
          0x80000000000004000010e00000000000000008000101ff,
          0x80000000000004000010e00000000000000800000101ff,
          0x80000000000004000010e00000000000001000000101ff,
          0x80000000000004000010e00000000000008000000101ff,
          0x80000000000004000010e00000000000100000000101ff,
          0x80000000000004000010e00000000000800000000101ff,
          0x80000000000004000010e00000000400000000000101ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 640
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW640Code (i : Fin 16) : ℕ :=
  (#[2854, 2865, 2866, 2867, 7, 151, 515, 522, 524, 530, 538, 539, 542, 547, 550, 561] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW640L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW640Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW640R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW640Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW640Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW640.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW640Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW640.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW640
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW640C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW640L
    candidate27Grouped2130Genus1ColumnBasis2MergedW640R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 656
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW656 : List ℕ :=
  [0x80000000000004000010e00000000800000000000101ff,
    0x80000000000004000010e00000001000000000000101ff,
    0x1000000000000020000010e00000000000000010000003ff,
    0x1000000000000020000010e00000000000000010000009ff,
    0x1000000000000020000010e00000000000000010001001ff,
    0x1000000000000020000010e00000000000000010080001ff,
    0x1000000000000020000010e00000000000000010200001ff,
    0x1000000000000020000010e00000000000000018000001ff,
    0x1000000000000020000010e00000000000000810000001ff,
    0x1000000000000020000010e00000000000001010000001ff,
    0x1000000000000020000010e00000000000008010000001ff,
    0x1000000000000020000010e00000000000100010000001ff,
    0x1000000000000020000010e00000000000800010000001ff,
    0x1000000000000020000010e00000000400000010000001ff,
    0x1000000000000020000010e00000000800000010000001ff,
    0x1000000000000020000010e00000001000000010000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 656
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW656C (i : Fin 16) : ℕ :=
  (#[0x80000000000004000010e00000000800000000000101ff,
          0x80000000000004000010e00000001000000000000101ff,
          0x1000000000000020000010e00000000000000010000003ff,
          0x1000000000000020000010e00000000000000010000009ff,
          0x1000000000000020000010e00000000000000010001001ff,
          0x1000000000000020000010e00000000000000010080001ff,
          0x1000000000000020000010e00000000000000010200001ff,
          0x1000000000000020000010e00000000000000018000001ff,
          0x1000000000000020000010e00000000000000810000001ff,
          0x1000000000000020000010e00000000000001010000001ff,
          0x1000000000000020000010e00000000000008010000001ff,
          0x1000000000000020000010e00000000000100010000001ff,
          0x1000000000000020000010e00000000000800010000001ff,
          0x1000000000000020000010e00000000400000010000001ff,
          0x1000000000000020000010e00000000800000010000001ff,
          0x1000000000000020000010e00000001000000010000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 656
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW656Code (i : Fin 16) : ℕ :=
  (#[562, 563, 27, 171, 819, 1323, 1467, 1899, 1978, 1979, 1982, 1987, 1990, 2001, 2002,
          2003] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW656L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW656Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW656R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW656Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW656Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW656.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW656Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW656.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW656
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW656C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW656L
    candidate27Grouped2130Genus1ColumnBasis2MergedW656R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 672
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW672 : List ℕ :=
  [0x10000000000000001000010e00000000000040000000003ff,
    0x10000000000000001000010e00000000000040000000009ff,
    0x10000000000000001000010e00000000000040000001001ff,
    0x10000000000000001000010e00000000000040000080001ff,
    0x10000000000000001000010e00000000000040000200001ff,
    0x10000000000000001000010e00000000000040008000001ff,
    0x10000000000000001000010e00000000000040800000001ff,
    0x10000000000000001000010e00000000000041000000001ff,
    0x10000000000000001000010e00000000000048000000001ff,
    0x10000000000000001000010e00000000000140000000001ff,
    0x10000000000000001000010e00000000000840000000001ff,
    0x10000000000000001000010e00000000400040000000001ff,
    0x10000000000000001000010e00000000800040000000001ff,
    0x10000000000000001000010e00000001000040000000001ff,
    0x8000000000000000010000010e00000000000000004000003ff,
    0x8000000000000000010000010e00000000000000004000009ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 672
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW672C (i : Fin 16) : ℕ :=
  (#[0x10000000000000001000010e00000000000040000000003ff,
          0x10000000000000001000010e00000000000040000000009ff,
          0x10000000000000001000010e00000000000040000001001ff,
          0x10000000000000001000010e00000000000040000080001ff,
          0x10000000000000001000010e00000000000040000200001ff,
          0x10000000000000001000010e00000000000040008000001ff,
          0x10000000000000001000010e00000000000040800000001ff,
          0x10000000000000001000010e00000000000041000000001ff,
          0x10000000000000001000010e00000000000048000000001ff,
          0x10000000000000001000010e00000000000140000000001ff,
          0x10000000000000001000010e00000000000840000000001ff,
          0x10000000000000001000010e00000000400040000000001ff,
          0x10000000000000001000010e00000000800040000000001ff,
          0x10000000000000001000010e00000001000040000000001ff,
          0x8000000000000000010000010e00000000000000004000003ff,
          0x8000000000000000010000010e00000000000000004000009ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 672
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW672Code (i : Fin 16) : ℕ :=
  (#[41, 185, 833, 1337, 1481, 1913, 2489, 2561, 2777, 2995, 2998, 3009, 3010, 3011, 25,
          169] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW672L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW672Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW672R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW672Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW672Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW672.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW672Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW672.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW672
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW672C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW672L
    candidate27Grouped2130Genus1ColumnBasis2MergedW672R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 688
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW688 : List ℕ :=
  [0x8000000000000000010000010e00000000000000004001001ff,
    0x8000000000000000010000010e00000000000000004080001ff,
    0x8000000000000000010000010e00000000000000004200001ff,
    0x8000000000000000010000010e0000000000000000c000001ff,
    0x8000000000000000010000010e00000000000000804000001ff,
    0x8000000000000000010000010e00000000000001004000001ff,
    0x8000000000000000010000010e00000000000008004000001ff,
    0x8000000000000000010000010e00000000000100004000001ff,
    0x8000000000000000010000010e00000000000800004000001ff,
    0x8000000000000000010000010e00000000400000004000001ff,
    0x8000000000000000010000010e00000000800000004000001ff,
    0x8000000000000000010000010e00000001000000004000001ff,
    0x10000001090e00000000000400400000001ff, 0x10000002090e00000000000400000800001ff,
    0x10000004090e00000000000404000000001ff, 0x10000008090e00000000000400000000401ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 688
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW688C (i : Fin 16) : ℕ :=
  (#[0x8000000000000000010000010e00000000000000004001001ff,
          0x8000000000000000010000010e00000000000000004080001ff,
          0x8000000000000000010000010e00000000000000004200001ff,
          0x8000000000000000010000010e0000000000000000c000001ff,
          0x8000000000000000010000010e00000000000000804000001ff,
          0x8000000000000000010000010e00000000000001004000001ff,
          0x8000000000000000010000010e00000000000008004000001ff,
          0x8000000000000000010000010e00000000000100004000001ff,
          0x8000000000000000010000010e00000000000800004000001ff,
          0x8000000000000000010000010e00000000400000004000001ff,
          0x8000000000000000010000010e00000000800000004000001ff,
          0x8000000000000000010000010e00000001000000004000001ff,
          0x10000001090e00000000000400400000001ff,
          0x10000002090e00000000000400000800001ff,
          0x10000004090e00000000000404000000001ff,
          0x10000008090e00000000000400000000401ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 688
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW688Code (i : Fin 16) : ℕ :=
  (#[817, 1321, 1465, 1826, 1834, 1835, 1838, 1843, 1846, 1857, 1858, 1859, 2421, 1629,
          2709, 693] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW688L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW688Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW688R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW688Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW688Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW688.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW688Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW688.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW688
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW688C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW688L
    candidate27Grouped2130Genus1ColumnBasis2MergedW688R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 704
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW704 : List ℕ :=
  [0x10000010090e00000000200400000000001ff, 0x10000100090e00000000000400000000081ff,
    0x10000400090e00000000000400040000001ff, 0x10002000090e00000000000400020000001ff,
    0x10008000090e00000000000400000040001ff, 0x10040000090e00000000000400000100001ff,
    0x10100000090e00000000000400200000001ff, 0x10200000090e00000000004400000000001ff,
    0x10400000090e00000000020400000000001ff, 0x10800000090e00000000000420000000001ff,
    0x12000000090e00000000000400100000001ff, 0x80000000030e00030000000000000000003ff,
    0x80000000030e00030000000000000000009ff, 0x80000000030e00030000000000000001001ff,
    0x80000000030e00030000000000000080001ff, 0x80000000030e00030000000000000200001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 704
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW704C (i : Fin 16) : ℕ :=
  (#[0x10000010090e00000000200400000000001ff, 0x10000100090e00000000000400000000081ff,
          0x10000400090e00000000000400040000001ff,
          0x10002000090e00000000000400020000001ff,
          0x10008000090e00000000000400000040001ff,
          0x10040000090e00000000000400000100001ff,
          0x10100000090e00000000000400200000001ff,
          0x10200000090e00000000004400000000001ff,
          0x10400000090e00000000020400000000001ff,
          0x10800000090e00000000000420000000001ff,
          0x12000000090e00000000000400100000001ff,
          0x80000000030e00030000000000000000003ff,
          0x80000000030e00030000000000000000009ff,
          0x80000000030e00030000000000000001001ff,
          0x80000000030e00030000000000000080001ff,
          0x80000000030e00030000000000000200001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 704
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW704Code (i : Fin 16) : ℕ :=
  (#[3296, 477, 2133, 2061, 1269, 1413, 2349, 3289, 3292, 2925, 2277, 68, 212, 860, 1364,
          1508] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW704L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW704Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW704R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW704Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW704Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW704.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW704Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW704.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW704
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW704C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW704L
    candidate27Grouped2130Genus1ColumnBasis2MergedW704R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 720
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW720 : List ℕ :=
  [0x80000000030e00030000000000008000001ff, 0x80000000030e00030000000000800000001ff,
    0x80000000030e00030000000001000000001ff, 0x80000000030e00030000000008000000001ff,
    0x80000000030e00030000000100000000001ff, 0x80000000030e00030000000800000000001ff,
    0x80000000030e00030000400000000000001ff, 0x80000000030e00030000800000000000001ff,
    0x80000000030e00030001000000000000001ff, 0x100000001110e00000000000000400008001ff,
    0x100000002110e00000000000000000808001ff, 0x100000004110e00000000000004000008001ff,
    0x100000008110e00000000000000000008401ff, 0x100000010110e00000000200000000008001ff,
    0x100000100110e00000000000000000008081ff, 0x100000400110e00000000000000040008001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 720
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW720C (i : Fin 16) : ℕ :=
  (#[0x80000000030e00030000000000008000001ff, 0x80000000030e00030000000000800000001ff,
          0x80000000030e00030000000001000000001ff,
          0x80000000030e00030000000008000000001ff,
          0x80000000030e00030000000100000000001ff,
          0x80000000030e00030000000800000000001ff,
          0x80000000030e00030000400000000000001ff,
          0x80000000030e00030000800000000000001ff,
          0x80000000030e00030001000000000000001ff,
          0x100000001110e00000000000000400008001ff,
          0x100000002110e00000000000000000808001ff,
          0x100000004110e00000000000004000008001ff,
          0x100000008110e00000000000000000008401ff,
          0x100000010110e00000000200000000008001ff,
          0x100000100110e00000000000000000008081ff,
          0x100000400110e00000000000000040008001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 720
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW720Code (i : Fin 16) : ℕ :=
  (#[1940, 2516, 2588, 2804, 3164, 3380, 4172, 4244, 4316, 1041, 1030, 1045, 662, 1064,
          446, 1037] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW720L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW720Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW720R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW720Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW720Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW720.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW720Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW720.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW720
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW720C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW720L
    candidate27Grouped2130Genus1ColumnBasis2MergedW720R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 736
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW736 : List ℕ :=
  [0x100002000110e00000000000000020008001ff, 0x100008000110e00000000000000000048001ff,
    0x100040000110e00000000000000000108001ff, 0x100100000110e00000000000000200008001ff,
    0x100200000110e00000000004000000008001ff, 0x100400000110e00000000020000000008001ff,
    0x100800000110e00000000000020000008001ff, 0x102000000110e00000000000000100008001ff,
    0x800000000410e00000014000000000000003ff, 0x800000000410e00000014000000000000009ff,
    0x800000000410e00000014000000000001001ff, 0x800000000410e00000014000000000080001ff,
    0x800000000410e00000014000000000200001ff, 0x800000000410e00000014000000008000001ff,
    0x800000000410e00000014000000800000001ff, 0x800000000410e00000014000001000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 736
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW736C (i : Fin 16) : ℕ :=
  (#[0x100002000110e00000000000000020008001ff, 0x100008000110e00000000000000000048001ff,
          0x100040000110e00000000000000000108001ff,
          0x100100000110e00000000000000200008001ff,
          0x100200000110e00000000004000000008001ff,
          0x100400000110e00000000020000000008001ff,
          0x100800000110e00000000000020000008001ff,
          0x102000000110e00000000000000100008001ff,
          0x800000000410e00000014000000000000003ff,
          0x800000000410e00000014000000000000009ff,
          0x800000000410e00000014000000000001001ff,
          0x800000000410e00000014000000000080001ff,
          0x800000000410e00000014000000000200001ff,
          0x800000000410e00000014000000008000001ff,
          0x800000000410e00000014000000800000001ff,
          0x800000000410e00000014000001000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 736
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW736Code (i : Fin 16) : ℕ :=
  (#[1036, 1025, 1027, 1040, 1057, 1060, 1048, 1039, 61, 205, 853, 1357, 1501, 1933, 2509,
          2581] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW736L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW736Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW736R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW736Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW736Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW736.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW736Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW736.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW736
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW736C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW736L
    candidate27Grouped2130Genus1ColumnBasis2MergedW736R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 752
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW752 : List ℕ :=
  [0x800000000410e00000014000008000000001ff, 0x800000000410e00000014000100000000001ff,
    0x800000000410e00000014000800000000001ff, 0x800000000410e00000014400000000000001ff,
    0x800000000410e00000014800000000000001ff, 0x800000000410e00000015000000000000001ff,
    0x8000000000010e88001000000000000000003ff, 0x8000000000010e88001000000000000000009ff,
    0x8000000000010e88001000000000000001001ff, 0x8000000000010e88001000000000000080001ff,
    0x8000000000010e88001000000000000200001ff, 0x8000000000010e88001000000000008000001ff,
    0x8000000000010e88001000000000800000001ff, 0x8000000000010e88001000000001000000001ff,
    0x8000000000010e88001000000008000000001ff, 0x8000000000010e88001000000100000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 752
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW752C (i : Fin 16) : ℕ :=
  (#[0x800000000410e00000014000008000000001ff, 0x800000000410e00000014000100000000001ff,
          0x800000000410e00000014000800000000001ff,
          0x800000000410e00000014400000000000001ff,
          0x800000000410e00000014800000000000001ff,
          0x800000000410e00000015000000000000001ff,
          0x8000000000010e88001000000000000000003ff,
          0x8000000000010e88001000000000000000009ff,
          0x8000000000010e88001000000000000001001ff,
          0x8000000000010e88001000000000000080001ff,
          0x8000000000010e88001000000000000200001ff,
          0x8000000000010e88001000000000008000001ff,
          0x8000000000010e88001000000000800000001ff,
          0x8000000000010e88001000000001000000001ff,
          0x8000000000010e88001000000008000000001ff,
          0x8000000000010e88001000000100000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 752
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW752Code (i : Fin 16) : ℕ :=
  (#[2797, 3157, 3373, 4165, 4237, 4309, 66, 210, 858, 1362, 1506, 1938, 2514, 2586, 2802,
          3162] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW752L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW752Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW752R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW752Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW752Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW752.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW752Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW752.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW752
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW752C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW752L
    candidate27Grouped2130Genus1ColumnBasis2MergedW752R (by decide +kernel)

end Freely290
