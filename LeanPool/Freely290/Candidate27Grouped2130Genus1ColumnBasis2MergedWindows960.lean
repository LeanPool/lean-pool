/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2

/-! # Candidate 27 grouped 2130 genus 1 column basis 2 merged windows 960

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 960
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW960 : List ℕ :=
  [0x100000000000000011e00002002000008000000001ff,
    0x100000000000000011e00002002000100000000001ff,
    0x100000000000000011e00002002000800000000001ff,
    0x100000000000000011e00002002400000000000001ff,
    0x100000000000000011e00002002800000000000001ff,
    0x100000000000000011e00002003000000000000001ff,
    0x2000000000080000010e00080400000000000000003ff,
    0x2000000000080000010e00080400000000000000009ff,
    0x2000000000080000010e00080400000000000001001ff,
    0x2000000000080000010e00080400000000000080001ff,
    0x2000000000080000010e00080400000000000200001ff,
    0x2000000000080000010e00080400000000008000001ff,
    0x2000000000080000010e00080400000000800000001ff,
    0x2000000000080000010e00080400000001000000001ff,
    0x2000000000080000010e00080400000008000000001ff,
    0x2000000000080000010e00080400000100000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 960
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW960C (i : Fin 16) : ℕ :=
  (#[0x100000000000000011e00002002000008000000001ff,
          0x100000000000000011e00002002000100000000001ff,
          0x100000000000000011e00002002000800000000001ff,
          0x100000000000000011e00002002400000000000001ff,
          0x100000000000000011e00002002800000000000001ff,
          0x100000000000000011e00002003000000000000001ff,
          0x2000000000080000010e00080400000000000000003ff,
          0x2000000000080000010e00080400000000000000009ff,
          0x2000000000080000010e00080400000000000001001ff,
          0x2000000000080000010e00080400000000000080001ff,
          0x2000000000080000010e00080400000000000200001ff,
          0x2000000000080000010e00080400000000008000001ff,
          0x2000000000080000010e00080400000000800000001ff,
          0x2000000000080000010e00080400000001000000001ff,
          0x2000000000080000010e00080400000008000000001ff,
          0x2000000000080000010e00080400000100000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 960
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW960Code (i : Fin 16) : ℕ :=
  (#[2796, 3156, 3372, 4164, 4236, 4308, 65, 209, 857, 1361, 1505, 1937, 2513, 2585, 2801,
          3161] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW960L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW960Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW960R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW960Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW960Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW960.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW960Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW960.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW960
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW960C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW960L
    candidate27Grouped2130Genus1ColumnBasis2MergedW960R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 976
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW976 : List ℕ :=
  [0x2000000000080000010e00080400000800000000001ff,
    0x2000000000080000010e00080400400000000000001ff,
    0x2000000000080000010e00080400800000000000001ff,
    0x2000000000080000010e00080401000000000000001ff,
    0x4000000000000200010e60000000000000000000003ff,
    0x4000000000000200010e60000000000000000000009ff,
    0x4000000000000200010e60000000000000000001001ff,
    0x4000000000000200010e60000000000000000080001ff,
    0x4000000000000200010e60000000000000000200001ff,
    0x4000000000000200010e60000000000000008000001ff,
    0x4000000000000200010e60000000000000800000001ff,
    0x4000000000000200010e60000000000001000000001ff,
    0x4000000000000200010e60000000000008000000001ff,
    0x4000000000000200010e60000000000100000000001ff,
    0x4000000000000200010e60000000000800000000001ff,
    0x4000000000000200010e60000000400000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 976
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW976C (i : Fin 16) : ℕ :=
  (#[0x2000000000080000010e00080400000800000000001ff,
          0x2000000000080000010e00080400400000000000001ff,
          0x2000000000080000010e00080400800000000000001ff,
          0x2000000000080000010e00080401000000000000001ff,
          0x4000000000000200010e60000000000000000000003ff,
          0x4000000000000200010e60000000000000000000009ff,
          0x4000000000000200010e60000000000000000001001ff,
          0x4000000000000200010e60000000000000000080001ff,
          0x4000000000000200010e60000000000000000200001ff,
          0x4000000000000200010e60000000000000008000001ff,
          0x4000000000000200010e60000000000000800000001ff,
          0x4000000000000200010e60000000000001000000001ff,
          0x4000000000000200010e60000000000008000000001ff,
          0x4000000000000200010e60000000000100000000001ff,
          0x4000000000000200010e60000000000800000000001ff,
          0x4000000000000200010e60000000400000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 976
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW976Code (i : Fin 16) : ℕ :=
  (#[3377, 4169, 4241, 4313, 71, 215, 863, 1367, 1511, 1943, 2519, 2591, 2807, 3167, 3383,
          4175] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW976L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW976Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW976R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW976Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW976Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW976.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW976Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW976.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW976
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW976C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW976L
    candidate27Grouped2130Genus1ColumnBasis2MergedW976R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 992
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW992 : List ℕ :=
  [0x4000000000000200010e60000000800000000000001ff,
    0x4000000000000200010e60000001000000000000001ff,
    0x8000000000000001014e00000000100000400000001ff,
    0x8000000000000002014e00000000100000000800001ff,
    0x8000000000000004014e00000000100004000000001ff,
    0x8000000000000008014e00000000100000000000401ff,
    0x8000000000000010014e00000000300000000000001ff,
    0x8000000000000100014e00000000100000000000081ff,
    0x8000000000000400014e00000000100000040000001ff,
    0x8000000000002000014e00000000100000020000001ff,
    0x8000000000008000014e00000000100000000040001ff,
    0x8000000000040000014e00000000100000000100001ff,
    0x8000000000100000014e00000000100000200000001ff,
    0x8000000000200000014e00000000104000000000001ff,
    0x8000000000400000014e00000000120000000000001ff,
    0x8000000000800000014e00000000100020000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 992
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW992C (i : Fin 16) : ℕ :=
  (#[0x4000000000000200010e60000000800000000000001ff,
          0x4000000000000200010e60000001000000000000001ff,
          0x8000000000000001014e00000000100000400000001ff,
          0x8000000000000002014e00000000100000000800001ff,
          0x8000000000000004014e00000000100004000000001ff,
          0x8000000000000008014e00000000100000000000401ff,
          0x8000000000000010014e00000000300000000000001ff,
          0x8000000000000100014e00000000100000000000081ff,
          0x8000000000000400014e00000000100000040000001ff,
          0x8000000000002000014e00000000100000020000001ff,
          0x8000000000008000014e00000000100000000040001ff,
          0x8000000000040000014e00000000100000000100001ff,
          0x8000000000100000014e00000000100000200000001ff,
          0x8000000000200000014e00000000104000000000001ff,
          0x8000000000400000014e00000000120000000000001ff,
          0x8000000000800000014e00000000100020000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 992
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW992Code (i : Fin 16) : ℕ :=
  (#[4247, 4319, 2431, 1639, 2719, 703, 4016, 487, 2143, 2071, 1279, 1423, 2359, 3583,
          3799, 2935] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW992L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW992Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW992R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW992Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW992Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW992.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW992Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW992.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW992
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW992C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW992L
    candidate27Grouped2130Genus1ColumnBasis2MergedW992R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1008
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1008 : List ℕ :=
  [0x8000000002000000014e00000000100000100000001ff,
    0x10000001000000001010e00000000000000400010001ff,
    0x10000001000000002010e00000000000000000810001ff,
    0x10000001000000004010e00000000000004000010001ff,
    0x10000001000000008010e00000000000000000010401ff,
    0x10000001000000010010e00000000200000000010001ff,
    0x10000001000000100010e00000000000000000010081ff,
    0x10000001000000400010e00000000000000040010001ff,
    0x10000001000002000010e00000000000000020010001ff,
    0x10000001000008000010e00000000000000000050001ff,
    0x10000001000040000010e00000000000000000110001ff,
    0x10000001000100000010e00000000000000200010001ff,
    0x10000001000200000010e00000000004000000010001ff,
    0x10000001000400000010e00000000020000000010001ff,
    0x10000001000800000010e00000000000020000010001ff,
    0x10000001002000000010e00000000000000100010001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1008
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1008C (i : Fin 16) : ℕ :=
  (#[0x8000000002000000014e00000000100000100000001ff,
          0x10000001000000001010e00000000000000400010001ff,
          0x10000001000000002010e00000000000000000810001ff,
          0x10000001000000004010e00000000000004000010001ff,
          0x10000001000000008010e00000000000000000010401ff,
          0x10000001000000010010e00000000200000000010001ff,
          0x10000001000000100010e00000000000000000010081ff,
          0x10000001000000400010e00000000000000040010001ff,
          0x10000001000002000010e00000000000000020010001ff,
          0x10000001000008000010e00000000000000000050001ff,
          0x10000001000040000010e00000000000000000110001ff,
          0x10000001000100000010e00000000000000200010001ff,
          0x10000001000200000010e00000000004000000010001ff,
          0x10000001000400000010e00000000020000000010001ff,
          0x10000001000800000010e00000000000020000010001ff,
          0x10000001002000000010e00000000000000100010001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1008
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1008Code (i : Fin 16) : ℕ :=
  (#[2287, 1113, 1102, 1117, 663, 1136, 447, 1109, 1108, 1097, 1099, 1112, 1129, 1132,
          1120, 1111] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1008L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1008Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1008R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1008Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1008Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1008.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1008Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1008.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1008
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1008C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1008L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1008R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1024
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1024 : List ℕ :=
  [0x40000000000000001018e00000000000010400000001ff,
    0x40000000000000002018e00000000000010000800001ff,
    0x40000000000000004018e00000000000014000000001ff,
    0x40000000000000008018e00000000000010000000401ff,
    0x40000000000000010018e00000000200010000000001ff,
    0x40000000000000100018e00000000000010000000081ff,
    0x40000000000000400018e00000000000010040000001ff,
    0x40000000000002000018e00000000000010020000001ff,
    0x40000000000008000018e00000000000010000040001ff,
    0x40000000000040000018e00000000000010000100001ff,
    0x40000000000100000018e00000000000010200000001ff,
    0x40000000000200000018e00000000004010000000001ff,
    0x40000000000400000018e00000000020010000000001ff,
    0x40000000000800000018e00000000000030000000001ff,
    0x40000000002000000018e00000000000010100000001ff,
    0x80000000000004001010e00000000000000400000101ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1024
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1024C (i : Fin 16) : ℕ :=
  (#[0x40000000000000001018e00000000000010400000001ff,
          0x40000000000000002018e00000000000010000800001ff,
          0x40000000000000004018e00000000000014000000001ff,
          0x40000000000000008018e00000000000010000000401ff,
          0x40000000000000010018e00000000200010000000001ff,
          0x40000000000000100018e00000000000010000000081ff,
          0x40000000000000400018e00000000000010040000001ff,
          0x40000000000002000018e00000000000010020000001ff,
          0x40000000000008000018e00000000000010000040001ff,
          0x40000000000040000018e00000000000010000100001ff,
          0x40000000000100000018e00000000000010200000001ff,
          0x40000000000200000018e00000000004010000000001ff,
          0x40000000000400000018e00000000020010000000001ff,
          0x40000000000800000018e00000000000030000000001ff,
          0x40000000002000000018e00000000000010100000001ff,
          0x80000000000004001010e00000000000000400000101ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1024
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1024Code (i : Fin 16) : ℕ :=
  (#[2415, 1623, 2703, 687, 2864, 471, 2127, 2055, 1263, 1407, 2343, 2857, 2860, 2848,
          2271, 537] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1024L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1024Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1024R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1024Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1024Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1024.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1024Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1024.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1024
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1024C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1024L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1024R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1040
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1040 : List ℕ :=
  [0x80000000000004002010e00000000000000000800101ff,
    0x80000000000004004010e00000000000004000000101ff,
    0x80000000000004008010e00000000000000000000501ff,
    0x80000000000004010010e00000000200000000000101ff,
    0x80000000000004100010e00000000000000000000181ff,
    0x80000000000004400010e00000000000000040000101ff,
    0x80000000000006000010e00000000000000020000101ff,
    0x8000000000000c000010e00000000000000000040101ff,
    0x80000000000044000010e00000000000000000100101ff,
    0x80000000000104000010e00000000000000200000101ff,
    0x80000000000204000010e00000000004000000000101ff,
    0x80000000000404000010e00000000020000000000101ff,
    0x80000000000804000010e00000000000020000000101ff,
    0x80000000002004000010e00000000000000100000101ff,
    0x900000004000000000010e00000000000000000000043ff,
    0x900000004000000000010e00000000000000000000049ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1040
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1040C (i : Fin 16) : ℕ :=
  (#[0x80000000000004002010e00000000000000000800101ff,
          0x80000000000004004010e00000000000004000000101ff,
          0x80000000000004008010e00000000000000000000501ff,
          0x80000000000004010010e00000000200000000000101ff,
          0x80000000000004100010e00000000000000000000181ff,
          0x80000000000004400010e00000000000000040000101ff,
          0x80000000000006000010e00000000000000020000101ff,
          0x8000000000000c000010e00000000000000000040101ff,
          0x80000000000044000010e00000000000000000100101ff,
          0x80000000000104000010e00000000000000200000101ff,
          0x80000000000204000010e00000000004000000000101ff,
          0x80000000000404000010e00000000020000000000101ff,
          0x80000000000804000010e00000000000020000000101ff,
          0x80000000002004000010e00000000000000100000101ff,
          0x900000004000000000010e00000000000000000000043ff,
          0x900000004000000000010e00000000000000000000049ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1040
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1040Code (i : Fin 16) : ℕ :=
  (#[526, 541, 513, 560, 439, 533, 532, 521, 523, 536, 553, 556, 544, 535, 5, 149] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1040L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1040Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1040R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1040Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1040Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1040.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1040Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1040.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1040
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1040C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1040L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1040R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1056
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1056 : List ℕ :=
  [0x900000004000000000010e00000000000000000001041ff,
    0x900000004000000000010e00000000000000000080041ff,
    0x900000004000000000010e00000000000000000200041ff,
    0x900000004000000000010e00000000000000008000041ff,
    0x900000004000000000010e00000000000000800000041ff,
    0x900000004000000000010e00000000000001000000041ff,
    0x900000004000000000010e00000000000008000000041ff,
    0x900000004000000000010e00000000000100000000041ff,
    0x900000004000000000010e00000000000800000000041ff,
    0x900000004000000000010e00000000400000000000041ff,
    0x900000004000000000010e00000000800000000000041ff,
    0x900000004000000000010e00000001000000000000041ff,
    0x1000000000000020001010e00000000000000410000001ff,
    0x1000000000000020002010e00000000000000010800001ff,
    0x1000000000000020004010e00000000000004010000001ff,
    0x1000000000000020008010e00000000000000010000401ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1056
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1056C (i : Fin 16) : ℕ :=
  (#[0x900000004000000000010e00000000000000000001041ff,
          0x900000004000000000010e00000000000000000080041ff,
          0x900000004000000000010e00000000000000000200041ff,
          0x900000004000000000010e00000000000000008000041ff,
          0x900000004000000000010e00000000000000800000041ff,
          0x900000004000000000010e00000000000001000000041ff,
          0x900000004000000000010e00000000000008000000041ff,
          0x900000004000000000010e00000000000100000000041ff,
          0x900000004000000000010e00000000000800000000041ff,
          0x900000004000000000010e00000000400000000000041ff,
          0x900000004000000000010e00000000800000000000041ff,
          0x900000004000000000010e00000001000000000000041ff,
          0x1000000000000020001010e00000000000000410000001ff,
          0x1000000000000020002010e00000000000000010800001ff,
          0x1000000000000020004010e00000000000004010000001ff,
          0x1000000000000020008010e00000000000000010000401ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1056
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1056Code (i : Fin 16) : ℕ :=
  (#[371, 378, 380, 386, 394, 395, 398, 403, 406, 417, 418, 419, 1977, 1611, 1981, 675] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1056L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1056Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1056R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1056Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1056Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1056.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1056Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1056.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1056
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1056C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1056L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1056R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1072
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1072 : List ℕ :=
  [0x1000000000000020010010e00000000200000010000001ff,
    0x1000000000000020100010e00000000000000010000081ff,
    0x1000000000000020400010e00000000000000050000001ff,
    0x1000000000000022000010e00000000000000030000001ff,
    0x1000000000000028000010e00000000000000010040001ff,
    0x1000000000000060000010e00000000000000010100001ff,
    0x1000000000000120000010e00000000000000210000001ff,
    0x1000000000000220000010e00000000004000010000001ff,
    0x1000000000000420000010e00000000020000010000001ff,
    0x1000000000000820000010e00000000000020010000001ff,
    0x1000000000002020000010e00000000000000110000001ff,
    0x2000000000000000000012e00240000000000000000003ff,
    0x2000000000000000000012e00240000000000000000009ff,
    0x2000000000000000000012e00240000000000000001001ff,
    0x2000000000000000000012e00240000000000000080001ff,
    0x2000000000000000000012e00240000000000000200001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1072
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1072C (i : Fin 16) : ℕ :=
  (#[0x1000000000000020010010e00000000200000010000001ff,
          0x1000000000000020100010e00000000000000010000081ff,
          0x1000000000000020400010e00000000000000050000001ff,
          0x1000000000000022000010e00000000000000030000001ff,
          0x1000000000000028000010e00000000000000010040001ff,
          0x1000000000000060000010e00000000000000010100001ff,
          0x1000000000000120000010e00000000000000210000001ff,
          0x1000000000000220000010e00000000004000010000001ff,
          0x1000000000000420000010e00000000020000010000001ff,
          0x1000000000000820000010e00000000000020010000001ff,
          0x1000000000002020000010e00000000000000110000001ff,
          0x2000000000000000000012e00240000000000000000003ff,
          0x2000000000000000000012e00240000000000000000009ff,
          0x2000000000000000000012e00240000000000000001001ff,
          0x2000000000000000000012e00240000000000000080001ff,
          0x2000000000000000000012e00240000000000000200001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1072
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1072Code (i : Fin 16) : ℕ :=
  (#[2000, 459, 1973, 1972, 1251, 1395, 1976, 1993, 1996, 1984, 1975, 69, 213, 861, 1365,
          1509] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1072L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1072Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1072R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1072Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1072Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1072.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1072Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1072.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1072
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1072C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1072L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1072R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1088
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1088 : List ℕ :=
  [0x2000000000000000000012e00240000000000008000001ff,
    0x2000000000000000000012e00240000000000800000001ff,
    0x2000000000000000000012e00240000000001000000001ff,
    0x2000000000000000000012e00240000000008000000001ff,
    0x2000000000000000000012e00240000000100000000001ff,
    0x2000000000000000000012e00240000000800000000001ff,
    0x2000000000000000000012e00240000400000000000001ff,
    0x2000000000000000000012e00240000800000000000001ff,
    0x2000000000000000000012e00240001000000000000001ff,
    0x4000000000000000800010e00100100000000000000003ff,
    0x4000000000000000800010e00100100000000000000009ff,
    0x4000000000000000800010e00100100000000000001001ff,
    0x4000000000000000800010e00100100000000000080001ff,
    0x4000000000000000800010e00100100000000000200001ff,
    0x4000000000000000800010e00100100000000008000001ff,
    0x4000000000000000800010e00100100000000800000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1088
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1088C (i : Fin 16) : ℕ :=
  (#[0x2000000000000000000012e00240000000000008000001ff,
          0x2000000000000000000012e00240000000000800000001ff,
          0x2000000000000000000012e00240000000001000000001ff,
          0x2000000000000000000012e00240000000008000000001ff,
          0x2000000000000000000012e00240000000100000000001ff,
          0x2000000000000000000012e00240000000800000000001ff,
          0x2000000000000000000012e00240000400000000000001ff,
          0x2000000000000000000012e00240000800000000000001ff,
          0x2000000000000000000012e00240001000000000000001ff,
          0x4000000000000000800010e00100100000000000000003ff,
          0x4000000000000000800010e00100100000000000000009ff,
          0x4000000000000000800010e00100100000000000001001ff,
          0x4000000000000000800010e00100100000000000080001ff,
          0x4000000000000000800010e00100100000000000200001ff,
          0x4000000000000000800010e00100100000000008000001ff,
          0x4000000000000000800010e00100100000000800000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1088
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1088Code (i : Fin 16) : ℕ :=
  (#[1941, 2517, 2589, 2805, 3165, 3381, 4173, 4245, 4317, 64, 208, 856, 1360, 1504, 1936,
          2512] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1088L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1088Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1088R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1088Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1088Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1088.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1088Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1088.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1088
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1088C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1088L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1088R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1104
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1104 : List ℕ :=
  [0x4000000000000000800010e00100100000001000000001ff,
    0x4000000000000000800010e00100100000008000000001ff,
    0x4000000000000000800010e00100100000100000000001ff,
    0x4000000000000000800010e00100100000800000000001ff,
    0x4000000000000000800010e00100100400000000000001ff,
    0x4000000000000000800010e00100100800000000000001ff,
    0x4000000000000000800010e00100101000000000000001ff,
    0x8000000000001000000010f00800000000000000000003ff,
    0x8000000000001000000010f00800000000000000000009ff,
    0x8000000000001000000010f00800000000000000001001ff,
    0x8000000000001000000010f00800000000000000080001ff,
    0x8000000000001000000010f00800000000000000200001ff,
    0x8000000000001000000010f00800000000000008000001ff,
    0x8000000000001000000010f00800000000000800000001ff,
    0x8000000000001000000010f00800000000001000000001ff,
    0x8000000000001000000010f00800000000008000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1104
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1104C (i : Fin 16) : ℕ :=
  (#[0x4000000000000000800010e00100100000001000000001ff,
          0x4000000000000000800010e00100100000008000000001ff,
          0x4000000000000000800010e00100100000100000000001ff,
          0x4000000000000000800010e00100100000800000000001ff,
          0x4000000000000000800010e00100100400000000000001ff,
          0x4000000000000000800010e00100100800000000000001ff,
          0x4000000000000000800010e00100101000000000000001ff,
          0x8000000000001000000010f00800000000000000000003ff,
          0x8000000000001000000010f00800000000000000000009ff,
          0x8000000000001000000010f00800000000000000001001ff,
          0x8000000000001000000010f00800000000000000080001ff,
          0x8000000000001000000010f00800000000000000200001ff,
          0x8000000000001000000010f00800000000000008000001ff,
          0x8000000000001000000010f00800000000000800000001ff,
          0x8000000000001000000010f00800000000001000000001ff,
          0x8000000000001000000010f00800000000008000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1104
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1104Code (i : Fin 16) : ℕ :=
  (#[2584, 2800, 3160, 3376, 4168, 4240, 4312, 70, 214, 862, 1366, 1510, 1942, 2518, 2590,
          2806] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1104L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1104Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1104R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1104Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1104Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1104.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1104Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1104.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1104
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1104C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1104L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1104R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1120
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1120 : List ℕ :=
  [0x8000000000001000000010f00800000000100000000001ff,
    0x8000000000001000000010f00800000000800000000001ff,
    0x8000000000001000000010f00800000400000000000001ff,
    0x8000000000001000000010f00800000800000000000001ff,
    0x8000000000001000000010f00800001000000000000001ff,
    0x10000000000000001001010e00000000000040400000001ff,
    0x10000000000000001002010e00000000000040000800001ff,
    0x10000000000000001004010e00000000000044000000001ff,
    0x10000000000000001008010e00000000000040000000401ff,
    0x10000000000000001010010e00000000200040000000001ff,
    0x10000000000000001100010e00000000000040000000081ff,
    0x10000000000000001400010e00000000000040040000001ff,
    0x10000000000000003000010e00000000000040020000001ff,
    0x10000000000000009000010e00000000000040000040001ff,
    0x10000000000000041000010e00000000000040000100001ff,
    0x10000000000000101000010e00000000000040200000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1120
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1120C (i : Fin 16) : ℕ :=
  (#[0x8000000000001000000010f00800000000100000000001ff,
          0x8000000000001000000010f00800000000800000000001ff,
          0x8000000000001000000010f00800000400000000000001ff,
          0x8000000000001000000010f00800000800000000000001ff,
          0x8000000000001000000010f00800001000000000000001ff,
          0x10000000000000001001010e00000000000040400000001ff,
          0x10000000000000001002010e00000000000040000800001ff,
          0x10000000000000001004010e00000000000044000000001ff,
          0x10000000000000001008010e00000000000040000000401ff,
          0x10000000000000001010010e00000000200040000000001ff,
          0x10000000000000001100010e00000000000040000000081ff,
          0x10000000000000001400010e00000000000040040000001ff,
          0x10000000000000003000010e00000000000040020000001ff,
          0x10000000000000009000010e00000000000040000040001ff,
          0x10000000000000041000010e00000000000040000100001ff,
          0x10000000000000101000010e00000000000040200000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1120
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1120Code (i : Fin 16) : ℕ :=
  (#[3166, 3382, 4174, 4246, 4318, 2417, 1625, 2705, 689, 3008, 473, 2129, 2057, 1265,
          1409, 2345] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1120L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1120Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1120R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1120Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1120Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1120.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1120Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1120.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1120
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1120C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1120L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1120R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1136
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1136 : List ℕ :=
  [0x10000000000000201000010e00000000004040000000001ff,
    0x10000000000000401000010e00000000020040000000001ff,
    0x10000000000000801000010e00000000000060000000001ff,
    0x10000000000002001000010e00000000000040100000001ff,
    0x20000000000000000040010e02000020000000000000003ff,
    0x20000000000000000040010e02000020000000000000009ff,
    0x20000000000000000040010e02000020000000000001001ff,
    0x20000000000000000040010e02000020000000000080001ff,
    0x20000000000000000040010e02000020000000000200001ff,
    0x20000000000000000040010e02000020000000008000001ff,
    0x20000000000000000040010e02000020000000800000001ff,
    0x20000000000000000040010e02000020000001000000001ff,
    0x20000000000000000040010e02000020000008000000001ff,
    0x20000000000000000040010e02000020000100000000001ff,
    0x20000000000000000040010e02000020000800000000001ff,
    0x20000000000000000040010e02000020400000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1136
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1136C (i : Fin 16) : ℕ :=
  (#[0x10000000000000201000010e00000000004040000000001ff,
          0x10000000000000401000010e00000000020040000000001ff,
          0x10000000000000801000010e00000000000060000000001ff,
          0x10000000000002001000010e00000000000040100000001ff,
          0x20000000000000000040010e02000020000000000000003ff,
          0x20000000000000000040010e02000020000000000000009ff,
          0x20000000000000000040010e02000020000000000001001ff,
          0x20000000000000000040010e02000020000000000080001ff,
          0x20000000000000000040010e02000020000000000200001ff,
          0x20000000000000000040010e02000020000000008000001ff,
          0x20000000000000000040010e02000020000000800000001ff,
          0x20000000000000000040010e02000020000001000000001ff,
          0x20000000000000000040010e02000020000008000000001ff,
          0x20000000000000000040010e02000020000100000000001ff,
          0x20000000000000000040010e02000020000800000000001ff,
          0x20000000000000000040010e02000020400000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 1136
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW1136Code (i : Fin 16) : ℕ :=
  (#[3001, 3004, 2921, 2273, 63, 207, 855, 1359, 1503, 1935, 2511, 2583, 2799, 3159, 3375,
          4167] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW1136L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW1136Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW1136R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW1136Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1136Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1136.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW1136Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW1136.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW1136
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW1136C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW1136L
    candidate27Grouped2130Genus1ColumnBasis2MergedW1136R (by decide +kernel)

end Freely290
