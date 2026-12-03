/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped2130Genus1ColumnBasis2

/-! # Candidate 27 grouped 2130 genus 1 column basis 2 merged windows 192

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 192
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW192 : List ℕ :=
  [0x2000010e00000000000000020080001ff, 0x2000010e00000000000000020200001ff,
    0x2000010e00000000000000028000001ff, 0x2000010e00000000000000820000001ff,
    0x2000010e00000000000001020000001ff, 0x2000010e00000000000008020000001ff,
    0x2000010e00000000000100020000001ff, 0x2000010e00000000000800020000001ff,
    0x2000010e00000000400000020000001ff, 0x2000010e00000000800000020000001ff,
    0x2000010e00000001000000020000001ff, 0x8000010e00000000000000000040003ff,
    0x8000010e00000000000000000040009ff, 0x8000010e00000000000000000041001ff,
    0x8000010e000000000000000000c0001ff, 0x8000010e00000000000000000240001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 192
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW192C (i : Fin 16) : ℕ :=
  (#[0x2000010e00000000000000020080001ff, 0x2000010e00000000000000020200001ff,
          0x2000010e00000000000000028000001ff, 0x2000010e00000000000000820000001ff,
          0x2000010e00000000000001020000001ff, 0x2000010e00000000000008020000001ff,
          0x2000010e00000000000100020000001ff, 0x2000010e00000000000800020000001ff,
          0x2000010e00000000400000020000001ff, 0x2000010e00000000800000020000001ff,
          0x2000010e00000001000000020000001ff, 0x8000010e00000000000000000040003ff,
          0x8000010e00000000000000000040009ff, 0x8000010e00000000000000000041001ff,
          0x8000010e000000000000000000c0001ff, 0x8000010e00000000000000000240001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 192
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW192Code (i : Fin 16) : ℕ :=
  (#[1324, 1468, 1900, 2050, 2051, 2054, 2059, 2062, 2073, 2074, 2075, 17, 161, 809, 1242,
          1244] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW192L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW192Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW192R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW192Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW192Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW192.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW192Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW192.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW192
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW192C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW192L
    candidate27Grouped2130Genus1ColumnBasis2MergedW192R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 208
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW208 : List ℕ :=
  [0x8000010e00000000000000008040001ff, 0x8000010e00000000000000800040001ff,
    0x8000010e00000000000001000040001ff, 0x8000010e00000000000008000040001ff,
    0x8000010e00000000000100000040001ff, 0x8000010e00000000000800000040001ff,
    0x8000010e00000000400000000040001ff, 0x8000010e00000000800000000040001ff,
    0x8000010e00000001000000000040001ff, 0x40000010e00000000000000000100003ff,
    0x40000010e00000000000000000100009ff, 0x40000010e00000000000000000101001ff,
    0x40000010e00000000000000000180001ff, 0x40000010e00000000000000000300001ff,
    0x40000010e00000000000000008100001ff, 0x40000010e00000000000000800100001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 208
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW208C (i : Fin 16) : ℕ :=
  (#[0x8000010e00000000000000008040001ff, 0x8000010e00000000000000800040001ff,
          0x8000010e00000000000001000040001ff, 0x8000010e00000000000008000040001ff,
          0x8000010e00000000000100000040001ff, 0x8000010e00000000000800000040001ff,
          0x8000010e00000000400000000040001ff, 0x8000010e00000000800000000040001ff,
          0x8000010e00000001000000000040001ff, 0x40000010e00000000000000000100003ff,
          0x40000010e00000000000000000100009ff, 0x40000010e00000000000000000101001ff,
          0x40000010e00000000000000000180001ff, 0x40000010e00000000000000000300001ff,
          0x40000010e00000000000000008100001ff, 0x40000010e00000000000000800100001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 208
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW208Code (i : Fin 16) : ℕ :=
  (#[1250, 1258, 1259, 1262, 1267, 1270, 1281, 1282, 1283, 19, 163, 811, 1315, 1388, 1394,
          1402] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW208L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW208Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW208R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW208Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW208Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW208.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW208Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW208.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW208
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW208C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW208L
    candidate27Grouped2130Genus1ColumnBasis2MergedW208R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 224
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW224 : List ℕ :=
  [0x40000010e00000000000001000100001ff, 0x40000010e00000000000008000100001ff,
    0x40000010e00000000000100000100001ff, 0x40000010e00000000000800000100001ff,
    0x40000010e00000000400000000100001ff, 0x40000010e00000000800000000100001ff,
    0x40000010e00000001000000000100001ff, 0x100000010e00000000000000200000003ff,
    0x100000010e00000000000000200000009ff, 0x100000010e00000000000000200001001ff,
    0x100000010e00000000000000200080001ff, 0x100000010e00000000000000200200001ff,
    0x100000010e00000000000000208000001ff, 0x100000010e00000000000000a00000001ff,
    0x100000010e00000000000001200000001ff, 0x100000010e00000000000008200000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 224
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW224C (i : Fin 16) : ℕ :=
  (#[0x40000010e00000000000001000100001ff, 0x40000010e00000000000008000100001ff,
          0x40000010e00000000000100000100001ff, 0x40000010e00000000000800000100001ff,
          0x40000010e00000000400000000100001ff, 0x40000010e00000000800000000100001ff,
          0x40000010e00000001000000000100001ff, 0x100000010e00000000000000200000003ff,
          0x100000010e00000000000000200000009ff, 0x100000010e00000000000000200001001ff,
          0x100000010e00000000000000200080001ff, 0x100000010e00000000000000200200001ff,
          0x100000010e00000000000000208000001ff, 0x100000010e00000000000000a00000001ff,
          0x100000010e00000000000001200000001ff, 0x100000010e00000000000008200000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 224
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW224Code (i : Fin 16) : ℕ :=
  (#[1403, 1406, 1411, 1414, 1425, 1426, 1427, 32, 176, 824, 1328, 1472, 1904, 2338, 2339,
          2342] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW224L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW224Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW224R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW224Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW224Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW224.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW224Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW224.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW224
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW224C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW224L
    candidate27Grouped2130Genus1ColumnBasis2MergedW224R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 240
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW240 : List ℕ :=
  [0x100000010e00000000000100200000001ff, 0x100000010e00000000000800200000001ff,
    0x100000010e00000000400000200000001ff, 0x100000010e00000000800000200000001ff,
    0x100000010e00000001000000200000001ff, 0x200000010e00000000004000000000003ff,
    0x200000010e00000000004000000000009ff, 0x200000010e00000000004000000001001ff,
    0x200000010e00000000004000000080001ff, 0x200000010e00000000004000000200001ff,
    0x200000010e00000000004000008000001ff, 0x200000010e00000000004000800000001ff,
    0x200000010e00000000004001000000001ff, 0x200000010e00000000004008000000001ff,
    0x200000010e00000000004100000000001ff, 0x200000010e00000000004800000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 240
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW240C (i : Fin 16) : ℕ :=
  (#[0x100000010e00000000000100200000001ff, 0x100000010e00000000000800200000001ff,
          0x100000010e00000000400000200000001ff, 0x100000010e00000000800000200000001ff,
          0x100000010e00000001000000200000001ff, 0x200000010e00000000004000000000003ff,
          0x200000010e00000000004000000000009ff, 0x200000010e00000000004000000001001ff,
          0x200000010e00000000004000000080001ff, 0x200000010e00000000004000000200001ff,
          0x200000010e00000000004000008000001ff, 0x200000010e00000000004000800000001ff,
          0x200000010e00000000004001000000001ff, 0x200000010e00000000004008000000001ff,
          0x200000010e00000000004100000000001ff, 0x200000010e00000000004800000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 240
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW240Code (i : Fin 16) : ℕ :=
  (#[2347, 2350, 2361, 2362, 2363, 49, 193, 841, 1345, 1489, 1921, 2497, 2569, 2785, 3145,
          3361] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW240L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW240Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW240R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW240Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW240Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW240.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW240Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW240.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW240
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW240C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW240L
    candidate27Grouped2130Genus1ColumnBasis2MergedW240R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 256
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW256 : List ℕ :=
  [0x200000010e00000000404000000000001ff, 0x200000010e00000000804000000000001ff,
    0x200000010e00000001004000000000001ff, 0x400000010e00000000020000000000003ff,
    0x400000010e00000000020000000000009ff, 0x400000010e00000000020000000001001ff,
    0x400000010e00000000020000000080001ff, 0x400000010e00000000020000000200001ff,
    0x400000010e00000000020000008000001ff, 0x400000010e00000000020000800000001ff,
    0x400000010e00000000020001000000001ff, 0x400000010e00000000020008000000001ff,
    0x400000010e00000000020100000000001ff, 0x400000010e00000000020800000000001ff,
    0x400000010e00000000420000000000001ff, 0x400000010e00000000820000000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 256
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW256C (i : Fin 16) : ℕ :=
  (#[0x200000010e00000000404000000000001ff, 0x200000010e00000000804000000000001ff,
          0x200000010e00000001004000000000001ff, 0x400000010e00000000020000000000003ff,
          0x400000010e00000000020000000000009ff, 0x400000010e00000000020000000001001ff,
          0x400000010e00000000020000000080001ff, 0x400000010e00000000020000000200001ff,
          0x400000010e00000000020000008000001ff, 0x400000010e00000000020000800000001ff,
          0x400000010e00000000020001000000001ff, 0x400000010e00000000020008000000001ff,
          0x400000010e00000000020100000000001ff, 0x400000010e00000000020800000000001ff,
          0x400000010e00000000420000000000001ff, 0x400000010e00000000820000000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 256
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW256Code (i : Fin 16) : ℕ :=
  (#[3585, 3586, 3587, 52, 196, 844, 1348, 1492, 1924, 2500, 2572, 2788, 3148, 3364, 3801,
          3802] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW256L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW256Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW256R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW256Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW256Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW256.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW256Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW256.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW256
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW256C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW256L
    candidate27Grouped2130Genus1ColumnBasis2MergedW256R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 272
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW272 : List ℕ :=
  [0x400000010e00000001020000000000001ff, 0x800000010e00000000000020000000003ff,
    0x800000010e00000000000020000000009ff, 0x800000010e00000000000020000001001ff,
    0x800000010e00000000000020000080001ff, 0x800000010e00000000000020000200001ff,
    0x800000010e00000000000020008000001ff, 0x800000010e00000000000020800000001ff,
    0x800000010e00000000000021000000001ff, 0x800000010e00000000000028000000001ff,
    0x800000010e00000000000120000000001ff, 0x800000010e00000000000820000000001ff,
    0x800000010e00000000400020000000001ff, 0x800000010e00000000800020000000001ff,
    0x800000010e00000001000020000000001ff, 0x2000000010e00000000000000100000003ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 272
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW272C (i : Fin 16) : ℕ :=
  (#[0x400000010e00000001020000000000001ff, 0x800000010e00000000000020000000003ff,
          0x800000010e00000000000020000000009ff, 0x800000010e00000000000020000001001ff,
          0x800000010e00000000000020000080001ff, 0x800000010e00000000000020000200001ff,
          0x800000010e00000000000020008000001ff, 0x800000010e00000000000020800000001ff,
          0x800000010e00000000000021000000001ff, 0x800000010e00000000000028000000001ff,
          0x800000010e00000000000120000000001ff, 0x800000010e00000000000820000000001ff,
          0x800000010e00000000400020000000001ff, 0x800000010e00000000800020000000001ff,
          0x800000010e00000001000020000000001ff, 0x2000000010e00000000000000100000003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 272
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW272Code (i : Fin 16) : ℕ :=
  (#[3803, 40, 184, 832, 1336, 1480, 1912, 2488, 2560, 2776, 2923, 2926, 2937, 2938, 2939,
          31] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW272L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW272Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW272R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW272Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW272Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW272.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW272Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW272.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW272
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW272C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW272L
    candidate27Grouped2130Genus1ColumnBasis2MergedW272R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 288
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW288 : List ℕ :=
  [0x2000000010e00000000000000100000009ff, 0x2000000010e00000000000000100001001ff,
    0x2000000010e00000000000000100080001ff, 0x2000000010e00000000000000100200001ff,
    0x2000000010e00000000000000108000001ff, 0x2000000010e00000000000000900000001ff,
    0x2000000010e00000000000001100000001ff, 0x2000000010e00000000000008100000001ff,
    0x2000000010e00000000000100100000001ff, 0x2000000010e00000000000800100000001ff,
    0x2000000010e00000000400000100000001ff, 0x2000000010e00000000800000100000001ff,
    0x2000000010e00000001000000100000001ff, 0x3010e00000000000000400800001ff,
    0x5010e00000000000004400000001ff, 0x6010e00000000000004000800001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 288
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW288C (i : Fin 16) : ℕ :=
  (#[0x2000000010e00000000000000100000009ff, 0x2000000010e00000000000000100001001ff,
          0x2000000010e00000000000000100080001ff, 0x2000000010e00000000000000100200001ff,
          0x2000000010e00000000000000108000001ff, 0x2000000010e00000000000000900000001ff,
          0x2000000010e00000000000001100000001ff, 0x2000000010e00000000000008100000001ff,
          0x2000000010e00000000000100100000001ff, 0x2000000010e00000000000800100000001ff,
          0x2000000010e00000000400000100000001ff, 0x2000000010e00000000800000100000001ff,
          0x2000000010e00000001000000100000001ff, 0x3010e00000000000000400800001ff,
          0x5010e00000000000004400000001ff, 0x6010e00000000000004000800001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 288
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW288Code (i : Fin 16) : ℕ :=
  (#[175, 823, 1327, 1471, 1903, 2266, 2267, 2270, 2275, 2278, 2289, 2290, 2291, 1617,
          2413, 1621] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW288L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW288Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW288R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW288Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW288Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW288.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW288Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW288.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW288
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW288C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW288L
    candidate27Grouped2130Genus1ColumnBasis2MergedW288R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 304
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW304 : List ℕ :=
  [0x9010e00000000000000400000401ff, 0xa010e00000000000000000800401ff,
    0xc010e00000000000004000000401ff, 0x11010e00000000200000400000001ff,
    0x12010e00000000200000000800001ff, 0x14010e00000000200004000000001ff,
    0x18010e00000000200000000000401ff, 0x101010e00000000000000400000081ff,
    0x102010e00000000000000000800081ff, 0x104010e00000000000004000000081ff,
    0x108010e00000000000000000000481ff, 0x110010e00000000200000000000081ff,
    0x401010e00000000000000440000001ff, 0x402010e00000000000000040800001ff,
    0x404010e00000000000004040000001ff, 0x408010e00000000000000040000401ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 304
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW304C (i : Fin 16) : ℕ :=
  (#[0x9010e00000000000000400000401ff, 0xa010e00000000000000000800401ff,
          0xc010e00000000000004000000401ff, 0x11010e00000000200000400000001ff,
          0x12010e00000000200000000800001ff, 0x14010e00000000200004000000001ff,
          0x18010e00000000200000000000401ff, 0x101010e00000000000000400000081ff,
          0x102010e00000000000000000800081ff, 0x104010e00000000000004000000081ff,
          0x108010e00000000000000000000481ff, 0x110010e00000000200000000000081ff,
          0x401010e00000000000000440000001ff, 0x402010e00000000000000040800001ff,
          0x404010e00000000000004040000001ff, 0x408010e00000000000000040000401ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 304
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW304Code (i : Fin 16) : ℕ :=
  (#[681, 670, 685, 2432, 1640, 2720, 704, 465, 454, 469, 441, 488, 2121, 1613, 2125,
          677] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW304L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW304Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW304R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW304Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW304Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW304.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW304Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW304.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW304
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW304C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW304L
    candidate27Grouped2130Genus1ColumnBasis2MergedW304R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 320
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW320 : List ℕ :=
  [0x410010e00000000200000040000001ff, 0x500010e00000000000000040000081ff,
    0x2001010e00000000000000420000001ff, 0x2002010e00000000000000020800001ff,
    0x2004010e00000000000004020000001ff, 0x2008010e00000000000000020000401ff,
    0x2010010e00000000200000020000001ff, 0x2100010e00000000000000020000081ff,
    0x2400010e00000000000000060000001ff, 0x8001010e00000000000000400040001ff,
    0x8002010e00000000000000000840001ff, 0x8004010e00000000000004000040001ff,
    0x8008010e00000000000000000040401ff, 0x8010010e00000000200000000040001ff,
    0x8100010e00000000000000000040081ff, 0x8400010e00000000000000040040001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 320
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW320C (i : Fin 16) : ℕ :=
  (#[0x410010e00000000200000040000001ff, 0x500010e00000000000000040000081ff,
          0x2001010e00000000000000420000001ff, 0x2002010e00000000000000020800001ff,
          0x2004010e00000000000004020000001ff, 0x2008010e00000000000000020000401ff,
          0x2010010e00000000200000020000001ff, 0x2100010e00000000000000020000081ff,
          0x2400010e00000000000000060000001ff, 0x8001010e00000000000000400040001ff,
          0x8002010e00000000000000000840001ff, 0x8004010e00000000000004000040001ff,
          0x8008010e00000000000000000040401ff, 0x8010010e00000000200000000040001ff,
          0x8100010e00000000000000000040081ff, 0x8400010e00000000000000040040001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 320
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW320Code (i : Fin 16) : ℕ :=
  (#[2144, 461, 2049, 1612, 2053, 676, 2072, 460, 2045, 1257, 1246, 1261, 665, 1280, 449,
          1253] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW320L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW320Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW320R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW320Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW320Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW320.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW320Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW320.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW320
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW320C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW320L
    candidate27Grouped2130Genus1ColumnBasis2MergedW320R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 336
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW336 : List ℕ :=
  [0xa000010e00000000000000020040001ff, 0x40001010e00000000000000400100001ff,
    0x40002010e00000000000000000900001ff, 0x40004010e00000000000004000100001ff,
    0x40008010e00000000000000000100401ff, 0x40010010e00000000200000000100001ff,
    0x40100010e00000000000000000100081ff, 0x40400010e00000000000000040100001ff,
    0x42000010e00000000000000020100001ff, 0x48000010e00000000000000000140001ff,
    0x100001010e00000000000000600000001ff, 0x100002010e00000000000000200800001ff,
    0x100004010e00000000000004200000001ff, 0x100008010e00000000000000200000401ff,
    0x100010010e00000000200000200000001ff, 0x100100010e00000000000000200000081ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 336
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW336C (i : Fin 16) : ℕ :=
  (#[0xa000010e00000000000000020040001ff, 0x40001010e00000000000000400100001ff,
          0x40002010e00000000000000000900001ff, 0x40004010e00000000000004000100001ff,
          0x40008010e00000000000000000100401ff, 0x40010010e00000000200000000100001ff,
          0x40100010e00000000000000000100081ff, 0x40400010e00000000000000040100001ff,
          0x42000010e00000000000000020100001ff, 0x48000010e00000000000000000140001ff,
          0x100001010e00000000000000600000001ff, 0x100002010e00000000000000200800001ff,
          0x100004010e00000000000004200000001ff, 0x100008010e00000000000000200000401ff,
          0x100010010e00000000200000200000001ff, 0x100100010e00000000000000200000081ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 336
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW336Code (i : Fin 16) : ℕ :=
  (#[1252, 1401, 1390, 1405, 667, 1424, 451, 1397, 1396, 1243, 2337, 1616, 2341, 680,
          2360, 464] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW336L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW336Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW336R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW336Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW336Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW336.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW336Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW336.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW336
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW336C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW336L
    candidate27Grouped2130Genus1ColumnBasis2MergedW336R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 352
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW352 : List ℕ :=
  [0x100400010e00000000000000240000001ff, 0x102000010e00000000000000220000001ff,
    0x108000010e00000000000000200040001ff, 0x140000010e00000000000000200100001ff,
    0x200001010e00000000004000400000001ff, 0x200002010e00000000004000000800001ff,
    0x200004010e00000000004004000000001ff, 0x200008010e00000000004000000000401ff,
    0x200010010e00000000204000000000001ff, 0x200100010e00000000004000000000081ff,
    0x200400010e00000000004000040000001ff, 0x202000010e00000000004000020000001ff,
    0x208000010e00000000004000000040001ff, 0x240000010e00000000004000000100001ff,
    0x300000010e00000000004000200000001ff, 0x400001010e00000000020000400000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 352
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW352C (i : Fin 16) : ℕ :=
  (#[0x100400010e00000000000000240000001ff, 0x102000010e00000000000000220000001ff,
          0x108000010e00000000000000200040001ff, 0x140000010e00000000000000200100001ff,
          0x200001010e00000000004000400000001ff, 0x200002010e00000000004000000800001ff,
          0x200004010e00000000004004000000001ff, 0x200008010e00000000004000000000401ff,
          0x200010010e00000000204000000000001ff, 0x200100010e00000000004000000000081ff,
          0x200400010e00000000004000040000001ff, 0x202000010e00000000004000020000001ff,
          0x208000010e00000000004000000040001ff, 0x240000010e00000000004000000100001ff,
          0x300000010e00000000004000200000001ff, 0x400001010e00000000020000400000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 352
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW352Code (i : Fin 16) : ℕ :=
  (#[2120, 2048, 1256, 1400, 2425, 1633, 2713, 697, 3584, 481, 2137, 2065, 1273, 1417,
          2353, 2428] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW352L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW352Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW352R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW352Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW352Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW352.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW352Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW352.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW352
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW352C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW352L
    candidate27Grouped2130Genus1ColumnBasis2MergedW352R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 368
in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW368 : List ℕ :=
  [0x400002010e00000000020000000800001ff, 0x400004010e00000000020004000000001ff,
    0x400008010e00000000020000000000401ff, 0x400010010e00000000220000000000001ff,
    0x400100010e00000000020000000000081ff, 0x400400010e00000000020000040000001ff,
    0x402000010e00000000020000020000001ff, 0x408000010e00000000020000000040001ff,
    0x440000010e00000000020000000100001ff, 0x500000010e00000000020000200000001ff,
    0x600000010e00000000024000000000001ff, 0x800001010e00000000000020400000001ff,
    0x800002010e00000000000020000800001ff, 0x800004010e00000000000024000000001ff,
    0x800008010e00000000000020000000401ff, 0x800010010e00000000200020000000001ff]
/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 368
c in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW368C (i : Fin 16) : ℕ :=
  (#[0x400002010e00000000020000000800001ff, 0x400004010e00000000020004000000001ff,
          0x400008010e00000000020000000000401ff, 0x400010010e00000000220000000000001ff,
          0x400100010e00000000020000000000081ff, 0x400400010e00000000020000040000001ff,
          0x402000010e00000000020000020000001ff, 0x408000010e00000000020000000040001ff,
          0x440000010e00000000020000000100001ff, 0x500000010e00000000020000200000001ff,
          0x600000010e00000000024000000000001ff, 0x800001010e00000000000020400000001ff,
          0x800002010e00000000000020000800001ff, 0x800004010e00000000000024000000001ff,
          0x800008010e00000000000020000000401ff, 0x800010010e00000000200020000000001ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 2130 genus 1 column basis 2 merged w 368
code in the genus calculation.
-/
def candidate27Grouped2130Genus1ColumnBasis2MergedW368Code (i : Fin 16) : ℕ :=
  (#[1636, 2716, 700, 3800, 484, 2140, 2068, 1276, 1420, 2356, 3580, 2416, 1624, 2704,
          688, 2936] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped2130Genus1ColumnBasis2MergedW368L (i : Fin 16) : Fin 72 :=
  ⟨(candidate27Grouped2130Genus1ColumnBasis2MergedW368Code i / 72) % 72,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped2130Genus1ColumnBasis2MergedW368R (i : Fin 16) : Fin 72 :=
  ⟨candidate27Grouped2130Genus1ColumnBasis2MergedW368Code i % 72,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW368Common :
    candidate27Grouped2130Genus1ColumnBasis2MergedW368.all
        (fun c ↦
          (candidate27Grouped2130Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped2130Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped2130Genus1ColumnBasis2MergedW368Enough :
    candidate27Grouped2130Genus1ColumnBasis2MergedW368.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped2130Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped2130Genus1ColumnBasis2MergedW368
    candidate27Grouped2130Genus1ColumnBasis2Cols
    candidate27Grouped2130Genus1ColumnBasis2MergedW368C
    candidate27Grouped2130Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped2130Genus1ColumnBasis2Coords
    candidate27Grouped2130Genus1ColumnBasis2MergedW368L
    candidate27Grouped2130Genus1ColumnBasis2MergedW368R (by decide +kernel)

end Freely290
