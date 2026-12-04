/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped4510Genus1ColumnBasis1

/-! # Candidate 27 grouped 4510 genus 1 column basis 1 merged windows 192

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 192
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW192 : List ℕ :=
  [0x2003e00000000040010fc000040200000081e20000200007fff,
    0x2003e00000000040010fc000040200000101e00800200007fff,
    0x2003e00000000040010fc000040200000201e00002200007fff,
    0x2003e00000000040010fc000040200000401e00000201007fff,
    0x2003e00000000040010fc000040200000801e00000204007fff,
    0x2003e00000000040010fc000040210000001e00000200017fff,
    0x2003e00000000040010fc000140200000001e00020200007fff,
    0x2003e00000002000100fc000000100100003e08000002007fff,
    0x2003e00000002000100fc000000100100005e0c000000007fff,
    0x2003e00000002000100fc000000100100009e08000000407fff,
    0x2003e00000002000100fc000000100100011e08008000007fff,
    0x2003e00000002000100fc000000100100021e09000000007fff,
    0x2003e00000002000100fc000000100100041e08000400007fff,
    0x2003e00000002000100fc000000100100081e28000000007fff,
    0x2003e00000002000100fc000000100100101e08800000007fff,
    0x2003e00000002000100fc000000100100201e08002000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 192
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW192C (i : Fin 16) : ℕ :=
  (#[0x2003e00000000040010fc000040200000081e20000200007fff,
          0x2003e00000000040010fc000040200000101e00800200007fff,
          0x2003e00000000040010fc000040200000201e00002200007fff,
          0x2003e00000000040010fc000040200000401e00000201007fff,
          0x2003e00000000040010fc000040200000801e00000204007fff,
          0x2003e00000000040010fc000040210000001e00000200017fff,
          0x2003e00000000040010fc000140200000001e00020200007fff,
          0x2003e00000002000100fc000000100100003e08000002007fff,
          0x2003e00000002000100fc000000100100005e0c000000007fff,
          0x2003e00000002000100fc000000100100009e08000000407fff,
          0x2003e00000002000100fc000000100100011e08008000007fff,
          0x2003e00000002000100fc000000100100021e09000000007fff,
          0x2003e00000002000100fc000000100100041e08000400007fff,
          0x2003e00000002000100fc000000100100081e28000000007fff,
          0x2003e00000002000100fc000000100100101e08800000007fff,
          0x2003e00000002000100fc000000100100201e08002000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 192
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW192Code (i : Fin 16) : ℕ :=
  (#[794, 788, 778, 396, 480, 60, 782, 456, 1506, 330, 1044, 1422, 834, 1550, 1380, 960] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW192L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW192Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW192R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW192Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW192Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW192.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW192Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW192.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW192
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW192C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW192L
    candidate27Grouped4510Genus1ColumnBasis1MergedW192R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 208
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW208 : List ℕ :=
  [0x2003e00000002000100fc000000100100401e08000001007fff,
    0x2003e00000002000100fc000000100100801e08000004007fff,
    0x2003e00000002000100fc000000110100001e08000000017fff,
    0x2003e00000002000100fc000100100100001e08020000007fff,
    0x2003e00000120000000fc000002000400003e00000042007fff,
    0x2003e00000120000000fc000002000400005e04000040007fff,
    0x2003e00000120000000fc000002000400009e00000040407fff,
    0x2003e00000120000000fc000002000400011e00008040007fff,
    0x2003e00000120000000fc000002000400021e01000040007fff,
    0x2003e00000120000000fc000002000400041e00000440007fff,
    0x2003e00000120000000fc000002000400081e20000040007fff,
    0x2003e00000120000000fc000002000400101e00800040007fff,
    0x2003e00000120000000fc000002000400201e00002040007fff,
    0x2003e00000120000000fc000002000400401e00000041007fff,
    0x2003e00000120000000fc000002000400801e00000044007fff,
    0x2003e00000120000000fc000002010400001e00000040017fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 208
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW208C (i : Fin 16) : ℕ :=
  (#[0x2003e00000002000100fc000000100100401e08000001007fff,
          0x2003e00000002000100fc000000100100801e08000004007fff,
          0x2003e00000002000100fc000000110100001e08000000017fff,
          0x2003e00000002000100fc000100100100001e08020000007fff,
          0x2003e00000120000000fc000002000400003e00000042007fff,
          0x2003e00000120000000fc000002000400005e04000040007fff,
          0x2003e00000120000000fc000002000400009e00000040407fff,
          0x2003e00000120000000fc000002000400011e00008040007fff,
          0x2003e00000120000000fc000002000400021e01000040007fff,
          0x2003e00000120000000fc000002000400041e00000440007fff,
          0x2003e00000120000000fc000002000400081e20000040007fff,
          0x2003e00000120000000fc000002000400101e00800040007fff,
          0x2003e00000120000000fc000002000400201e00002040007fff,
          0x2003e00000120000000fc000002000400401e00000041007fff,
          0x2003e00000120000000fc000002000400801e00000044007fff,
          0x2003e00000120000000fc000002010400001e00000040017fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 208
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW208Code (i : Fin 16) : ℕ :=
  (#[414, 498, 78, 1128, 435, 665, 309, 654, 663, 649, 668, 662, 652, 393, 477, 57] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW208L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW208Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW208R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW208Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW208Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW208.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW208Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW208.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW208
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW208C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW208L
    candidate27Grouped4510Genus1ColumnBasis1MergedW208R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 224
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW224 : List ℕ :=
  [0x2003e00000120000000fc000102000400001e00020040007fff,
    0x200be00000040000004fc402000000000001e00040000207fff,
    0x2013e00000000200000fc000000000044003e00000002087fff,
    0x2013e00000000200000fc000000000044005e04000000087fff,
    0x2013e00000000200000fc000000000044009e00000000487fff,
    0x2013e00000000200000fc000000000044011e00008000087fff,
    0x2013e00000000200000fc000000000044021e01000000087fff,
    0x2013e00000000200000fc000000000044041e00000400087fff,
    0x2013e00000000200000fc000000000044081e20000000087fff,
    0x2013e00000000200000fc000000000044101e00800000087fff,
    0x2013e00000000200000fc000000000044201e00002000087fff,
    0x2013e00000000200000fc000000000044401e00000001087fff,
    0x2013e00000000200000fc000000000044801e00000004087fff,
    0x2013e00000000200000fc000000010044001e00000000097fff,
    0x2013e00000000200000fc000100000044001e00020000087fff,
    0x2043e00000000000041fc200000000010001e00000800807fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 224
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW224C (i : Fin 16) : ℕ :=
  (#[0x2003e00000120000000fc000102000400001e00020040007fff,
          0x200be00000040000004fc402000000000001e00040000207fff,
          0x2013e00000000200000fc000000000044003e00000002087fff,
          0x2013e00000000200000fc000000000044005e04000000087fff,
          0x2013e00000000200000fc000000000044009e00000000487fff,
          0x2013e00000000200000fc000000000044011e00008000087fff,
          0x2013e00000000200000fc000000000044021e01000000087fff,
          0x2013e00000000200000fc000000000044041e00000400087fff,
          0x2013e00000000200000fc000000000044081e20000000087fff,
          0x2013e00000000200000fc000000000044101e00800000087fff,
          0x2013e00000000200000fc000000000044201e00002000087fff,
          0x2013e00000000200000fc000000000044401e00000001087fff,
          0x2013e00000000200000fc000000000044801e00000004087fff,
          0x2013e00000000200000fc000000010044001e00000000097fff,
          0x2013e00000000200000fc000100000044001e00020000087fff,
          0x2043e00000000000041fc200000000010001e00000800807fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 224
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW224Code (i : Fin 16) : ℕ :=
  (#[656, 279, 178, 203, 175, 192, 201, 187, 206, 200, 190, 177, 179, 46, 194, 356] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW224L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW224Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW224R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW224Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW224Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW224.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW224Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW224.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW224
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW224C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW224L
    candidate27Grouped4510Genus1ColumnBasis1MergedW224R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 240
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW240 : List ℕ :=
  [0x2043e00000000000042fc201000000000001e00000000827fff,
    0x2043e00000000080040fc200080000000001e00001000807fff,
    0x2043e00000001000040fc220000000000001e00080000807fff,
    0x2083e00000000400000fc000001008000003e00400002007fff,
    0x2083e00000000400000fc000001008000005e04400000007fff,
    0x2083e00000000400000fc000001008000009e00400000407fff,
    0x2083e00000000400000fc000001008000011e00408000007fff,
    0x2083e00000000400000fc000001008000021e01400000007fff,
    0x2083e00000000400000fc000001008000041e00400400007fff,
    0x2083e00000000400000fc000001008000081e20400000007fff,
    0x2083e00000000400000fc000001008000101e00c00000007fff,
    0x2083e00000000400000fc000001008000201e00402000007fff,
    0x2083e00000000400000fc000001008000401e00400001007fff,
    0x2083e00000000400000fc000001008000801e00400004007fff,
    0x2083e00000000400000fc000001018000001e00400000017fff,
    0x2083e00000000400000fc000101008000001e00420000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 240
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW240C (i : Fin 16) : ℕ :=
  (#[0x2043e00000000000042fc201000000000001e00000000827fff,
          0x2043e00000000080040fc200080000000001e00001000807fff,
          0x2043e00000001000040fc220000000000001e00080000807fff,
          0x2083e00000000400000fc000001008000003e00400002007fff,
          0x2083e00000000400000fc000001008000005e04400000007fff,
          0x2083e00000000400000fc000001008000009e00400000407fff,
          0x2083e00000000400000fc000001008000011e00408000007fff,
          0x2083e00000000400000fc000001008000021e01400000007fff,
          0x2083e00000000400000fc000001008000041e00400400007fff,
          0x2083e00000000400000fc000001008000081e20400000007fff,
          0x2083e00000000400000fc000001008000101e00c00000007fff,
          0x2083e00000000400000fc000001008000201e00402000007fff,
          0x2083e00000000400000fc000001008000401e00400001007fff,
          0x2083e00000000400000fc000001008000801e00400004007fff,
          0x2083e00000000400000fc000001018000001e00400000017fff,
          0x2083e00000000400000fc000101008000001e00420000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 240
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW240Code (i : Fin 16) : ℕ :=
  (#[92, 357, 364, 451, 1337, 325, 1039, 1335, 829, 1340, 1334, 955, 409, 493, 73, 1123] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW240L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW240Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW240R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW240Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW240Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW240.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW240Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW240.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW240
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW240C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW240L
    candidate27Grouped4510Genus1ColumnBasis1MergedW240R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 256
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW256 : List ℕ :=
  [0x2203e00000084000000fc008000004000001e80000000207fff,
    0x42007e01000008000000fc040000000000001e00000008207fff,
    0x82003e20001000000008fc000000000002001e00000000307fff,
    0x8402003e00000000000400fc000220000000001e00000000247fff,
    0x800002003e00400000000001fc000800000010001e02000800007fff,
    0x800002003e00400000000002fc001800000000001e02000000027fff,
    0x800002003e00400000080000fc000880000000001e02001000007fff,
    0x800002003e00400001000000fc020800000000001e02080000007fff,
    0x2003e00000000040011fc000040200010001e00000a00007fff,
    0x2003e00000000040012fc001040200000001e00000200027fff,
    0x2003e000000000c0010fc0000c0200000001e00001200007fff,
    0x2003e00000001040010fc020040200000001e00080200007fff,
    0x2003e00000002000101fc000000100110001e08000800007fff,
    0x2003e00000002000102fc001000100100001e08000000027fff,
    0x2003e00000002080100fc000080100100001e08001000007fff,
    0x2003e00000003000100fc020000100100001e08080000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 256
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW256C (i : Fin 16) : ℕ :=
  (#[0x2203e00000084000000fc008000004000001e80000000207fff,
          0x42007e01000008000000fc040000000000001e00000008207fff,
          0x82003e20001000000008fc000000000002001e00000000307fff,
          0x8402003e00000000000400fc000220000000001e00000000247fff,
          0x800002003e00400000000001fc000800000010001e02000800007fff,
          0x800002003e00400000000002fc001800000000001e02000000027fff,
          0x800002003e00400000080000fc000880000000001e02001000007fff,
          0x800002003e00400001000000fc020800000000001e02080000007fff,
          0x2003e00000000040011fc000040200010001e00000a00007fff,
          0x2003e00000000040012fc001040200000001e00000200027fff,
          0x2003e000000000c0010fc0000c0200000001e00001200007fff,
          0x2003e00000001040010fc020040200000001e00080200007fff,
          0x2003e00000002000101fc000000100110001e08000800007fff,
          0x2003e00000002000102fc001000100100001e08000000027fff,
          0x2003e00000002080100fc000080100100001e08001000007fff,
          0x2003e00000003000100fc020000100100001e08080000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 256
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW256Code (i : Fin 16) : ℕ :=
  (#[292, 264, 216, 132, 874, 118, 916, 1210, 776, 102, 777, 784, 876, 120, 918, 1212] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW256L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW256Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW256R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW256Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW256Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW256.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW256Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW256.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW256
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW256C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW256L
    candidate27Grouped4510Genus1ColumnBasis1MergedW256R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 272
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW272 : List ℕ :=
  [0x2003e00000120000001fc000002000410001e00000840007fff,
    0x2003e00000120000002fc001002000400001e00000040027fff,
    0x2003e00000120080000fc000082000400001e00001040007fff,
    0x2003e00000121000000fc020002000400001e00080040007fff,
    0x200be00000040000004fc402000000000003e00040002007fff,
    0x200be00000040000004fc402000000000005e04040000007fff,
    0x200be00000040000004fc402000000000009e00040000407fff,
    0x200be00000040000004fc402000000000011e00048000007fff,
    0x200be00000040000004fc402000000000021e01040000007fff,
    0x200be00000040000004fc402000000000041e00040400007fff,
    0x200be00000040000004fc402000000000081e20040000007fff,
    0x200be00000040000004fc402000000000101e00840000007fff,
    0x200be00000040000004fc402000000000201e00042000007fff,
    0x200be00000040000004fc402000000000401e00040001007fff,
    0x200be00000040000004fc402000000000801e00040004007fff,
    0x200be00000040000004fc402000010000001e00040000017fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 272
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW272C (i : Fin 16) : ℕ :=
  (#[0x2003e00000120000001fc000002000410001e00000840007fff,
          0x2003e00000120000002fc001002000400001e00000040027fff,
          0x2003e00000120080000fc000082000400001e00001040007fff,
          0x2003e00000121000000fc020002000400001e00080040007fff,
          0x200be00000040000004fc402000000000003e00040002007fff,
          0x200be00000040000004fc402000000000005e04040000007fff,
          0x200be00000040000004fc402000000000009e00040000407fff,
          0x200be00000040000004fc402000000000011e00048000007fff,
          0x200be00000040000004fc402000000000021e01040000007fff,
          0x200be00000040000004fc402000000000041e00040400007fff,
          0x200be00000040000004fc402000000000081e20040000007fff,
          0x200be00000040000004fc402000000000101e00840000007fff,
          0x200be00000040000004fc402000000000201e00042000007fff,
          0x200be00000040000004fc402000000000401e00040001007fff,
          0x200be00000040000004fc402000000000801e00040004007fff,
          0x200be00000040000004fc402000010000001e00040000017fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 272
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW272Code (i : Fin 16) : ℕ :=
  (#[650, 99, 651, 658, 447, 1169, 321, 1035, 1167, 825, 1172, 1166, 951, 405, 489, 69] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW272L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW272Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW272R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW272Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW272Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW272.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW272Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW272.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW272
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW272C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW272L
    candidate27Grouped4510Genus1ColumnBasis1MergedW272R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 288
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW288 : List ℕ :=
  [0x200be00000040000004fc402100000000001e00060000007fff,
    0x2013e00000000200001fc000000000054001e00000800087fff,
    0x2013e00000000200002fc001000000044001e000000000a7fff,
    0x2013e00000000280000fc000080000044001e00001000087fff,
    0x2013e00000001200000fc020000000044001e00080000087fff,
    0x2023e00030000000800fc100000080000001e00000020207fff,
    0x2083e00000000400001fc000001008010001e00400800007fff,
    0x2083e00000000400002fc001001008000001e00400000027fff,
    0x2083e00000000480000fc000081008000001e00401000007fff,
    0x2083e00000001400000fc020001008000001e00480000007fff,
    0x2203e00000084000000fc008000004000003e80000002007fff,
    0x2203e00000084000000fc008000004000005e84000000007fff,
    0x2203e00000084000000fc008000004000009e80000000407fff,
    0x2203e00000084000000fc008000004000011e80008000007fff,
    0x2203e00000084000000fc008000004000021e81000000007fff,
    0x2203e00000084000000fc008000004000041e80000400007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 288
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW288C (i : Fin 16) : ℕ :=
  (#[0x200be00000040000004fc402100000000001e00060000007fff,
          0x2013e00000000200001fc000000000054001e00000800087fff,
          0x2013e00000000200002fc001000000044001e000000000a7fff,
          0x2013e00000000280000fc000080000044001e00001000087fff,
          0x2013e00000001200000fc020000000044001e00080000087fff,
          0x2023e00030000000800fc100000080000001e00000020207fff,
          0x2083e00000000400001fc000001008010001e00400800007fff,
          0x2083e00000000400002fc001001008000001e00400000027fff,
          0x2083e00000000480000fc000081008000001e00401000007fff,
          0x2083e00000001400000fc020001008000001e00480000007fff,
          0x2203e00000084000000fc008000004000003e80000002007fff,
          0x2203e00000084000000fc008000004000005e84000000007fff,
          0x2203e00000084000000fc008000004000009e80000000407fff,
          0x2203e00000084000000fc008000004000011e80008000007fff,
          0x2203e00000084000000fc008000004000021e81000000007fff,
          0x2203e00000084000000fc008000004000041e80000400007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 288
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW288Code (i : Fin 16) : ℕ :=
  (#[1119, 188, 88, 189, 196, 266, 871, 115, 913, 1207, 460, 1510, 334, 1048, 1426, 838] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW288L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW288Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW288R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW288Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW288Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW288.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW288Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW288.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW288
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW288C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW288L
    candidate27Grouped4510Genus1ColumnBasis1MergedW288R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 304
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW304 : List ℕ :=
  [0x2203e00000084000000fc008000004000081ea0000000007fff,
    0x2203e00000084000000fc008000004000101e80800000007fff,
    0x2203e00000084000000fc008000004000201e80002000007fff,
    0x2203e00000084000000fc008000004000401e80000001007fff,
    0x2203e00000084000000fc008000004000801e80000004007fff,
    0x2203e00000084000000fc008000014000001e80000000017fff,
    0x2203e00000084000000fc008100004000001e80020000007fff,
    0xa003e10008000001000fc010008000000001e00000080207fff,
    0x42007e01000008000000fc040000000000003e0000000a007fff,
    0x42007e01000008000000fc040000000000005e04000008007fff,
    0x42007e01000008000000fc040000000000009e00000008407fff,
    0x42007e01000008000000fc040000000000011e00008008007fff,
    0x42007e01000008000000fc040000000000021e01000008007fff,
    0x42007e01000008000000fc040000000000041e00000408007fff,
    0x42007e01000008000000fc040000000000081e20000008007fff,
    0x42007e01000008000000fc040000000000101e00800008007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 304
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW304C (i : Fin 16) : ℕ :=
  (#[0x2203e00000084000000fc008000004000081ea0000000007fff,
          0x2203e00000084000000fc008000004000101e80800000007fff,
          0x2203e00000084000000fc008000004000201e80002000007fff,
          0x2203e00000084000000fc008000004000401e80000001007fff,
          0x2203e00000084000000fc008000004000801e80000004007fff,
          0x2203e00000084000000fc008000014000001e80000000017fff,
          0x2203e00000084000000fc008100004000001e80020000007fff,
          0xa003e10008000001000fc010008000000001e00000080207fff,
          0x42007e01000008000000fc040000000000003e0000000a007fff,
          0x42007e01000008000000fc040000000000005e04000008007fff,
          0x42007e01000008000000fc040000000000009e00000008407fff,
          0x42007e01000008000000fc040000000000011e00008008007fff,
          0x42007e01000008000000fc040000000000021e01000008007fff,
          0x42007e01000008000000fc040000000000041e00000408007fff,
          0x42007e01000008000000fc040000000000081e20000008007fff,
          0x42007e01000008000000fc040000000000101e00800008007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 304
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW304Code (i : Fin 16) : ℕ :=
  (#[1636, 1384, 964, 418, 502, 82, 1132, 268, 432, 539, 306, 528, 537, 523, 542, 536] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW304L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW304Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW304R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW304Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW304Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW304.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW304Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW304.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW304
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW304C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW304L
    candidate27Grouped4510Genus1ColumnBasis1MergedW304R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 320
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW320 : List ℕ :=
  [0x42007e01000008000000fc040000000000201e00002008007fff,
    0x42007e01000008000000fc040000000000401e00000009007fff,
    0x42007e01000008000000fc040000000000801e0000000c007fff,
    0x42007e01000008000000fc040000010000001e00000008017fff,
    0x42007e01000008000000fc040100000000001e00020008007fff,
    0x82003e20001000000008fc000000000002003e00000002107fff,
    0x82003e20001000000008fc000000000002005e04000000107fff,
    0x82003e20001000000008fc000000000002009e00000000507fff,
    0x82003e20001000000008fc000000000002011e00008000107fff,
    0x82003e20001000000008fc000000000002021e01000000107fff,
    0x82003e20001000000008fc000000000002041e00000400107fff,
    0x82003e20001000000008fc000000000002081e20000000107fff,
    0x82003e20001000000008fc000000000002101e00800000107fff,
    0x82003e20001000000008fc000000000002201e00002000107fff,
    0x82003e20001000000008fc000000000002401e00000001107fff,
    0x82003e20001000000008fc000000000002801e00000004107fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 320
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW320C (i : Fin 16) : ℕ :=
  (#[0x42007e01000008000000fc040000000000201e00002008007fff,
          0x42007e01000008000000fc040000000000401e00000009007fff,
          0x42007e01000008000000fc040000000000801e0000000c007fff,
          0x42007e01000008000000fc040000010000001e00000008017fff,
          0x42007e01000008000000fc040100000000001e00020008007fff,
          0x82003e20001000000008fc000000000002003e00000002107fff,
          0x82003e20001000000008fc000000000002005e04000000107fff,
          0x82003e20001000000008fc000000000002009e00000000507fff,
          0x82003e20001000000008fc000000000002011e00008000107fff,
          0x82003e20001000000008fc000000000002021e01000000107fff,
          0x82003e20001000000008fc000000000002041e00000400107fff,
          0x82003e20001000000008fc000000000002081e20000000107fff,
          0x82003e20001000000008fc000000000002101e00800000107fff,
          0x82003e20001000000008fc000000000002201e00002000107fff,
          0x82003e20001000000008fc000000000002401e00000001107fff,
          0x82003e20001000000008fc000000000002801e00000004107fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 320
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW320Code (i : Fin 16) : ℕ :=
  (#[526, 390, 474, 54, 530, 220, 245, 217, 234, 243, 229, 248, 242, 232, 219, 221] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW320L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW320Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW320R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW320Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW320Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW320.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW320Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW320.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW320
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW320C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW320L
    candidate27Grouped4510Genus1ColumnBasis1MergedW320R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 336
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW336 : List ℕ :=
  [0x82003e20001000000008fc000000010002001e00000000117fff,
    0x82003e20001000000008fc000100000002001e00020000107fff,
    0x2002003e02000800000200fc000000400020001e00000010207fff,
    0x4203003e00000000020000fe000000002000001e10000000207fff,
    0x8402003e00000000000400fc000220000000003e00000002047fff,
    0x8402003e00000000000400fc000220000000005e04000000047fff,
    0x8402003e00000000000400fc000220000000009e00000000447fff,
    0x8402003e00000000000400fc000220000000011e00008000047fff,
    0x8402003e00000000000400fc000220000000021e01000000047fff,
    0x8402003e00000000000400fc000220000000041e00000400047fff,
    0x8402003e00000000000400fc000220000000081e20000000047fff,
    0x8402003e00000000000400fc000220000000101e00800000047fff,
    0x8402003e00000000000400fc000220000000201e00002000047fff,
    0x8402003e00000000000400fc000220000000401e00000001047fff,
    0x8402003e00000000000400fc000220000000801e00000004047fff,
    0x8402003e00000000000400fc000220010000001e00000000057fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 336
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW336C (i : Fin 16) : ℕ :=
  (#[0x82003e20001000000008fc000000010002001e00000000117fff,
          0x82003e20001000000008fc000100000002001e00020000107fff,
          0x2002003e02000800000200fc000000400020001e00000010207fff,
          0x4203003e00000000020000fe000000002000001e10000000207fff,
          0x8402003e00000000000400fc000220000000003e00000002047fff,
          0x8402003e00000000000400fc000220000000005e04000000047fff,
          0x8402003e00000000000400fc000220000000009e00000000447fff,
          0x8402003e00000000000400fc000220000000011e00008000047fff,
          0x8402003e00000000000400fc000220000000021e01000000047fff,
          0x8402003e00000000000400fc000220000000041e00000400047fff,
          0x8402003e00000000000400fc000220000000081e20000000047fff,
          0x8402003e00000000000400fc000220000000101e00800000047fff,
          0x8402003e00000000000400fc000220000000201e00002000047fff,
          0x8402003e00000000000400fc000220000000401e00000001047fff,
          0x8402003e00000000000400fc000220000000801e00000004047fff,
          0x8402003e00000000000400fc000220010000001e00000000057fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 336
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW336Code (i : Fin 16) : ℕ :=
  (#[47, 236, 265, 289, 136, 161, 133, 150, 159, 145, 164, 158, 148, 135, 137, 45] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW336L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW336Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW336R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW336Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW336Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW336.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW336Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW336.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW336
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW336C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW336L
    candidate27Grouped4510Genus1ColumnBasis1MergedW336R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 352
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW352 : List ℕ :=
  [0x8402003e00000000000400fc000320000000001e00020000047fff,
    0x800002043e00400000000040fc200800000000001e02000000807fff,
    0x1000002103e00200000008000fc000410000000001e0000000020ffff,
    0x200be00000040000005fc402000000010001e00040800007fff,
    0x200be00000040000006fc403000000000001e00040000027fff,
    0x200be00000040080004fc402080000000001e00041000007fff,
    0x200be00000041000004fc422000000000001e000c0000007fff,
    0x2023e00030000000800fc100000080000003e00000022007fff,
    0x2023e00030000000800fc100000080000005e04000020007fff,
    0x2023e00030000000800fc100000080000009e00000020407fff,
    0x2023e00030000000800fc100000080000011e00008020007fff,
    0x2023e00030000000800fc100000080000021e01000020007fff,
    0x2023e00030000000800fc100000080000041e00000420007fff,
    0x2023e00030000000800fc100000080000081e20000020007fff,
    0x2023e00030000000800fc100000080000101e00800020007fff,
    0x2023e00030000000800fc100000080000201e00002020007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 352
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW352C (i : Fin 16) : ℕ :=
  (#[0x8402003e00000000000400fc000320000000001e00020000047fff,
          0x800002043e00400000000040fc200800000000001e02000000807fff,
          0x1000002103e00200000008000fc000410000000001e0000000020ffff,
          0x200be00000040000005fc402000000010001e00040800007fff,
          0x200be00000040000006fc403000000000001e00040000027fff,
          0x200be00000040080004fc402080000000001e00041000007fff,
          0x200be00000041000004fc422000000000001e000c0000007fff,
          0x2023e00030000000800fc100000080000003e00000022007fff,
          0x2023e00030000000800fc100000080000005e04000020007fff,
          0x2023e00030000000800fc100000080000009e00000020407fff,
          0x2023e00030000000800fc100000080000011e00008020007fff,
          0x2023e00030000000800fc100000080000021e01000020007fff,
          0x2023e00030000000800fc100000080000041e00000420007fff,
          0x2023e00030000000800fc100000080000081e20000020007fff,
          0x2023e00030000000800fc100000080000101e00800020007fff,
          0x2023e00030000000800fc100000080000201e00002020007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 352
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW352Code (i : Fin 16) : ℕ :=
  (#[152, 370, 6, 867, 111, 909, 1162, 434, 623, 308, 612, 621, 607, 626, 620, 610] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW352L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW352Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW352R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW352Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW352Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW352.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW352Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW352.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW352
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW352C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW352L
    candidate27Grouped4510Genus1ColumnBasis1MergedW352R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 368
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW368 : List ℕ :=
  [0x2023e00030000000800fc100000080000401e00000021007fff,
    0x2023e00030000000800fc100000080000801e00000024007fff,
    0x2023e00030000000800fc100000090000001e00000020017fff,
    0x2023e00030000000800fc100100080000001e00020020007fff,
    0x2043e00000000040050fc200040200000001e00000200807fff,
    0x2043e00000002000140fc200000100100001e08000000807fff,
    0x2043e00000120000040fc200002000400001e00000040807fff,
    0x2053e00000000200040fc200000000044001e00000000887fff,
    0x20c3e00000000400040fc200001008000001e00400000807fff,
    0x2203e00000084000001fc008000004010001e80000800007fff,
    0x2203e00000084000002fc009000004000001e80000000027fff,
    0x2203e00000084080000fc008080004000001e80001000007fff,
    0x2203e00000085000000fc028000004000001e80080000007fff,
    0xa003e10008000001000fc010008000000003e00000082007fff,
    0xa003e10008000001000fc010008000000005e04000080007fff,
    0xa003e10008000001000fc010008000000009e00000080407fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 368
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW368C (i : Fin 16) : ℕ :=
  (#[0x2023e00030000000800fc100000080000401e00000021007fff,
          0x2023e00030000000800fc100000080000801e00000024007fff,
          0x2023e00030000000800fc100000090000001e00000020017fff,
          0x2023e00030000000800fc100100080000001e00020020007fff,
          0x2043e00000000040050fc200040200000001e00000200807fff,
          0x2043e00000002000140fc200000100100001e08000000807fff,
          0x2043e00000120000040fc200002000400001e00000040807fff,
          0x2053e00000000200040fc200000000044001e00000000887fff,
          0x20c3e00000000400040fc200001008000001e00400000807fff,
          0x2203e00000084000001fc008000004010001e80000800007fff,
          0x2203e00000084000002fc009000004000001e80000000027fff,
          0x2203e00000084080000fc008080004000001e80001000007fff,
          0x2203e00000085000000fc028000004000001e80080000007fff,
          0xa003e10008000001000fc010008000000003e00000082007fff,
          0xa003e10008000001000fc010008000000005e04000080007fff,
          0xa003e10008000001000fc010008000000009e00000080407fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 368
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW368Code (i : Fin 16) : ℕ :=
  (#[392, 476, 56, 614, 354, 372, 351, 176, 367, 880, 124, 922, 1216, 436, 707, 310] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW368L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW368Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW368R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW368Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW368Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW368.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW368Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW368.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW368
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW368C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW368L
    candidate27Grouped4510Genus1ColumnBasis1MergedW368R (by decide +kernel)

end Freely290
