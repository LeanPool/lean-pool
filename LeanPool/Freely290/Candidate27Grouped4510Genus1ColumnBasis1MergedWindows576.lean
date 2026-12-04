/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped4510Genus1ColumnBasis1

/-! # Candidate 27 grouped 4510 genus 1 column basis 1 merged windows 576

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 576
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW576 : List ℕ :=
  [0x42007e01000128000000fc040002000400001e00000048007fff,
    0x42017e01000008200000fc040000000044001e00000008087fff,
    0x42087e01000008400000fc040001008000001e00400008007fff,
    0x82003e20001000040018fc000040200002001e00000200107fff,
    0x82003e20001002000108fc000000100102001e08000000107fff,
    0x82003e20001120000008fc000002000402001e00000040107fff,
    0x82013e20001000200008fc000000000046001e00000000187fff,
    0x82083e20001000400008fc000001008002001e00400000107fff,
    0x822003e00100010010001fc800000000018001e40000800007fff,
    0x822003e00100010010002fc801000000008001e40000000027fff,
    0x822003e00100010090000fc800080000008001e40001000007fff,
    0x822003e00100011010000fc820000000008001e40080000007fff,
    0x2002043e02000800000240fc200000400020001e00000010807fff,
    0x4203043e00000000020040fe200000002000001e10000000807fff,
    0x8402003e00000000040410fc000260200000001e00000200047fff,
    0x8402003e00000002000500fc000220100100001e08000000047fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 576
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW576C (i : Fin 16) : ℕ :=
  (#[0x42007e01000128000000fc040002000400001e00000048007fff,
          0x42017e01000008200000fc040000000044001e00000008087fff,
          0x42087e01000008400000fc040001008000001e00400008007fff,
          0x82003e20001000040018fc000040200002001e00000200107fff,
          0x82003e20001002000108fc000000100102001e08000000107fff,
          0x82003e20001120000008fc000002000402001e00000040107fff,
          0x82013e20001000200008fc000000000046001e00000000187fff,
          0x82083e20001000400008fc000001008002001e00400000107fff,
          0x822003e00100010010001fc800000000018001e40000800007fff,
          0x822003e00100010010002fc801000000008001e40000000027fff,
          0x822003e00100010090000fc800080000008001e40001000007fff,
          0x822003e00100011010000fc820000000008001e40080000007fff,
          0x2002043e02000800000240fc200000400020001e00000010807fff,
          0x4203043e00000000020040fe200000002000001e10000000807fff,
          0x8402003e00000000040410fc000260200000001e00000200047fff,
          0x8402003e00000002000500fc000220100100001e08000000047fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 576
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW576Code (i : Fin 16) : ℕ :=
  (#[519, 180, 535, 228, 246, 225, 173, 241, 879, 123, 921, 1215, 349, 373, 144, 162] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW576L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW576Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW576R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW576Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW576Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW576.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW576Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW576.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW576
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW576C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW576L
    candidate27Grouped4510Genus1ColumnBasis1MergedW576R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 592
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW592 : List ℕ :=
  [0x8402003e00000120000400fc000222000400001e00000040047fff,
    0x8402013e00000000200400fc000220000044001e000000000c7fff,
    0x8402083e00000000400400fc000221008000001e00400000047fff,
    0x10102803e00000000800021fc004000001010001e00100800007fff,
    0x10102803e00000000800022fc005000001000001e00100000027fff,
    0x10102803e00000000880020fc004080001000001e00101000007fff,
    0x10102803e00000001800020fc024000001000001e00180000007fff,
    0x21002003e04080000004001fc000004000810001e00200800007fff,
    0x21002003e04080000004002fc001004000800001e00200000027fff,
    0x21002003e04080000084000fc000084000800001e00201000007fff,
    0x21002003e04080001004000fc020004000800001e00280000007fff,
    0x140002003e80000200000081fc080000020010001f00000800007fff,
    0x140002003e80000200000082fc081000020000001f00000000027fff,
    0x140002003e80000200080080fc080080020000001f00001000007fff,
    0x140002003e80000201000080fc0a0000020000001f00080000007fff,
    0x200012003f00004000100001fc000000040011001e00000900007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 592
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW592C (i : Fin 16) : ℕ :=
  (#[0x8402003e00000120000400fc000222000400001e00000040047fff,
          0x8402013e00000000200400fc000220000044001e000000000c7fff,
          0x8402083e00000000400400fc000221008000001e00400000047fff,
          0x10102803e00000000800021fc004000001010001e00100800007fff,
          0x10102803e00000000800022fc005000001000001e00100000027fff,
          0x10102803e00000000880020fc004080001000001e00101000007fff,
          0x10102803e00000001800020fc024000001000001e00180000007fff,
          0x21002003e04080000004001fc000004000810001e00200800007fff,
          0x21002003e04080000004002fc001004000800001e00200000027fff,
          0x21002003e04080000084000fc000084000800001e00201000007fff,
          0x21002003e04080001004000fc020004000800001e00280000007fff,
          0x140002003e80000200000081fc080000020010001f00000800007fff,
          0x140002003e80000200000082fc081000020000001f00000000027fff,
          0x140002003e80000200080080fc080080020000001f00001000007fff,
          0x140002003e80000201000080fc0a0000020000001f00080000007fff,
          0x200012003f00004000100001fc000000040011001e00000900007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 592
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW592Code (i : Fin 16) : ℕ :=
  (#[141, 130, 157, 869, 113, 911, 1205, 870, 114, 912, 1206, 881, 125, 923, 1217, 734] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW592L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW592Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW592R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW592Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW592Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW592.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW592Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW592.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW592
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW592C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW592L
    candidate27Grouped4510Genus1ColumnBasis1MergedW592R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 608
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW608 : List ℕ :=
  [0x200012003f00004000100002fc001000040001001e00000100027fff,
    0x200012003f00004000180000fc000080040001001e00001100007fff,
    0x200012003f00004001100000fc020000040001001e00080100007fff,
    0x480006003e00840000002000fd000000000200003e00004002007fff,
    0x480006003e00840000002000fd000000000200005e04004000007fff,
    0x480006003e00840000002000fd000000000200009e00004000407fff,
    0x480006003e00840000002000fd000000000200011e0000c000007fff,
    0x480006003e00840000002000fd000000000200021e01004000007fff,
    0x480006003e00840000002000fd000000000200041e00004400007fff,
    0x480006003e00840000002000fd000000000200081e20004000007fff,
    0x480006003e00840000002000fd000000000200101e00804000007fff,
    0x480006003e00840000002000fd000000000200201e00006000007fff,
    0x480006003e00840000002000fd000000000200401e00004001007fff,
    0x480006003e00840000002000fd000000000200801e00004004007fff,
    0x480006003e00840000002000fd000000010200001e00004000017fff,
    0x480006003e00840000002000fd000100000200001e00024000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 608
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW608C (i : Fin 16) : ℕ :=
  (#[0x200012003f00004000100002fc001000040001001e00000100027fff,
          0x200012003f00004000180000fc000080040001001e00001100007fff,
          0x200012003f00004001100000fc020000040001001e00080100007fff,
          0x480006003e00840000002000fd000000000200003e00004002007fff,
          0x480006003e00840000002000fd000000000200005e04004000007fff,
          0x480006003e00840000002000fd000000000200009e00004000407fff,
          0x480006003e00840000002000fd000000000200011e0000c000007fff,
          0x480006003e00840000002000fd000000000200021e01004000007fff,
          0x480006003e00840000002000fd000000000200041e00004400007fff,
          0x480006003e00840000002000fd000000000200081e20004000007fff,
          0x480006003e00840000002000fd000000000200101e00804000007fff,
          0x480006003e00840000002000fd000000000200201e00006000007fff,
          0x480006003e00840000002000fd000000000200401e00004001007fff,
          0x480006003e00840000002000fd000000000200801e00004004007fff,
          0x480006003e00840000002000fd000000010200001e00004000017fff,
          0x480006003e00840000002000fd000100000200001e00024000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 608
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW608Code (i : Fin 16) : ℕ :=
  (#[101, 735, 742, 443, 1001, 317, 990, 999, 821, 1004, 998, 947, 401, 485, 65, 992] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW608L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW608Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW608R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW608Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW608Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW608.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW608Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW608.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW608
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW608C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW608L
    candidate27Grouped4510Genus1ColumnBasis1MergedW608R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 624
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW624 : List ℕ :=
  [0x800002023e00430000000800fc100800080000001e02000020007fff,
    0x80000a003e10408000001000fc010808000000001e02000080007fff,
    0x802002003e02400800000200fc000800400020001e02000010007fff,
    0x804203003e00400000020000fe000800002000001e12000000007fff,
    0x1000002143e00200000008040fc200410000000001e0000000080ffff,
    0x1800002103e00600000008000fc000c10000000001e0200000000ffff,
    0x2000002403e48002400000000fc000000800080003e00010002007fff,
    0x2000002403e48002400000000fc000000800080005e04010000007fff,
    0x2000002403e48002400000000fc000000800080009e00010000407fff,
    0x2000002403e48002400000000fc000000800080011e00018000007fff,
    0x2000002403e48002400000000fc000000800080021e01010000007fff,
    0x2000002403e48002400000000fc000000800080041e00010400007fff,
    0x2000002403e48002400000000fc000000800080081e20010000007fff,
    0x2000002403e48002400000000fc000000800080101e00810000007fff,
    0x2000002403e48002400000000fc000000800080201e00012000007fff,
    0x2000002403e48002400000000fc000000800080401e00010001007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 624
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW624C (i : Fin 16) : ℕ :=
  (#[0x800002023e00430000000800fc100800080000001e02000020007fff,
          0x80000a003e10408000001000fc010808000000001e02000080007fff,
          0x802002003e02400800000200fc000800400020001e02000010007fff,
          0x804203003e00400000020000fe000800002000001e12000000007fff,
          0x1000002143e00200000008040fc200410000000001e0000000080ffff,
          0x1800002103e00600000008000fc000c10000000001e0200000000ffff,
          0x2000002403e48002400000000fc000000800080003e00010002007fff,
          0x2000002403e48002400000000fc000000800080005e04010000007fff,
          0x2000002403e48002400000000fc000000800080009e00010000407fff,
          0x2000002403e48002400000000fc000000800080011e00018000007fff,
          0x2000002403e48002400000000fc000000800080021e01010000007fff,
          0x2000002403e48002400000000fc000000800080041e00010400007fff,
          0x2000002403e48002400000000fc000000800080081e20010000007fff,
          0x2000002403e48002400000000fc000000800080101e00810000007fff,
          0x2000002403e48002400000000fc000000800080201e00012000007fff,
          0x2000002403e48002400000000fc000000800080401e00010001007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 624
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW624Code (i : Fin 16) : ℕ :=
  (#[622, 706, 580, 1465, 8, 34, 445, 1085, 319, 1033, 1083, 823, 1088, 1082, 949, 403] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW624L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW624Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW624R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW624Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW624Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW624.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW624Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW624.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW624
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW624C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW624L
    candidate27Grouped4510Genus1ColumnBasis1MergedW624R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 640
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW640 : List ℕ :=
  [0x2000002403e48002400000000fc000000800080801e00010004007fff,
    0x2000002403e48002400000000fc000000810080001e00010000017fff,
    0x2000002403e48002400000000fc000100800080001e00030000007fff,
    0x2023e00030000040810fc100040280000001e00000220007fff,
    0x2023e00030002000900fc100000180100001e08000020007fff,
    0x2023e00030120000800fc100002080400001e00000060007fff,
    0x2033e00030000200800fc100000080044001e00000020087fff,
    0x20a3e00030000400800fc100001088000001e00400020007fff,
    0x220be000000c4000004fc40a000004000001e80040000007fff,
    0xa003e10008000041010fc010048200000001e00000280007fff,
    0xa003e10008002001100fc010008100100001e08000080007fff,
    0xa003e10008120001000fc01000a000400001e000000c0007fff,
    0xa013e10008000201000fc010008000044001e00000080087fff,
    0xa083e10008000401000fc010009008000001e00400080007fff,
    0x4200fe01000048000004fc442000000000001e00040008007fff,
    0x42207e0100008c000000fc048000004000001e80000008007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 640
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW640C (i : Fin 16) : ℕ :=
  (#[0x2000002403e48002400000000fc000000800080801e00010004007fff,
          0x2000002403e48002400000000fc000000810080001e00010000017fff,
          0x2000002403e48002400000000fc000100800080001e00030000007fff,
          0x2023e00030000040810fc100040280000001e00000220007fff,
          0x2023e00030002000900fc100000180100001e08000020007fff,
          0x2023e00030120000800fc100002080400001e00000060007fff,
          0x2033e00030000200800fc100000080044001e00000020087fff,
          0x20a3e00030000400800fc100001088000001e00400020007fff,
          0x220be000000c4000004fc40a000004000001e80040000007fff,
          0xa003e10008000041010fc010048200000001e00000280007fff,
          0xa003e10008002001100fc010008100100001e08000080007fff,
          0xa003e10008120001000fc01000a000400001e000000c0007fff,
          0xa013e10008000201000fc010008000044001e00000080087fff,
          0xa083e10008000401000fc010009008000001e00400080007fff,
          0x4200fe01000048000004fc442000000000001e00040008007fff,
          0x42207e0100008c000000fc048000004000001e80000008007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 640
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW640Code (i : Fin 16) : ℕ :=
  (#[487, 67, 1076, 606, 624, 603, 182, 619, 1174, 690, 708, 646, 184, 703, 531, 544] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW640L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW640Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW640R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW640Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW640Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW640.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW640Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW640.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW640
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW640C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW640L
    candidate27Grouped4510Genus1ColumnBasis1MergedW640R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 656
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW656 : List ℕ :=
  [0x8200be2000104000000cfc402000000002001e00040000107fff,
    0x82203e20001084000008fc008000004002001e80000000107fff,
    0xc2007e21001008000008fc040000000002001e00000008107fff,
    0x822043e00100010010040fca00000000008001e40000000807fff,
    0x2002003e02000800040210fc000040600020001e00000210007fff,
    0x2002003e02000802000300fc000000500120001e08000010007fff,
    0x2002003e02000920000200fc000002400420001e00000050007fff,
    0x2002013e02000800200200fc000000400064001e00000010087fff,
    0x2002083e02000800400200fc000001408020001e00400010007fff,
    0x4203003e00000000060010fe000040202000001e10000200007fff,
    0x4203003e00000002020100fe000000102100001e18000000007fff,
    0x4203003e00000120020000fe000002002400001e10000040007fff,
    0x4203013e00000000220000fe000000002044001e10000000087fff,
    0x4203083e00000000420000fe00000100a000001e10400000007fff,
    0x840200be00000040000404fc402220000000001e00040000047fff,
    0x8402203e00000084000400fc008220004000001e80000000047fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 656
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW656C (i : Fin 16) : ℕ :=
  (#[0x8200be2000104000000cfc402000000002001e00040000107fff,
          0x82203e20001084000008fc008000004002001e80000000107fff,
          0xc2007e21001008000008fc040000000002001e00000008107fff,
          0x822043e00100010010040fca00000000008001e40000000807fff,
          0x2002003e02000800040210fc000040600020001e00000210007fff,
          0x2002003e02000802000300fc000000500120001e08000010007fff,
          0x2002003e02000920000200fc000002400420001e00000050007fff,
          0x2002013e02000800200200fc000000400064001e00000010087fff,
          0x2002083e02000800400200fc000001408020001e00400010007fff,
          0x4203003e00000000060010fe000040202000001e10000200007fff,
          0x4203003e00000002020100fe000000102100001e18000000007fff,
          0x4203003e00000120020000fe000002002400001e10000040007fff,
          0x4203013e00000000220000fe000000002044001e10000000087fff,
          0x4203083e00000000420000fe00000100a000001e10400000007fff,
          0x840200be00000040000404fc402220000000001e00040000047fff,
          0x8402203e00000084000400fc008220004000001e80000000047fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 656
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW656Code (i : Fin 16) : ℕ :=
  (#[237, 250, 222, 375, 564, 582, 561, 181, 577, 793, 1549, 667, 205, 1339, 153, 166] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW656L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW656Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW656R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW656Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW656Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW656.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW656Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW656.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW656
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW656C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW656L
    candidate27Grouped4510Genus1ColumnBasis1MergedW656R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 672
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW672 : List ℕ :=
  [0x8442007e01000008000400fc040220000000001e00000008047fff,
    0x8482003e20001000000408fc000220000002001e00000000147fff,
    0x10102843e00000000800060fc204000001000001e00100000807fff,
    0x21002043e04080000004040fc200004000800001e00200000807fff,
    0x140002043e800002000000c0fc280000020000001f00000000807fff,
    0x200012043f00004000100040fc200000040001001e00000100807fff,
    0x480006003e00840000002001fd000000000210001e00004800007fff,
    0x480006003e00840000002002fd001000000200001e00004000027fff,
    0x480006003e00840000082000fd000080000200001e00005000007fff,
    0x480006003e00840001002000fd020000000200001e00084000007fff,
    0x800822003e00500010010000fc800800000008001e42000000007fff,
    0x810102803e00400000800020fc004800001000001e02100000007fff,
    0x821002003e04480000004000fc000804000800001e02200000007fff,
    0x940002003e80400200000080fc080800020000001f02000000007fff,
    0xa00012003f00404000100000fc000800040001001e02000100007fff,
    0x1000002103e00200000048010fc000450200000001e0000020000ffff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 672
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW672C (i : Fin 16) : ℕ :=
  (#[0x8442007e01000008000400fc040220000000001e00000008047fff,
          0x8482003e20001000000408fc000220000002001e00000000147fff,
          0x10102843e00000000800060fc204000001000001e00100000807fff,
          0x21002043e04080000004040fc200004000800001e00200000807fff,
          0x140002043e800002000000c0fc280000020000001f00000000807fff,
          0x200012043f00004000100040fc200000040001001e00000100807fff,
          0x480006003e00840000002001fd000000000210001e00004800007fff,
          0x480006003e00840000002002fd001000000200001e00004000027fff,
          0x480006003e00840000082000fd000080000200001e00005000007fff,
          0x480006003e00840001002000fd020000000200001e00084000007fff,
          0x800822003e00500010010000fc800800000008001e42000000007fff,
          0x810102803e00400000800020fc004800001000001e02100000007fff,
          0x821002003e04480000004000fc000804000800001e02200000007fff,
          0x940002003e80400200000080fc080800020000001f02000000007fff,
          0xa00012003f00404000100000fc000800040001001e02000100007fff,
          0x1000002103e00200000048010fc000450200000001e0000020000ffff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 672
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW672Code (i : Fin 16) : ℕ :=
  (#[138, 131, 365, 366, 377, 353, 863, 107, 905, 994, 1467, 1252, 1294, 1469, 748, 18] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW672L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW672Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW672R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW672Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW672Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW672.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW672Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW672.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW672
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW672C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW672L
    candidate27Grouped4510Genus1ColumnBasis1MergedW672R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 688
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW688 : List ℕ :=
  [0x1000002103e00200002008100fc000410100100001e0800000000ffff,
    0x1000002103e00200120008000fc000412000400001e0000004000ffff,
    0x1000002113e00200000208000fc000410000044001e0000000008ffff,
    0x1000002183e00200000408000fc000411008000001e0040000000ffff,
    0x2000002403e48002400000001fc000000800090001e00010800007fff,
    0x2000002403e48002400000002fc001000800080001e00010000027fff,
    0x2000002403e48002400080000fc000080800080001e00011000007fff,
    0x2000002403e48002401000000fc020000800080001e00090000007fff,
    0x202be00030040000804fc502000080000001e00040020007fff,
    0x2223e00030084000800fc108000084000001e80000020007fff,
    0xa00be10008040001004fc412008000000001e00040080007fff,
    0xa203e10008084001000fc018008004000001e80000080007fff,
    0x42027e01030008000800fc140000080000001e00000028007fff,
    0x4a007e11008008001000fc050008000000001e00000088007fff,
    0x82023e20031000000808fc100000080002001e00000020107fff,
    0x8a003e30009000001008fc010008000002001e00000080107fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 688
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW688C (i : Fin 16) : ℕ :=
  (#[0x1000002103e00200002008100fc000410100100001e0800000000ffff,
          0x1000002103e00200120008000fc000412000400001e0000004000ffff,
          0x1000002113e00200000208000fc000410000044001e0000000008ffff,
          0x1000002183e00200000408000fc000411008000001e0040000000ffff,
          0x2000002403e48002400000001fc000000800090001e00010800007fff,
          0x2000002403e48002400000002fc001000800080001e00010000027fff,
          0x2000002403e48002400080000fc000080800080001e00011000007fff,
          0x2000002403e48002401000000fc020000800080001e00090000007fff,
          0x202be00030040000804fc502000080000001e00040020007fff,
          0x2223e00030084000800fc108000084000001e80000020007fff,
          0xa00be10008040001004fc412008000000001e00040080007fff,
          0xa203e10008084001000fc018008004000001e80000080007fff,
          0x42027e01030008000800fc140000080000001e00000028007fff,
          0x4a007e11008008001000fc050008000000001e00000088007fff,
          0x82023e20031000000808fc100000080002001e00000020107fff,
          0x8a003e30009000001008fc010008000002001e00000080107fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 688
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW688Code (i : Fin 16) : ℕ :=
  (#[36, 15, 4, 31, 865, 109, 907, 1078, 615, 628, 699, 712, 518, 520, 224, 226] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW688L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW688Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW688R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW688Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW688Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW688.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW688Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW688.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW688
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW688C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW688L
    candidate27Grouped4510Genus1ColumnBasis1MergedW688R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 704
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW704 : List ℕ :=
  [0x822003e00100010050010fc800040200008001e40000200007fff,
    0x822003e00100012010100fc800000100108001e48000000007fff,
    0x822003e00100130010000fc800002000408001e40000040007fff,
    0x822013e00100010210000fc80000000004c001e40000000087fff,
    0x822083e00100010410000fc800001008008001e40400000007fff,
    0x200200be02000840000204fc402000400020001e00040010007fff,
    0x2002203e02000884000200fc008000404020001e80000010007fff,
    0x2042007e03000808000200fc040000400020001e00000018007fff,
    0x2082003e22001800000208fc000000400022001e00000010107fff,
    0x420300be00000040020004fe402000002000001e10040000007fff,
    0x4203203e00000084020000fe008000006000001e90000000007fff,
    0x4243007e01000008020000fe040000002000001e10000008007fff,
    0x4283003e20001000020008fe000000002002001e10000000107fff,
    0x8402023e00030000000c00fc100220080000001e00000020047fff,
    0x840a003e10008000001400fc010228000000001e00000080047fff,
    0xa402003e02000800000600fc000220400020001e00000010047fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 704
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW704C (i : Fin 16) : ℕ :=
  (#[0x822003e00100010050010fc800040200008001e40000200007fff,
          0x822003e00100012010100fc800000100108001e48000000007fff,
          0x822003e00100130010000fc800002000408001e40000040007fff,
          0x822013e00100010210000fc80000000004c001e40000000087fff,
          0x822083e00100010410000fc800001008008001e40400000007fff,
          0x200200be02000840000204fc402000400020001e00040010007fff,
          0x2002203e02000884000200fc008000404020001e80000010007fff,
          0x2042007e03000808000200fc040000400020001e00000018007fff,
          0x2082003e22001800000208fc000000400022001e00000010107fff,
          0x420300be00000040020004fe402000002000001e10040000007fff,
          0x4203203e00000084020000fe008000006000001e90000000007fff,
          0x4243007e01000008020000fe040000002000001e10000008007fff,
          0x4283003e20001000020008fe000000002002001e10000000107fff,
          0x8402023e00030000000c00fc100220080000001e00000020047fff,
          0x840a003e10008000001400fc010228000000001e00000080047fff,
          0xa402003e02000800000600fc000220400020001e00000010047fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 704
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW704Code (i : Fin 16) : ℕ :=
  (#[795, 1551, 669, 207, 1341, 573, 586, 517, 223, 1171, 1594, 541, 247, 140, 142, 139] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW704L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW704Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW704R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW704Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW704Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW704.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW704Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW704.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW704
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW704C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW704L
    candidate27Grouped4510Genus1ColumnBasis1MergedW704R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 720
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW720 : List ℕ :=
  [0xc603003e00000000020400fe000220002000001e10000000047fff,
    0x10102803e00000000840030fc004040201000001e00100200007fff,
    0x10102803e00000002800120fc004000101100001e08100000007fff,
    0x10102803e00000120800020fc004002001400001e00100040007fff,
    0x10102813e00000000a00020fc004000001044001e00100000087fff,
    0x10102883e00000000c00020fc004001009000001e00500000007fff,
    0x21002003e04080000044010fc000044200800001e00200200007fff,
    0x21002003e04080002004100fc000004100900001e08200000007fff,
    0x21002003e04080120004000fc000006000c00001e00200040007fff,
    0x21002013e04080000204000fc000004000844001e00200000087fff,
    0x21002083e04080000404000fc000005008800001e00600000007fff,
    0x140002003e80000200040090fc080040220000001f00000200007fff,
    0x140002003e80000202000180fc080000120100001f08000000007fff,
    0x140002003e80000320000080fc080002020400001f00000040007fff,
    0x140002013e80000200200080fc080000020044001f00000000087fff,
    0x140002083e80000200400080fc080001028000001f00400000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 720
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW720C (i : Fin 16) : ℕ :=
  (#[0xc603003e00000000020400fe000220002000001e10000000047fff,
          0x10102803e00000000840030fc004040201000001e00100200007fff,
          0x10102803e00000002800120fc004000101100001e08100000007fff,
          0x10102803e00000120800020fc004002001400001e00100040007fff,
          0x10102813e00000000a00020fc004000001044001e00100000087fff,
          0x10102883e00000000c00020fc004001009000001e00500000007fff,
          0x21002003e04080000044010fc000044200800001e00200200007fff,
          0x21002003e04080002004100fc000004100900001e08200000007fff,
          0x21002003e04080120004000fc000006000c00001e00200040007fff,
          0x21002013e04080000204000fc000004000844001e00200000087fff,
          0x21002083e04080000404000fc000005008800001e00600000007fff,
          0x140002003e80000200040090fc080040220000001f00000200007fff,
          0x140002003e80000202000180fc080000120100001f08000000007fff,
          0x140002003e80000320000080fc080002020400001f00000040007fff,
          0x140002013e80000200200080fc080000020044001f00000000087fff,
          0x140002083e80000200400080fc080001028000001f00400000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 720
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW720Code (i : Fin 16) : ℕ :=
  (#[163, 785, 1254, 659, 197, 1249, 786, 1296, 660, 198, 1291, 797, 1553, 671, 209,
          1343] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW720L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW720Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW720R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW720Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW720Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW720.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW720Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW720.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW720
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW720C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW720L
    candidate27Grouped4510Genus1ColumnBasis1MergedW720R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 736
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW736 : List ℕ :=
  [0x200012003f00004000140010fc000040240001001e00000300007fff,
    0x200012003f00004002100100fc000000140101001e08000100007fff,
    0x200012003f00004120100000fc000002040401001e00000140007fff,
    0x200012013f00004000300000fc000000040045001e00000100087fff,
    0x200012083f00004000500000fc000001048001001e00400100007fff,
    0x480006043e00840000002040fd200000000200001e00004000807fff,
    0xc80006003e00c40000002000fd000800000200001e02004000007fff,
    0x100000210be00200040008004fc402410000000001e0004000000ffff,
    0x1000002303e00200084008000fc008410004000001e8000000000ffff,
    0x1000042107e01200008008000fc040410000000001e0000000800ffff,
    0x1000082103e20201000008008fc000410000002001e0000000010ffff,
    0x1008402103e00200000008400fc000630000000001e0000000004ffff,
    0x2000002443e48002400000040fc200000800080001e00010000807fff,
    0x2800002403e48402400000000fc000800800080001e02010000007fff,
    0xa023e10038000001800fc110008080000001e000000a0007fff,
    0x82200be00100050010004fcc02000000008001e40040000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 736
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW736C (i : Fin 16) : ℕ :=
  (#[0x200012003f00004000140010fc000040240001001e00000300007fff,
          0x200012003f00004002100100fc000000140101001e08000100007fff,
          0x200012003f00004120100000fc000002040401001e00000140007fff,
          0x200012013f00004000300000fc000000040045001e00000100087fff,
          0x200012083f00004000500000fc000001048001001e00400100007fff,
          0x480006043e00840000002040fd200000000200001e00004000807fff,
          0xc80006003e00c40000002000fd000800000200001e02004000007fff,
          0x100000210be00200040008004fc402410000000001e0004000000ffff,
          0x1000002303e00200084008000fc008410004000001e8000000000ffff,
          0x1000042107e01200008008000fc040410000000001e0000000800ffff,
          0x1000082103e20201000008008fc000410000002001e0000000010ffff,
          0x1008402103e00200000008400fc000630000000001e0000000004ffff,
          0x2000002443e48002400000040fc200000800080001e00010000807fff,
          0x2800002403e48402400000000fc000800800080001e02010000007fff,
          0xa023e10038000001800fc110008080000001e000000a0007fff,
          0x82200be00100050010004fcc02000000008001e40040000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 736
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW736Code (i : Fin 16) : ℕ :=
  (#[732, 750, 647, 185, 745, 359, 1000, 27, 40, 12, 5, 3, 361, 1084, 604, 1173] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW736L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW736Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW736R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW736Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW736Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW736.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW736Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW736.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW736
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW736C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW736L
    candidate27Grouped4510Genus1ColumnBasis1MergedW736R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 752
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW752 : List ℕ :=
  [0x822203e00100094010000fc808000004008001ec0000000007fff,
    0x862007e01100018010000fc840000000008001e40000008007fff,
    0x8a2003e20101010010008fc80000000000a001e40000000107fff,
    0x2002023e02030800000a00fc100000480020001e00000030007fff,
    0x200a003e12008800001200fc010008400020001e00000090007fff,
    0x4203023e00030000020800fe100000082000001e10000020007fff,
    0x420b003e10008000021000fe010008002000001e10000080007fff,
    0x6203003e02000800020200fe000000402020001e10000010007fff,
    0x8c22003e00100010010400fc800220000008001e40000000047fff,
    0x1010280be00000040800024fc406000001000001e00140000007fff,
    0x10102a03e00000084800020fc00c000005000001e80100000007fff,
    0x10142807e01000008800020fc044000001000001e00100008007fff,
    0x10182803e20001000800028fc004000001002001e00100000107fff,
    0x18502803e00000000800420fc004220001000001e00100000047fff,
    0x2100200be04080040004004fc402004000800001e00240000007fff,
    0x21002203e04080084004000fc008004004800001e80200000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 752
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW752C (i : Fin 16) : ℕ :=
  (#[0x822203e00100094010000fc808000004008001ec0000000007fff,
          0x862007e01100018010000fc840000000008001e40000008007fff,
          0x8a2003e20101010010008fc80000000000a001e40000000107fff,
          0x2002023e02030800000a00fc100000480020001e00000030007fff,
          0x200a003e12008800001200fc010008400020001e00000090007fff,
          0x4203023e00030000020800fe100000082000001e10000020007fff,
          0x420b003e10008000021000fe010008002000001e10000080007fff,
          0x6203003e02000800020200fe000000402020001e10000010007fff,
          0x8c22003e00100010010400fc800220000008001e40000000047fff,
          0x1010280be00000040800024fc406000001000001e00140000007fff,
          0x10102a03e00000084800020fc00c000005000001e80100000007fff,
          0x10142807e01000008800020fc044000001000001e00100008007fff,
          0x10182803e20001000800028fc004000001002001e00100000107fff,
          0x18502803e00000000800420fc004220001000001e00100000047fff,
          0x2100200be04080040004004fc402004000800001e00240000007fff,
          0x21002203e04080084004000fc008004004800001e80200000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 752
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW752Code (i : Fin 16) : ℕ :=
  (#[1678, 543, 249, 560, 562, 625, 709, 583, 165, 1163, 1258, 533, 239, 155, 1164,
          1300] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW752L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW752Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW752R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW752Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW752Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW752.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW752Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW752.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW752
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW752C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW752L
    candidate27Grouped4510Genus1ColumnBasis1MergedW752R (by decide +kernel)

end Freely290
