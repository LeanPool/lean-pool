/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped4510Genus1ColumnBasis1

/-! # Candidate 27 grouped 4510 genus 1 column basis 1 merged windows 384

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 384
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW384 : List ℕ :=
  [0xa003e10008000001000fc010008000000011e00008080007fff,
    0xa003e10008000001000fc010008000000021e01000080007fff,
    0xa003e10008000001000fc010008000000041e00000480007fff,
    0xa003e10008000001000fc010008000000081e20000080007fff,
    0xa003e10008000001000fc010008000000101e00800080007fff,
    0xa003e10008000001000fc010008000000201e00002080007fff,
    0xa003e10008000001000fc010008000000401e00000081007fff,
    0xa003e10008000001000fc010008000000801e00000084007fff,
    0xa003e10008000001000fc010008010000001e00000080017fff,
    0xa003e10008000001000fc010108000000001e00020080007fff,
    0x42007e01000008000001fc040000000010001e00000808007fff,
    0x42007e01000008000002fc041000000000001e00000008027fff,
    0x42007e01000008080000fc040080000000001e00001008007fff,
    0x42007e01000009000000fc060000000000001e00080008007fff,
    0x82003e20001000000009fc000000000012001e00000800107fff,
    0x82003e2000100000000afc001000000002001e00000000127fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 384
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW384C (i : Fin 16) : ℕ :=
  (#[0xa003e10008000001000fc010008000000011e00008080007fff,
          0xa003e10008000001000fc010008000000021e01000080007fff,
          0xa003e10008000001000fc010008000000041e00000480007fff,
          0xa003e10008000001000fc010008000000081e20000080007fff,
          0xa003e10008000001000fc010008000000101e00800080007fff,
          0xa003e10008000001000fc010008000000201e00002080007fff,
          0xa003e10008000001000fc010008000000401e00000081007fff,
          0xa003e10008000001000fc010008000000801e00000084007fff,
          0xa003e10008000001000fc010008010000001e00000080017fff,
          0xa003e10008000001000fc010108000000001e00020080007fff,
          0x42007e01000008000001fc040000000010001e00000808007fff,
          0x42007e01000008000002fc041000000000001e00000008027fff,
          0x42007e01000008080000fc040080000000001e00001008007fff,
          0x42007e01000009000000fc060000000000001e00080008007fff,
          0x82003e20001000000009fc000000000012001e00000800107fff,
          0x82003e2000100000000afc001000000002001e00000000127fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 384
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW384Code (i : Fin 16) : ℕ :=
  (#[696, 705, 691, 710, 704, 694, 394, 478, 58, 698, 524, 96, 525, 532, 230, 89] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW384L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW384Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW384R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW384Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW384Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW384.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW384Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW384.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW384
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW384C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW384L
    candidate27Grouped4510Genus1ColumnBasis1MergedW384R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 400
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW400 : List ℕ :=
  [0x82003e20001000080008fc000080000002001e00001000107fff,
    0x82003e20001001000008fc020000000002001e00080000107fff,
    0x822003e00100010010000fc800000000008001e40000000207fff,
    0x2002003e02000800000200fc000000400020003e00000012007fff,
    0x2002003e02000800000200fc000000400020005e04000010007fff,
    0x2002003e02000800000200fc000000400020009e00000010407fff,
    0x2002003e02000800000200fc000000400020011e00008010007fff,
    0x2002003e02000800000200fc000000400020021e01000010007fff,
    0x2002003e02000800000200fc000000400020041e00000410007fff,
    0x2002003e02000800000200fc000000400020081e20000010007fff,
    0x2002003e02000800000200fc000000400020101e00800010007fff,
    0x2002003e02000800000200fc000000400020201e00002010007fff,
    0x2002003e02000800000200fc000000400020401e00000011007fff,
    0x2002003e02000800000200fc000000400020801e00000014007fff,
    0x2002003e02000800000200fc000000410020001e00000010017fff,
    0x2002003e02000800000200fc000100400020001e00020010007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 400
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW400C (i : Fin 16) : ℕ :=
  (#[0x82003e20001000080008fc000080000002001e00001000107fff,
          0x82003e20001001000008fc020000000002001e00080000107fff,
          0x822003e00100010010000fc800000000008001e40000000207fff,
          0x2002003e02000800000200fc000000400020003e00000012007fff,
          0x2002003e02000800000200fc000000400020005e04000010007fff,
          0x2002003e02000800000200fc000000400020009e00000010407fff,
          0x2002003e02000800000200fc000000400020011e00008010007fff,
          0x2002003e02000800000200fc000000400020021e01000010007fff,
          0x2002003e02000800000200fc000000400020041e00000410007fff,
          0x2002003e02000800000200fc000000400020081e20000010007fff,
          0x2002003e02000800000200fc000000400020101e00800010007fff,
          0x2002003e02000800000200fc000000400020201e00002010007fff,
          0x2002003e02000800000200fc000000400020401e00000011007fff,
          0x2002003e02000800000200fc000000400020801e00000014007fff,
          0x2002003e02000800000200fc000000410020001e00000010017fff,
          0x2002003e02000800000200fc000100400020001e00020010007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 400
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW400Code (i : Fin 16) : ℕ :=
  (#[231, 238, 291, 433, 581, 307, 570, 579, 565, 584, 578, 568, 391, 475, 55, 572] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW400L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW400Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW400R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW400Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW400Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW400.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW400Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW400.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW400
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW400C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW400L
    candidate27Grouped4510Genus1ColumnBasis1MergedW400R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 416
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW416 : List ℕ :=
  [0x4203003e00000000020000fe000000002000003e10000002007fff,
    0x4203003e00000000020000fe000000002000005e14000000007fff,
    0x4203003e00000000020000fe000000002000009e10000000407fff,
    0x4203003e00000000020000fe000000002000011e10008000007fff,
    0x4203003e00000000020000fe000000002000021e11000000007fff,
    0x4203003e00000000020000fe000000002000041e10000400007fff,
    0x4203003e00000000020000fe000000002000081e30000000007fff,
    0x4203003e00000000020000fe000000002000101e10800000007fff,
    0x4203003e00000000020000fe000000002000201e10002000007fff,
    0x4203003e00000000020000fe000000002000401e10000001007fff,
    0x4203003e00000000020000fe000000002000801e10000004007fff,
    0x4203003e00000000020000fe000000012000001e10000000017fff,
    0x4203003e00000000020000fe000100002000001e10020000007fff,
    0x8402003e00000000000401fc000220000010001e00000800047fff,
    0x8402003e00000000000402fc001220000000001e00000000067fff,
    0x8402003e00000000080400fc0002a0000000001e00001000047fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 416
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW416C (i : Fin 16) : ℕ :=
  (#[0x4203003e00000000020000fe000000002000003e10000002007fff,
          0x4203003e00000000020000fe000000002000005e14000000007fff,
          0x4203003e00000000020000fe000000002000009e10000000407fff,
          0x4203003e00000000020000fe000000002000011e10008000007fff,
          0x4203003e00000000020000fe000000002000021e11000000007fff,
          0x4203003e00000000020000fe000000002000041e10000400007fff,
          0x4203003e00000000020000fe000000002000081e30000000007fff,
          0x4203003e00000000020000fe000000002000101e10800000007fff,
          0x4203003e00000000020000fe000000002000201e10002000007fff,
          0x4203003e00000000020000fe000000002000401e10000001007fff,
          0x4203003e00000000020000fe000000002000801e10000004007fff,
          0x4203003e00000000020000fe000000012000001e10000000017fff,
          0x4203003e00000000020000fe000100002000001e10020000007fff,
          0x8402003e00000000000401fc000220000010001e00000800047fff,
          0x8402003e00000000000402fc001220000000001e00000000067fff,
          0x8402003e00000000080400fc0002a0000000001e00001000047fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 416
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW416Code (i : Fin 16) : ℕ :=
  (#[457, 1507, 331, 1045, 1423, 835, 1592, 1381, 961, 415, 499, 79, 1129, 146, 87, 147] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW416L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW416Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW416R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW416Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW416Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW416.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW416Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW416.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW416
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW416C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW416L
    candidate27Grouped4510Genus1ColumnBasis1MergedW416R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 432
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW432 : List ℕ :=
  [0x8402003e00000001000400fc020220000000001e00080000047fff,
    0x10102803e00000000800020fc004000001000001e00100000207fff,
    0x21002003e04080000004000fc000004000800001e00200000207fff,
    0x140002003e80000200000080fc080000020000001f00000000207fff,
    0x200012003f00004000100000fc000000040001001e00000100207fff,
    0x800002003e00400000040010fc000840200000001e02000200007fff,
    0x800002003e00400002000100fc000800100100001e0a000000007fff,
    0x800002003e00400120000000fc000802000400001e02000040007fff,
    0x800002013e00400000200000fc000800000044001e02000000087fff,
    0x800002083e00400000400000fc000801008000001e02400000007fff,
    0x1000002103e00200000008000fc000410000000003e0000000200ffff,
    0x1000002103e00200000008000fc000410000000005e0400000000ffff,
    0x1000002103e00200000008000fc000410000000009e0000000040ffff,
    0x1000002103e00200000008000fc000410000000011e0000800000ffff,
    0x1000002103e00200000008000fc000410000000021e0100000000ffff,
    0x1000002103e00200000008000fc000410000000041e0000040000ffff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 432
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW432C (i : Fin 16) : ℕ :=
  (#[0x8402003e00000001000400fc020220000000001e00080000047fff,
          0x10102803e00000000800020fc004000001000001e00100000207fff,
          0x21002003e04080000004000fc000004000800001e00200000207fff,
          0x140002003e80000200000080fc080000020000001f00000000207fff,
          0x200012003f00004000100000fc000000040001001e00000100207fff,
          0x800002003e00400000040010fc000840200000001e02000200007fff,
          0x800002003e00400002000100fc000800100100001e0a000000007fff,
          0x800002003e00400120000000fc000802000400001e02000040007fff,
          0x800002013e00400000200000fc000800000044001e02000000087fff,
          0x800002083e00400000400000fc000801008000001e02400000007fff,
          0x1000002103e00200000008000fc000410000000003e0000000200ffff,
          0x1000002103e00200000008000fc000410000000005e0400000000ffff,
          0x1000002103e00200000008000fc000410000000009e0000000040ffff,
          0x1000002103e00200000008000fc000410000000011e0000800000ffff,
          0x1000002103e00200000008000fc000410000000021e0100000000ffff,
          0x1000002103e00200000008000fc000410000000041e0000040000ffff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 432
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW432Code (i : Fin 16) : ℕ :=
  (#[154, 281, 282, 293, 269, 790, 1464, 664, 202, 1336, 10, 35, 7, 24, 33, 19] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW432L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW432Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW432R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW432Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW432Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW432.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW432Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW432.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW432
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW432C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW432L
    candidate27Grouped4510Genus1ColumnBasis1MergedW432R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 448
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW448 : List ℕ :=
  [0x1000002103e00200000008000fc000410000000081e2000000000ffff,
    0x1000002103e00200000008000fc000410000000101e0080000000ffff,
    0x1000002103e00200000008000fc000410000000201e0000200000ffff,
    0x1000002103e00200000008000fc000410000000401e0000000100ffff,
    0x1000002103e00200000008000fc000410000000801e0000000400ffff,
    0x1000002103e00200000008000fc000410010000001e0000000001ffff,
    0x1000002103e00200000008000fc000510000000001e0002000000ffff,
    0x2003e00000002040110fc000040300100001e08000200007fff,
    0x2003e00000120040010fc000042200400001e00000240007fff,
    0x2003e00000122000100fc000002100500001e08000040007fff,
    0x2013e00000000240010fc000040200044001e00000200087fff,
    0x2013e00000002200100fc000000100144001e08000000087fff,
    0x2013e00000120200000fc000002000444001e00000040087fff,
    0x2023e00030000000801fc100000080010001e00000820007fff,
    0x2023e00030000000802fc101000080000001e00000020027fff,
    0x2023e00030000080800fc100080080000001e00001020007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 448
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW448C (i : Fin 16) : ℕ :=
  (#[0x1000002103e00200000008000fc000410000000081e2000000000ffff,
          0x1000002103e00200000008000fc000410000000101e0080000000ffff,
          0x1000002103e00200000008000fc000410000000201e0000200000ffff,
          0x1000002103e00200000008000fc000410000000401e0000000100ffff,
          0x1000002103e00200000008000fc000410000000801e0000000400ffff,
          0x1000002103e00200000008000fc000410010000001e0000000001ffff,
          0x1000002103e00200000008000fc000510000000001e0002000000ffff,
          0x2003e00000002040110fc000040300100001e08000200007fff,
          0x2003e00000120040010fc000042200400001e00000240007fff,
          0x2003e00000122000100fc000002100500001e08000040007fff,
          0x2013e00000000240010fc000040200044001e00000200087fff,
          0x2013e00000002200100fc000000100144001e08000000087fff,
          0x2013e00000120200000fc000002000444001e00000040087fff,
          0x2023e00030000000801fc100000080010001e00000820007fff,
          0x2023e00030000000802fc101000080000001e00000020027fff,
          0x2023e00030000080800fc100080080000001e00001020007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 448
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW448Code (i : Fin 16) : ℕ :=
  (#[38, 32, 22, 9, 11, 1, 26, 792, 648, 666, 186, 204, 183, 608, 98, 609] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW448L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW448Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW448R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW448Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW448Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW448.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW448Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW448.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW448
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW448C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW448L
    candidate27Grouped4510Genus1ColumnBasis1MergedW448R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 464
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW464 : List ℕ :=
  [0x2023e00030001000800fc120000080000001e00080020007fff,
    0x204be00000040000044fc602000000000001e00040000807fff,
    0x2083e00000000440010fc000041208000001e00400200007fff,
    0x2083e00000002400100fc000001108100001e08400000007fff,
    0x2083e00000120400000fc000003008400001e00400040007fff,
    0x2093e00000000600000fc000001008044001e00400000087fff,
    0x2243e00000084000040fc208000004000001e80000000807fff,
    0xa003e10008000001001fc010008000010001e00000880007fff,
    0xa003e10008000001002fc011008000000001e00000080027fff,
    0xa003e10008000081000fc010088000000001e00001080007fff,
    0xa003e10008001001000fc030008000000001e00080080007fff,
    0x42047e01000008000040fc240000000000001e00000008807fff,
    0x82043e20001000000048fc200000000002001e00000000907fff,
    0x822003e00100010010000fc800000000008003e40000002007fff,
    0x822003e00100010010000fc800000000008005e44000000007fff,
    0x822003e00100010010000fc800000000008009e40000000407fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 464
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW464C (i : Fin 16) : ℕ :=
  (#[0x2023e00030001000800fc120000080000001e00080020007fff,
          0x204be00000040000044fc602000000000001e00040000807fff,
          0x2083e00000000440010fc000041208000001e00400200007fff,
          0x2083e00000002400100fc000001108100001e08400000007fff,
          0x2083e00000120400000fc000003008400001e00400040007fff,
          0x2093e00000000600000fc000001008044001e00400000087fff,
          0x2243e00000084000040fc208000004000001e80000000807fff,
          0xa003e10008000001001fc010008000010001e00000880007fff,
          0xa003e10008000001002fc011008000000001e00000080027fff,
          0xa003e10008000081000fc010088000000001e00001080007fff,
          0xa003e10008001001000fc030008000000001e00080080007fff,
          0x42047e01000008000040fc240000000000001e00000008807fff,
          0x82043e20001000000048fc200000000002001e00000000907fff,
          0x822003e00100010010000fc800000000008003e40000002007fff,
          0x822003e00100010010000fc800000000008005e44000000007fff,
          0x822003e00100010010000fc800000000008009e40000000407fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 464
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW464Code (i : Fin 16) : ℕ :=
  (#[616, 363, 787, 1338, 661, 199, 376, 692, 100, 693, 700, 348, 218, 459, 1509, 333] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW464L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW464Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW464R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW464Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW464Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW464.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW464Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW464.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW464
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW464C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW464L
    candidate27Grouped4510Genus1ColumnBasis1MergedW464R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 480
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW480 : List ℕ :=
  [0x822003e00100010010000fc800000000008011e40008000007fff,
    0x822003e00100010010000fc800000000008021e41000000007fff,
    0x822003e00100010010000fc800000000008041e40000400007fff,
    0x822003e00100010010000fc800000000008081e60000000007fff,
    0x822003e00100010010000fc800000000008101e40800000007fff,
    0x822003e00100010010000fc800000000008201e40002000007fff,
    0x822003e00100010010000fc800000000008401e40000001007fff,
    0x822003e00100010010000fc800000000008801e40000004007fff,
    0x822003e00100010010000fc800000010008001e40000000017fff,
    0x822003e00100010010000fc800100000008001e40020000007fff,
    0x2002003e02000800000201fc000000400030001e00000810007fff,
    0x2002003e02000800000202fc001000400020001e00000010027fff,
    0x2002003e02000800080200fc000080400020001e00001010007fff,
    0x2002003e02000801000200fc020000400020001e00080010007fff,
    0x4203003e00000000020001fe000000002010001e10000800007fff,
    0x4203003e00000000020002fe001000002000001e10000000027fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 480
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW480C (i : Fin 16) : ℕ :=
  (#[0x822003e00100010010000fc800000000008011e40008000007fff,
          0x822003e00100010010000fc800000000008021e41000000007fff,
          0x822003e00100010010000fc800000000008041e40000400007fff,
          0x822003e00100010010000fc800000000008081e60000000007fff,
          0x822003e00100010010000fc800000000008101e40800000007fff,
          0x822003e00100010010000fc800000000008201e40002000007fff,
          0x822003e00100010010000fc800000000008401e40000001007fff,
          0x822003e00100010010000fc800000000008801e40000004007fff,
          0x822003e00100010010000fc800000010008001e40000000017fff,
          0x822003e00100010010000fc800100000008001e40020000007fff,
          0x2002003e02000800000201fc000000400030001e00000810007fff,
          0x2002003e02000800000202fc001000400020001e00000010027fff,
          0x2002003e02000800080200fc000080400020001e00001010007fff,
          0x2002003e02000801000200fc020000400020001e00080010007fff,
          0x4203003e00000000020001fe000000002010001e10000800007fff,
          0x4203003e00000000020002fe001000002000001e10000000027fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 480
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW480Code (i : Fin 16) : ℕ :=
  (#[1047, 1425, 837, 1635, 1383, 963, 417, 501, 81, 1131, 566, 97, 567, 574, 877, 121] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW480L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW480Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW480R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW480Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW480Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW480.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW480Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW480.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW480
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW480C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW480L
    candidate27Grouped4510Genus1ColumnBasis1MergedW480R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 496
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW496 : List ℕ :=
  [0x4203003e000000000a0000fe000080002000001e10001000007fff,
    0x4203003e00000001020000fe020000002000001e10080000007fff,
    0x8402043e00000000000440fc200220000000001e00000000847fff,
    0x10102803e00000000800020fc004000001000003e00100002007fff,
    0x10102803e00000000800020fc004000001000005e04100000007fff,
    0x10102803e00000000800020fc004000001000009e00100000407fff,
    0x10102803e00000000800020fc004000001000011e00108000007fff,
    0x10102803e00000000800020fc004000001000021e01100000007fff,
    0x10102803e00000000800020fc004000001000041e00100400007fff,
    0x10102803e00000000800020fc004000001000081e20100000007fff,
    0x10102803e00000000800020fc004000001000101e00900000007fff,
    0x10102803e00000000800020fc004000001000201e00102000007fff,
    0x10102803e00000000800020fc004000001000401e00100001007fff,
    0x10102803e00000000800020fc004000001000801e00100004007fff,
    0x10102803e00000000800020fc004000011000001e00100000017fff,
    0x10102803e00000000800020fc004100001000001e00120000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 496
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW496C (i : Fin 16) : ℕ :=
  (#[0x4203003e000000000a0000fe000080002000001e10001000007fff,
          0x4203003e00000001020000fe020000002000001e10080000007fff,
          0x8402043e00000000000440fc200220000000001e00000000847fff,
          0x10102803e00000000800020fc004000001000003e00100002007fff,
          0x10102803e00000000800020fc004000001000005e04100000007fff,
          0x10102803e00000000800020fc004000001000009e00100000407fff,
          0x10102803e00000000800020fc004000001000011e00108000007fff,
          0x10102803e00000000800020fc004000001000021e01100000007fff,
          0x10102803e00000000800020fc004000001000041e00100400007fff,
          0x10102803e00000000800020fc004000001000081e20100000007fff,
          0x10102803e00000000800020fc004000001000101e00900000007fff,
          0x10102803e00000000800020fc004000001000201e00102000007fff,
          0x10102803e00000000800020fc004000001000401e00100001007fff,
          0x10102803e00000000800020fc004000001000801e00100004007fff,
          0x10102803e00000000800020fc004000011000001e00100000017fff,
          0x10102803e00000000800020fc004100001000001e00120000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 496
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW496Code (i : Fin 16) : ℕ :=
  (#[919, 1213, 134, 449, 1253, 323, 1037, 1251, 827, 1256, 1250, 953, 407, 491, 71,
          1121] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW496L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW496Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW496R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW496Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW496Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW496.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW496Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW496.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW496
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW496C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW496L
    candidate27Grouped4510Genus1ColumnBasis1MergedW496R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 512
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW512 : List ℕ :=
  [0x21002003e04080000004000fc000004000800003e00200002007fff,
    0x21002003e04080000004000fc000004000800005e04200000007fff,
    0x21002003e04080000004000fc000004000800009e00200000407fff,
    0x21002003e04080000004000fc000004000800011e00208000007fff,
    0x21002003e04080000004000fc000004000800021e01200000007fff,
    0x21002003e04080000004000fc000004000800041e00200400007fff,
    0x21002003e04080000004000fc000004000800081e20200000007fff,
    0x21002003e04080000004000fc000004000800101e00a00000007fff,
    0x21002003e04080000004000fc000004000800201e00202000007fff,
    0x21002003e04080000004000fc000004000800401e00200001007fff,
    0x21002003e04080000004000fc000004000800801e00200004007fff,
    0x21002003e04080000004000fc000004010800001e00200000017fff,
    0x21002003e04080000004000fc000104000800001e00220000007fff,
    0x140002003e80000200000080fc080000020000003f00000002007fff,
    0x140002003e80000200000080fc080000020000005f04000000007fff,
    0x140002003e80000200000080fc080000020000009f00000000407fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 512
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW512C (i : Fin 16) : ℕ :=
  (#[0x21002003e04080000004000fc000004000800003e00200002007fff,
          0x21002003e04080000004000fc000004000800005e04200000007fff,
          0x21002003e04080000004000fc000004000800009e00200000407fff,
          0x21002003e04080000004000fc000004000800011e00208000007fff,
          0x21002003e04080000004000fc000004000800021e01200000007fff,
          0x21002003e04080000004000fc000004000800041e00200400007fff,
          0x21002003e04080000004000fc000004000800081e20200000007fff,
          0x21002003e04080000004000fc000004000800101e00a00000007fff,
          0x21002003e04080000004000fc000004000800201e00202000007fff,
          0x21002003e04080000004000fc000004000800401e00200001007fff,
          0x21002003e04080000004000fc000004000800801e00200004007fff,
          0x21002003e04080000004000fc000004010800001e00200000017fff,
          0x21002003e04080000004000fc000104000800001e00220000007fff,
          0x140002003e80000200000080fc080000020000003f00000002007fff,
          0x140002003e80000200000080fc080000020000005f04000000007fff,
          0x140002003e80000200000080fc080000020000009f00000000407fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 512
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW512Code (i : Fin 16) : ℕ :=
  (#[450, 1295, 324, 1038, 1293, 828, 1298, 1292, 954, 408, 492, 72, 1122, 461, 1511,
          335] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW512L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW512Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW512R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW512Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW512Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW512.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW512Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW512.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW512
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW512C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW512L
    candidate27Grouped4510Genus1ColumnBasis1MergedW512R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 528
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW528 : List ℕ :=
  [0x140002003e80000200000080fc080000020000011f00008000007fff,
    0x140002003e80000200000080fc080000020000021f01000000007fff,
    0x140002003e80000200000080fc080000020000041f00000400007fff,
    0x140002003e80000200000080fc080000020000081f20000000007fff,
    0x140002003e80000200000080fc080000020000101f00800000007fff,
    0x140002003e80000200000080fc080000020000201f00002000007fff,
    0x140002003e80000200000080fc080000020000401f00000001007fff,
    0x140002003e80000200000080fc080000020000801f00000004007fff,
    0x140002003e80000200000080fc080000030000001f00000000017fff,
    0x140002003e80000200000080fc080100020000001f00020000007fff,
    0x200012003f00004000100000fc000000040001003e00000102007fff,
    0x200012003f00004000100000fc000000040001005e04000100007fff,
    0x200012003f00004000100000fc000000040001009e00000100407fff,
    0x200012003f00004000100000fc000000040001011e00008100007fff,
    0x200012003f00004000100000fc000000040001021e01000100007fff,
    0x200012003f00004000100000fc000000040001041e00000500007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 528
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW528C (i : Fin 16) : ℕ :=
  (#[0x140002003e80000200000080fc080000020000011f00008000007fff,
          0x140002003e80000200000080fc080000020000021f01000000007fff,
          0x140002003e80000200000080fc080000020000041f00000400007fff,
          0x140002003e80000200000080fc080000020000081f20000000007fff,
          0x140002003e80000200000080fc080000020000101f00800000007fff,
          0x140002003e80000200000080fc080000020000201f00002000007fff,
          0x140002003e80000200000080fc080000020000401f00000001007fff,
          0x140002003e80000200000080fc080000020000801f00000004007fff,
          0x140002003e80000200000080fc080000030000001f00000000017fff,
          0x140002003e80000200000080fc080100020000001f00020000007fff,
          0x200012003f00004000100000fc000000040001003e00000102007fff,
          0x200012003f00004000100000fc000000040001005e04000100007fff,
          0x200012003f00004000100000fc000000040001009e00000100407fff,
          0x200012003f00004000100000fc000000040001011e00008100007fff,
          0x200012003f00004000100000fc000000040001021e01000100007fff,
          0x200012003f00004000100000fc000000040001041e00000500007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 528
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW528Code (i : Fin 16) : ℕ :=
  (#[1049, 1427, 839, 1637, 1385, 965, 419, 503, 83, 1133, 437, 749, 311, 738, 747, 733] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW528L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW528Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW528R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW528Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW528Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW528.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW528Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW528.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW528
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW528C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW528L
    candidate27Grouped4510Genus1ColumnBasis1MergedW528R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 544
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW544 : List ℕ :=
  [0x200012003f00004000100000fc000000040001081e20000100007fff,
    0x200012003f00004000100000fc000000040001101e00800100007fff,
    0x200012003f00004000100000fc000000040001201e00002100007fff,
    0x200012003f00004000100000fc000000040001401e00000101007fff,
    0x200012003f00004000100000fc000000040001801e00000104007fff,
    0x200012003f00004000100000fc000000050001001e00000100017fff,
    0x200012003f00004000100000fc000100040001001e00020100007fff,
    0x480006003e00840000002000fd000000000200001e00004000207fff,
    0x80000200be00400040000004fc402800000000001e02040000007fff,
    0x800002203e00400084000000fc008800004000001e82000000007fff,
    0x800042007e01400008000000fc040800000000001e02000008007fff,
    0x800082003e20401000000008fc000800000002001e02000000107fff,
    0x808402003e00400000000400fc000a20000000001e02000000047fff,
    0x1000002103e00200000008001fc000410000010001e0000080000ffff,
    0x1000002103e00200000008002fc001410000000001e0000000002ffff,
    0x1000002103e00200000088000fc000490000000001e0000100000ffff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 544
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW544C (i : Fin 16) : ℕ :=
  (#[0x200012003f00004000100000fc000000040001081e20000100007fff,
          0x200012003f00004000100000fc000000040001101e00800100007fff,
          0x200012003f00004000100000fc000000040001201e00002100007fff,
          0x200012003f00004000100000fc000000040001401e00000101007fff,
          0x200012003f00004000100000fc000000040001801e00000104007fff,
          0x200012003f00004000100000fc000000050001001e00000100017fff,
          0x200012003f00004000100000fc000100040001001e00020100007fff,
          0x480006003e00840000002000fd000000000200001e00004000207fff,
          0x80000200be00400040000004fc402800000000001e02040000007fff,
          0x800002203e00400084000000fc008800004000001e82000000007fff,
          0x800042007e01400008000000fc040800000000001e02000008007fff,
          0x800082003e20401000000008fc000800000002001e02000000107fff,
          0x808402003e00400000000400fc000a20000000001e02000000047fff,
          0x1000002103e00200000008001fc000410000010001e0000080000ffff,
          0x1000002103e00200000008002fc001410000000001e0000000002ffff,
          0x1000002103e00200000088000fc000490000000001e0000100000ffff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 544
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW544Code (i : Fin 16) : ℕ :=
  (#[752, 746, 736, 395, 479, 59, 740, 275, 1168, 1468, 538, 244, 160, 20, 2, 21] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW544L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW544Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW544R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW544Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW544Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW544.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW544Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW544.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW544
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW544C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW544L
    candidate27Grouped4510Genus1ColumnBasis1MergedW544R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 560
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW560 : List ℕ :=
  [0x1000002103e00200001008000fc020410000000001e0008000000ffff,
    0x2000002403e48002400000000fc000000800080001e00010000207fff,
    0x200be00000040040014fc402040200000001e00040200007fff,
    0x200be00000042000104fc402000100100001e08040000007fff,
    0x200be00000160000004fc402002000400001e00040040007fff,
    0x201be00000040200004fc402000000044001e00040000087fff,
    0x2063e00030000000840fc300000080000001e00000020807fff,
    0x208be00000040400004fc402001008000001e00440000007fff,
    0x2203e00000084040010fc008040204000001e80000200007fff,
    0x2203e00000086000100fc008000104100001e88000000007fff,
    0x2203e000001a4000000fc008002004400001e80000040007fff,
    0x2213e00000084200000fc008000004044001e80000000087fff,
    0x2283e00000084400000fc00800100c000001e80400000007fff,
    0xa043e10008000001040fc210008000000001e00000080807fff,
    0x42007e01000008040010fc040040200000001e00000208007fff,
    0x42007e0100000a000100fc040000100100001e08000008007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 560
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW560C (i : Fin 16) : ℕ :=
  (#[0x1000002103e00200001008000fc020410000000001e0008000000ffff,
          0x2000002403e48002400000000fc000000800080001e00010000207fff,
          0x200be00000040040014fc402040200000001e00040200007fff,
          0x200be00000042000104fc402000100100001e08040000007fff,
          0x200be00000160000004fc402002000400001e00040040007fff,
          0x201be00000040200004fc402000000044001e00040000087fff,
          0x2063e00030000000840fc300000080000001e00000020807fff,
          0x208be00000040400004fc402001008000001e00440000007fff,
          0x2203e00000084040010fc008040204000001e80000200007fff,
          0x2203e00000086000100fc008000104100001e88000000007fff,
          0x2203e000001a4000000fc008002004400001e80000040007fff,
          0x2213e00000084200000fc008000004044001e80000000087fff,
          0x2283e00000084400000fc00800100c000001e80400000007fff,
          0xa043e10008000001040fc210008000000001e00000080807fff,
          0x42007e01000008040010fc040040200000001e00000208007fff,
          0x42007e0100000a000100fc040000100100001e08000008007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 560
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW560Code (i : Fin 16) : ℕ :=
  (#[28, 277, 783, 1170, 657, 195, 350, 1165, 796, 1552, 670, 208, 1342, 352, 522, 540] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW560L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW560Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW560R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW560Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW560Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW560.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW560Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW560.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW560
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW560C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW560L
    candidate27Grouped4510Genus1ColumnBasis1MergedW560R (by decide +kernel)

end Freely290
