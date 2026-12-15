/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped4510Genus1ColumnBasis1

/-! # Candidate 27 grouped 4510 genus 1 column basis 1 merged windows 768

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 768
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW768 : List ℕ :=
  [0x21042007e05080008004000fc040004000800001e00200008007fff,
    0x21082003e24081000004008fc000004000802001e00200000107fff,
    0x29402003e04080000004400fc000224000800001e00200000047fff,
    0x14000200be80000240000084fc482000020000001f00040000007fff,
    0x140002203e80000284000080fc088000024000001f80000000007fff,
    0x140042007e81000208000080fc0c0000020000001f00000008007fff,
    0x140082003ea0001200000088fc080000020002001f00000000107fff,
    0x148402003e80000200000480fc080220020000001f00000000047fff,
    0x20001200bf00004040100004fc402000040001001e00040100007fff,
    0x200012203f00004084100000fc008000044001001e80000100007fff,
    0x200052007f01004008100000fc040000040001001e00000108007fff,
    0x200092003f20005000100008fc000000040003001e00000100107fff,
    0x208412003f00004000100400fc000220040001001e00000100047fff,
    0x480006003e00840000042010fd000040200200001e00004200007fff,
    0x480006003e00840002002100fd000000100300001e08004000007fff,
    0x480006003e00840120002000fd000002000600001e00004040007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 768
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW768C (i : Fin 16) : ℕ :=
  (#[0x21042007e05080008004000fc040004000800001e00200008007fff,
          0x21082003e24081000004008fc000004000802001e00200000107fff,
          0x29402003e04080000004400fc000224000800001e00200000047fff,
          0x14000200be80000240000084fc482000020000001f00040000007fff,
          0x140002203e80000284000080fc088000024000001f80000000007fff,
          0x140042007e81000208000080fc0c0000020000001f00000008007fff,
          0x140082003ea0001200000088fc080000020002001f00000000107fff,
          0x148402003e80000200000480fc080220020000001f00000000047fff,
          0x20001200bf00004040100004fc402000040001001e00040100007fff,
          0x200012203f00004084100000fc008000044001001e80000100007fff,
          0x200052007f01004008100000fc040000040001001e00000108007fff,
          0x200092003f20005000100008fc000000040003001e00000100107fff,
          0x208412003f00004000100400fc000220040001001e00000100047fff,
          0x480006003e00840000042010fd000040200200001e00004200007fff,
          0x480006003e00840002002100fd000000100300001e08004000007fff,
          0x480006003e00840120002000fd000002000600001e00004040007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 768
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW768Code (i : Fin 16) : ℕ :=
  (#[534, 240, 156, 1175, 1721, 545, 251, 167, 741, 754, 521, 227, 143, 779, 1002, 653] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW768L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW768Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW768R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW768Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW768Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW768.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW768Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW768.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW768
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW768C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW768L
    candidate27Grouped4510Genus1ColumnBasis1MergedW768R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 784
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW784 : List ℕ :=
  [0x480006013e00840000202000fd000000000244001e00004000087fff,
    0x480006083e00840000402000fd000001008200001e00404000007fff,
    0x1000002123e00230000008800fc100410080000001e0000002000ffff,
    0x100000a103e10208000009000fc010418000000001e0000008000ffff,
    0x1002002103e02200800008200fc000410400020001e0000001000ffff,
    0x1004203103e00200000028000fe000410002000001e1000000000ffff,
    0x2000002403e48002400040010fc000040a00080001e00010200007fff,
    0x2000002403e48002402000100fc000000900180001e08010000007fff,
    0x2000002403e48002520000000fc000002800480001e00010040007fff,
    0x2000002413e48002400200000fc0000008000c4001e00010000087fff,
    0x2000002483e48002400400000fc000001808080001e00410000007fff,
    0x822023e00130010010800fc900000080008001e40000020007fff,
    0x82a003e10108010011000fc810008000008001e40000080007fff,
    0x2822003e02100810010200fc800000400028001e40000010007fff,
    0x4a23003e00100010030000fe800000002008001e50000000007fff,
    0x10102823e00030000800820fc104000081000001e00100020007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 784
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW784C (i : Fin 16) : ℕ :=
  (#[0x480006013e00840000202000fd000000000244001e00004000087fff,
          0x480006083e00840000402000fd000001008200001e00404000007fff,
          0x1000002123e00230000008800fc100410080000001e0000002000ffff,
          0x100000a103e10208000009000fc010418000000001e0000008000ffff,
          0x1002002103e02200800008200fc000410400020001e0000001000ffff,
          0x1004203103e00200000028000fe000410002000001e1000000000ffff,
          0x2000002403e48002400040010fc000040a00080001e00010200007fff,
          0x2000002403e48002402000100fc000000900180001e08010000007fff,
          0x2000002403e48002520000000fc000002800480001e00010040007fff,
          0x2000002413e48002400200000fc0000008000c4001e00010000087fff,
          0x2000002483e48002400400000fc000001808080001e00410000007fff,
          0x822023e00130010010800fc900000080008001e40000020007fff,
          0x82a003e10108010011000fc810008000008001e40000080007fff,
          0x2822003e02100810010200fc800000400028001e40000010007fff,
          0x4a23003e00100010030000fe800000002008001e50000000007fff,
          0x10102823e00030000800820fc104000081000001e00100020007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 784
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW784Code (i : Fin 16) : ℕ :=
  (#[191, 997, 14, 16, 13, 37, 781, 1086, 655, 193, 1081, 627, 711, 585, 1593, 617] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW784L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW784Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW784R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW784Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW784Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW784.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW784Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW784.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW784
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW784C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW784L
    candidate27Grouped4510Genus1ColumnBasis1MergedW784R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 800
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW800 : List ℕ :=
  [0x1010a803e10008000801020fc014008001000001e00100080007fff,
    0x12102803e02000800800220fc004000401020001e00100010007fff,
    0x14303803e00000000820020fe004000003000001e10100000007fff,
    0x21002023e040b0000004800fc100004080800001e00200020007fff,
    0x2100a003e14088000005000fc01000c000800001e00200080007fff,
    0x23002003e06080800004200fc000004400820001e00200010007fff,
    0x25203003e04080000024000fe000004002800001e10200000007fff,
    0x140002023e80030200000880fc1800000a0000001f00000020007fff,
    0x14000a003e90008200001080fc090008020000001f00000080007fff,
    0x142002003e82000a00000280fc080000420020001f00000010007fff,
    0x144203003e80000200020080fe080000022000001f10000000007fff,
    0x200012023f00034000100800fc1000000c0001001e00000120007fff,
    0x20001a003f1000c000101000fc010008040001001e00000180007fff,
    0x202012003f02004800100200fc000000440021001e00000110007fff,
    0x204213003f00004000120000fe000000042001001e10000100007fff,
    0x48000600be00840040002004fd402000000200001e00044000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 800
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW800C (i : Fin 16) : ℕ :=
  (#[0x1010a803e10008000801020fc014008001000001e00100080007fff,
          0x12102803e02000800800220fc004000401020001e00100010007fff,
          0x14303803e00000000820020fe004000003000001e10100000007fff,
          0x21002023e040b0000004800fc100004080800001e00200020007fff,
          0x2100a003e14088000005000fc01000c000800001e00200080007fff,
          0x23002003e06080800004200fc000004400820001e00200010007fff,
          0x25203003e04080000024000fe000004002800001e10200000007fff,
          0x140002023e80030200000880fc1800000a0000001f00000020007fff,
          0x14000a003e90008200001080fc090008020000001f00000080007fff,
          0x142002003e82000a00000280fc080000420020001f00000010007fff,
          0x144203003e80000200020080fe080000022000001f10000000007fff,
          0x200012023f00034000100800fc1000000c0001001e00000120007fff,
          0x20001a003f1000c000101000fc010008040001001e00000180007fff,
          0x202012003f02004800100200fc000000440021001e00000110007fff,
          0x204213003f00004000120000fe000000042001001e10000100007fff,
          0x48000600be00840040002004fd402000000200001e00044000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 800
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW800Code (i : Fin 16) : ℕ :=
  (#[701, 575, 1255, 618, 702, 576, 1297, 629, 713, 587, 1595, 605, 689, 563, 751, 993] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW800L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW800Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW800R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW800Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW800Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW800.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW800Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW800.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW800
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW800C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW800L
    candidate27Grouped4510Genus1ColumnBasis1MergedW800R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 816
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW816 : List ℕ :=
  [0x480006203e00840084002000fd008000004200001e80004000007fff,
    0x480046007e01840008002000fd040000000200001e00004008007fff,
    0x480086003e20841000002008fd000000000202001e00004000107fff,
    0x488406003e00840000002400fd000220000200001e00004000047fff,
    0x1000822103e00300010018000fc800410000008001e4000000000ffff,
    0x1010102903e00200000808020fc004410001000001e0010000000ffff,
    0x1021002103e0428000000c000fc000414000800001e0020000000ffff,
    0x1140002103e80200200008080fc080410020000001f0000000000ffff,
    0x1200012103f00204000108000fc000410040001001e0000010000ffff,
    0x200000240be48002440000004fc402000800080001e00050000007fff,
    0x2000002603e48002484000000fc008000804080001e80010000007fff,
    0x2000042407e49002408000000fc040000800080001e00010008007fff,
    0x2000082403e68003400000008fc000000800082001e00010000107fff,
    0x2008402403e48002400000400fc000220800080001e00010000047fff,
    0x10922803e00100010810020fc804000001008001e40100000007fff,
    0x21822003e04180010014000fc800004000808001e40200000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 816
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW816C (i : Fin 16) : ℕ :=
  (#[0x480006203e00840084002000fd008000004200001e80004000007fff,
          0x480046007e01840008002000fd040000000200001e00004008007fff,
          0x480086003e20841000002008fd000000000202001e00004000107fff,
          0x488406003e00840000002400fd000220000200001e00004000047fff,
          0x1000822103e00300010018000fc800410000008001e4000000000ffff,
          0x1010102903e00200000808020fc004410001000001e0010000000ffff,
          0x1021002103e0428000000c000fc000414000800001e0020000000ffff,
          0x1140002103e80200200008080fc080410020000001f0000000000ffff,
          0x1200012103f00204000108000fc000410040001001e0000010000ffff,
          0x200000240be48002440000004fc402000800080001e00050000007fff,
          0x2000002603e48002484000000fc008000804080001e80010000007fff,
          0x2000042407e49002408000000fc040000800080001e00010008007fff,
          0x2000082403e68003400000008fc000000800082001e00010000107fff,
          0x2008402403e48002400000400fc000220800080001e00010000047fff,
          0x10922803e00100010810020fc804000001008001e40100000007fff,
          0x21822003e04180010014000fc800004000808001e40200000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 816
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW816Code (i : Fin 16) : ℕ :=
  (#[1006, 527, 233, 149, 39, 29, 30, 41, 17, 1077, 1090, 529, 235, 151, 1257, 1299] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW816L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW816Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW816R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW816Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW816Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW816.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW816Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW816.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW816
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW816C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW816L
    candidate27Grouped4510Genus1ColumnBasis1MergedW816R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 832
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW832 : List ℕ :=
  [0x31102803e04080000804020fc004004001800001e00300000007fff,
    0x140822003e80100210010080fc880000020008001f40000000007fff,
    0x150102803e800002008000a0fc084000021000001f00100000007fff,
    0x161002003e84080200004080fc080004020800001f00200000007fff,
    0x200832003f00104010110000fc800000040009001e40000100007fff,
    0x210112803f00004000900020fc004000041001001e00100100007fff,
    0x221012003f04084000104000fc000004040801001e00200100007fff,
    0x340012003f80004200100080fc080000060001001f00000100007fff,
    0x480006023e00870000002800fd100000080200001e00004020007fff,
    0x48000e003e10848000003000fd010008000200001e00004080007fff,
    0x482006003e02840800002200fd000000400220001e00004010007fff,
    0x484207003e00840000022000ff000000002200001e10004000007fff,
    0x1480006103e00a4000000a000fd000410000200001e0000400000ffff,
    0x2000002423e48032400000800fc100000880080001e00010020007fff,
    0x200000a403e5800a400001000fc010008800080001e00010080007fff,
    0x2002002403e4a002c00000200fc000000c000a0001e00010010007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 832
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW832C (i : Fin 16) : ℕ :=
  (#[0x31102803e04080000804020fc004004001800001e00300000007fff,
          0x140822003e80100210010080fc880000020008001f40000000007fff,
          0x150102803e800002008000a0fc084000021000001f00100000007fff,
          0x161002003e84080200004080fc080004020800001f00200000007fff,
          0x200832003f00104010110000fc800000040009001e40000100007fff,
          0x210112803f00004000900020fc004000041001001e00100100007fff,
          0x221012003f04084000104000fc000004040801001e00200100007fff,
          0x340012003f80004200100080fc080000060001001f00000100007fff,
          0x480006023e00870000002800fd100000080200001e00004020007fff,
          0x48000e003e10848000003000fd010008000200001e00004080007fff,
          0x482006003e02840800002200fd000000400220001e00004010007fff,
          0x484207003e00840000022000ff000000002200001e10004000007fff,
          0x1480006103e00a4000000a000fd000410000200001e0000400000ffff,
          0x2000002423e48032400000800fc100000880080001e00010020007fff,
          0x200000a403e5800a400001000fc010008800080001e00010080007fff,
          0x2002002403e4a002c00000200fc000000c000a0001e00010010007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 832
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW832Code (i : Fin 16) : ℕ :=
  (#[1248, 1679, 1259, 1301, 753, 743, 744, 755, 611, 695, 569, 1003, 23, 613, 697, 571] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW832L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW832Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW832R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW832Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW832Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW832.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW832Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW832.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW832
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW832C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW832L
    candidate27Grouped4510Genus1ColumnBasis1MergedW832R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 848
in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW848 : List ℕ :=
  [0x2004203403e48002400020000fe000000802080001e10010000007fff,
    0x3000002503e48202400008000fc000410800080001e0001000000ffff,
    0x480826003e00940010012000fd800000000208001e40004000007fff,
    0x490106803e00840000802020fd004000001200001e00104000007fff,
    0x4a1006003e048c0000006000fd000004000a00001e00204000007fff,
    0x5c0006003e80840200002080fd080000020200001f00004000007fff,
    0x680016003f00844000102000fd000000040201001e00004100007fff,
    0x2000822403e48102410010000fc800000800088001e40010000007fff,
    0x2010102c03e48002400800020fc004000801080001e00110000007fff,
    0x2021002403e4c082400004000fc000004800880001e00210000007fff,
    0x2140002403ec8002600000080fc080000820080001f00010000007fff,
    0x2200012403f48006400100000fc000000840081001e00010100007fff,
    0x2480006403e48842400002000fd000000800280001e00014000007fff]
/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 848
c in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW848C (i : Fin 13) : ℕ :=
  (#[0x2004203403e48002400020000fe000000802080001e10010000007fff,
          0x3000002503e48202400008000fc000410800080001e0001000000ffff,
          0x480826003e00940010012000fd800000000208001e40004000007fff,
          0x490106803e00840000802020fd004000001200001e00104000007fff,
          0x4a1006003e048c0000006000fd000004000a00001e00204000007fff,
          0x5c0006003e80840200002080fd080000020200001f00004000007fff,
          0x680016003f00844000102000fd000000040201001e00004100007fff,
          0x2000822403e48102410010000fc800000800088001e40010000007fff,
          0x2010102c03e48002400800020fc004000801080001e00110000007fff,
          0x2021002403e4c082400004000fc000004800880001e00210000007fff,
          0x2140002403ec8002600000080fc080000820080001f00010000007fff,
          0x2200012403f48006400100000fc000000840081001e00010100007fff,
          0x2480006403e48842400002000fd000000800280001e00014000007fff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4510 genus 1 column basis 1 merged w 848
code in the genus calculation.
-/
def candidate27Grouped4510Genus1ColumnBasis1MergedW848Code (i : Fin 13) : ℕ :=
  (#[1087, 25, 1005, 995, 996, 1007, 737, 1089, 1079, 1080, 1091, 739, 991] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4510Genus1ColumnBasis1MergedW848L (i : Fin 13) : Fin 42 :=
  ⟨(candidate27Grouped4510Genus1ColumnBasis1MergedW848Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4510Genus1ColumnBasis1MergedW848R (i : Fin 13) : Fin 42 :=
  ⟨candidate27Grouped4510Genus1ColumnBasis1MergedW848Code i % 42,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW848Common :
    candidate27Grouped4510Genus1ColumnBasis1MergedW848.all
        (fun c ↦
          (candidate27Grouped4510Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped4510Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4510Genus1ColumnBasis1MergedW848Enough :
    candidate27Grouped4510Genus1ColumnBasis1MergedW848.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4510Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4510Genus1ColumnBasis1MergedW848
    candidate27Grouped4510Genus1ColumnBasis1Cols
    candidate27Grouped4510Genus1ColumnBasis1MergedW848C
    candidate27Grouped4510Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped4510Genus1ColumnBasis1Coords
    candidate27Grouped4510Genus1ColumnBasis1MergedW848L
    candidate27Grouped4510Genus1ColumnBasis1MergedW848R (by decide +kernel)

end Freely290
