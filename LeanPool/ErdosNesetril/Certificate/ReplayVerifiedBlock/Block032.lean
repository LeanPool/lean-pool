/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P016
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P018
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P020
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block032Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock032.B0003

/-! Check gluing witnesses and assemble the verified table for block 032. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock032.B0000 -/
section
/- ENReplay.Batches.GluingBlock032.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows000From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00069;v00091;v00091;v00074;v00269;v00100;v00304;v00328;v00092;v00363;v00074;v00269;v0009\
      2;v00363;v00100;v00304;v00328;v00524;v00540;v00540;v00540;v00540;v00070;v00446;v00092;v0\
      0363;v00092;v00363;v00422;v00575;v00540;v00610;v00634;v00658;v00575;v00634;v00540;v00610\
      \x3bv00658;v00677;v00693;v00693;v00693;v00693;v00717;v00092;v00364;v01991;v00100;v00305;\
      v01975;v00329;v01864;v01917;v02552;v02586;v02565;v02586;v02565;v02607;v00070;v00447;v020\
      12;v00092;v00364;v01991;v00092;v00364;v01991"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00069/m6465;v00091/m6465;v00091/m6467;v00074/m6467;v00269/m6471;v00100/m6465;v00304/m647\
      1;v00328/m6471;v00092/m6469;v00363/m6471;v00074/m6465;v00269/m6473;v00092/m6466;v00363/m\
      6473;v00100/m6467;v00304/m6473;v00328/m6473;v00524/m6475;v00540/m6475;v00540/m6476;v0054\
      0/m6477;v00540/m6478;v00070/m6465;v00446/m6479;v00092/m6465;v00363/m6479;v00092/m6467;v0\
      0363/m6480;v00422/m6479;v00575/m6481;v00540/m6481;v00610/m6481;v00634/m6481;v00658/m6481\
      \x3bv00575/m6485;v00634/m6485;v00540/m6485;v00610/m6485;v00658/m6485;v00677/m6489;v00693\
      /m6489;v00693/m6490;v00693/m6494;v00693/m6495;v00717/m6489;v00092/m6466;v00364/m6473;v01\
      991/m7627;v00100/m6467;v00305/m6473;v01975/m7627;v00329/m6473;v01864/m7627;v01917/m7627;\
      v02552/m6596;v02586/m6595;v02565/m6595;v02586/m6596;v02565/m6596;v02607/m6596;v00070/m64\
      65;v00447/m6479;v02012/m8031;v00092/m6465;v00364/m6479;v01991/m8031;v00092/m6467;v00364/\
      m6480;v01991/m8032"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 000 from column 000. -/
def Row000From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 69) : Prop := Row000From000Test j = true

theorem Row000From000Tail : ∀ j : Fin 69, Row000From000Claim j := by
  exact RowCheck000325.sound (fun j : Fin 69 => Row000From000Test j) (by checked_rfl)

theorem Row000From000Check : ∀ j : Fin 69, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 69) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v00069;v00091;v00100;v00304;v00074;v00269;v00328;v00092;v00363;v00092;v00363;v00070;v00446;v0\
    0092;v00363;v00422;v00540;v00575;v00610;v00634;v00658;v00092;v00363;v00074;v00269;v00100;v0030\
    4;v00328;v00540;v00524;v00540;v00540;v00540;v00634;v00575;v00540;v00658;v00610;v00693;v00677;v\
    00693;v00693;v00717;v00693;v00070;v00447;v02012;v00092;v00364;v01991;v00423;v01885;v01938;v025\
    86;v02717;v02641;v02738;v02675;v02751;v00092;v00364;v01991;v00074;v00270;v01954;v00100;v00305;\
    v01975"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00069/m6466;v00091/m6468;v00100/m6465;v00304/m6471;v00074/m6468;v00269/m6472;v00328/m6472;v0\
    0092/m6470;v00363/m6472;v00092/m6466;v00363/m6473;v00070/m6466;v00446/m6473;v00092/m6468;v0036\
    3/m6474;v00422/m6473;v00540/m6475;v00575/m6475;v00610/m6475;v00634/m6475;v00658/m6475;v00092/m\
    6465;v00363/m6479;v00074/m6466;v00269/m6479;v00100/m6468;v00304/m6479;v00328/m6479;v00540/m648\
    1;v00524/m6481;v00540/m6482;v00540/m6483;v00540/m6484;v00634/m6485;v00575/m6486;v00540/m6486;v\
    00658/m6487;v00610/m6486;v00693/m6489;v00677/m6491;v00693/m6493;v00693/m6496;v00717/m6491;v006\
    93/m6497;v00070/m6466;v00447/m6473;v02012/m7627;v00092/m6468;v00364/m6474;v01991/m7648;v00423/\
    m6473;v01885/m7627;v01938/m7627;v02586/m6595;v02717/m6595;v02641/m6595;v02738/m6596;v02675/m65\
    96;v02751/m6595;v00092/m6465;v00364/m6479;v01991/m8031;v00074/m6466;v00270/m6479;v01954/m8031;\
    v00100/m6468;v00305/m6479;v01975/m8031"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 001 from column 000. -/
def Row001From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 69) : Prop := Row001From000Test j = true

theorem Row001From000Tail : ∀ j : Fin 68, Row001From000Claim (indexAfter (n := 69) 1 j) := by
  exact RowCheck000325.sound (fun j : Fin 68 => Row001From000Test (indexAfter (n := 69) 1 j))
    (by checked_rfl)

theorem Row001From000Check : ∀ j : Fin 69, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 69) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows000From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00069;v00092;v00363;v00092;v00363;v00422;v00070;v00446;v00100;v00304;v00092;v00363;v00074;v\
    00269;v00328;v00540;v00634;v00658;v00575;v00610;v00092;v00363;v00100;v00304;v00074;v00269;v003\
    28;v00634;v00540;v00658;v00575;v00610;v00540;v00540;v00524;v00540;v00540;v00693;v00693;v00717;\
    v00677;v00693;v00693;v00092;v00364;v01991;v00074;v00270;v01954;v00329;v01864;v01917;v02586;v02\
    738;v02675;v02717;v02641;v02751;v00092;v00364;v01991;v00100;v00305;v01975;v00074;v00270;v01954"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00069/m6470;v00092/m6469;v00363/m6471;v00092/m6470;v00363/m6472;v00422/m6471;v00070/m6\
      470;v00446/m6471;v00100/m6467;v00304/m6473;v00092/m6468;v00363/m6474;v00074/m6470;v00269\
      /m6474;v00328/m6474;v00540/m6477;v00634/m6475;v00658/m6476;v00575/m6477;v00610/m6477;v00\
      092/m6467;v00363/m6480;v00100/m6468;v00304/m6479;v00074/m6469;v00269/m6480;v00328/m6480;\
      v00634/m6481;v00540/m6483;v00658/m6482;v00575/m6483;v00610/m6483;v00540/m6485;v00540/m64\
      86;v00524/m6485;v00540/m6487;v00540/m6488;v00693/m6494;v00693/m6496;v00717/m6492;v00677/\
      m6500;v00693/m6502;v00693/m6503;v00092/m6468;v00364/m6474;v01991/m7648;v00074/m6470;v002\
      70/m6474;v01954/m7648;v00329/m6474;v01864/m7648;v01917/m7648;v02586/m6596;v02738/m6596;v\
      02675/m6595;v02717/m6596;v02641/m6596;v02751/m6596;v00092/m6467;v00364/m6480;v01991/m803\
      2;v00100/m6468;v00305/m6479;v01975/m8031;v00074/m6469;v00270/m6480;v01954/m8032"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 002 from column 000. -/
def Row002From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 69) : Prop := Row002From000Test j = true

theorem Row002From000Tail : ∀ j : Fin 67, Row002From000Claim (indexAfter (n := 69) 2 j) := by
  exact RowCheck000325.sound (fun j : Fin 67 => Row002From000Test (indexAfter (n := 69) 2 j))
    (by checked_rfl)

theorem Row002From000Check : ∀ j : Fin 69, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 69) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v00078;v00289;v00106;v00317;v00348;v00093;v00383;v00084;v00279;v00101;v00373;v00101;v0\
      0308;v00338;v00530;v00560;v00560;v00550;v00550;v00075;v00450;v00101;v00373;v00096;v00367\
      \x3bv00426;v00595;v00560;v00623;v00644;v00664;v00579;v00638;v00544;v00611;v00659;v00683;\
      v00706;v00706;v00697;v00697;v00718;v00101;v00374;v01997;v00101;v00309;v01978;v00339;v018\
      70;v01923;v02559;v02601;v02580;v02596;v02575;v02614;v00075;v00451;v02015;v00101;v00374;v\
      01997;v00096;v00368;v01994"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00078/m6467;v00289/m6471;v00106/m6465;v00317/m6471;v00348/m6471;v00093/m6469;v00383/m\
      6471;v00084/m6465;v00279/m6473;v00101/m6466;v00373/m6473;v00101/m6469;v00308/m6474;v0033\
      8/m6473;v00530/m6477;v00560/m6475;v00560/m6476;v00550/m6477;v00550/m6478;v00075/m6467;v0\
      0450/m6480;v00101/m6465;v00373/m6479;v00096/m6467;v00367/m6480;v00426/m6480;v00595/m6481\
      \x3bv00560/m6481;v00623/m6481;v00644/m6483;v00664/m6484;v00579/m6485;v00638/m6485;v00544\
      /m6485;v00611/m6487;v00659/m6488;v00683/m6494;v00706/m6489;v00706/m6490;v00697/m6498;v00\
      697/m6499;v00718/m6505;v00101/m6466;v00374/m6473;v01997/m7627;v00101/m6469;v00309/m6474;\
      v01978/m7648;v00339/m6473;v01870/m7627;v01923/m7627;v02559/m6596;v02601/m6595;v02580/m65\
      95;v02596/m6596;v02575/m6596;v02614/m6596;v00075/m6467;v00451/m6480;v02015/m8032;v00101/\
      m6465;v00374/m6479;v01997/m8031;v00096/m6467;v00368/m6480;v01994/m8032"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 003 from column 000. -/
def Row003From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 69) : Prop := Row003From000Test j = true

theorem Row003From000Tail : ∀ j : Fin 66, Row003From000Claim (indexAfter (n := 69) 3 j) := by
  exact RowCheck000325.sound (fun j : Fin 66 => Row003From000Test (indexAfter (n := 69) 3 j))
    (by checked_rfl)

theorem Row003From000Check : ∀ j : Fin 69, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 69) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows000From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00876 v02420;v00317;v00892 v02449;v00904 v02436;v00383;v00925 v02461;v00279;v01107 v\
      02552;v00308;v01120 v02586;v00373;v01120 v02586;v01141 v02565;v01446 v02785;v01462 v0284\
      0;v01462 v02806;v01499 v02882;v01499 v02861;v00273;v01162 v02717;v00308;v01120 v02586;v0\
      0367;v01204 v02738;v01217 v02675;v01520 v02924;v01462 v02840;v01541 v02819;v01578 v03000\
      \x3bv01599 v02958;v02028 v03089;v02049 v03110;v02086 v03197;v02107 v03147;v02128 v03163;\
      v02276 v03335;v02292 v03356;v02292 v03286;v02324 v03443;v02324 v03393;v02345 v03409;v003\
      08;v01123 v02592;v05073 v06340 v09520 v12528;v00373;v01121 v02589;v05101 v06354 v09520 v\
      12528;v01142 v02568;v05087 v06228 v09513 v12521;v05094 v06305 v09527 v12538;v05490 v0771\
      1 v09612 v12830;v05504 v07717 v09631 v12843;v05497 v07723 v09619 v12836;v05525 v07743 v0\
      9645 v12855;v05518 v07730 v09638 v12849;v05532 v07736 v09652 v12861;v00273;v01165 v02723\
      \x3bv05108 v06361 v09574 v12566;v00308;v01123 v02592;v05073 v06340 v09520 v12528;v00367;\
      v01205 v02741;v05136 v06375 v09581 v12573"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00876/m6506 v02420/m6528;v00317/m6471;v00892/m6506 v02449/m6528;v00904/m6507 v02436/\
      m6529;v00383/m6471;v00925/m6506 v02461/m6528;v00279/m6471;v01107/m6512 v02552/m6535;v003\
      08/m6472;v01120/m6512 v02586/m6535;v00373/m6471;v01120/m6513 v02586/m6536;v01141/m6513 v\
      02565/m6536;v01446/m6514 v02785/m6537;v01462/m6514 v02840/m6537;v01462/m6515 v02806/m653\
      7;v01499/m6514 v02882/m6537;v01499/m6515 v02861/m6537;v00273/m6471;v01162/m6516 v02717/m\
      6539;v00308/m6471;v01120/m6516 v02586/m6539;v00367/m6471;v01204/m6516 v02738/m6539;v0121\
      7/m6516 v02675/m6540;v01520/m6518 v02924/m6541;v01462/m6518 v02840/m6542;v01541/m6518 v0\
      2819/m6541;v01578/m6518 v03000/m6541;v01599/m6518 v02958/m6541;v02028/m6520 v03089/m6543\
      \x3bv02049/m6520 v03110/m6543;v02086/m6520 v03197/m6543;v02107/m6520 v03147/m6543;v02128\
      /m6520 v03163/m6543;v02276/m6522 v03335/m6547;v02292/m6522 v03356/m6547;v02292/m6523 v03\
      286/m6547;v02324/m6522 v03443/m6547;v02324/m6523 v03393/m6547;v02345/m6522 v03409/m6547;\
      v00308/m6472;v01123/m6512 v02592/m6535;v05073/m7634 v06340/m7637 v09520/m7642 v12528/m76\
      47;v00373/m6471;v01121/m6513 v02589/m6536;v05101/m7634 v06354/m7637 v09520/m7659 v12528/\
      m7663;v01142/m6513 v02568/m6536;v05087/m7634 v06228/m7637 v09513/m7659 v12521/m7663;v050\
      94/m7634 v06305/m7637 v09527/m7642 v12538/m7647;v05490/m8033 v07711/m8035 v09612/m8038 v\
      12830/m8043;v05504/m8033 v07717/m8035 v09631/m8038 v12843/m8043;v05497/m8033 v07723/m803\
      6 v09619/m8038 v12836/m8044;v05525/m8033 v07743/m8035 v09645/m8038 v12855/m8043;v05518/m\
      8033 v07730/m8035 v09638/m8038 v12849/m8043;v05532/m8033 v07736/m8036 v09652/m8038 v1286\
      1/m8044;v00273/m6471;v01165/m6516 v02723/m6539;v05108/m8034 v06361/m8037 v09574/m8040 v1\
      2566/m8045;v00308/m6471;v01123/m6516 v02592/m6539;v05073/m8034 v06340/m8037 v09520/m804\
      0 v12528/m8045;v00367/m6471;v01205/m6517 v02741/m6540;v05136/m8034 v06375/m8037 v09581/m\
      8040 v12573/m8045"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 004 from column 000. -/
def Row004From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 69) : Prop := Row004From000Test j = true

theorem Row004From000Tail : ∀ j : Fin 65, Row004From000Claim (indexAfter (n := 69) 4 j) := by
  exact RowCheck000325.sound (fun j : Fin 65 => Row004From000Test (indexAfter (n := 69) 4 j))
    (by checked_rfl)

theorem Row004From000Check : ∀ j : Fin 69, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 69) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v00078;v00289;v00348;v00093;v00383;v00101;v00373;v00075;v00450;v00096;v00367;v00426;v0056\
    0;v00595;v00623;v00644;v00664;v00101;v00373;v00084;v00279;v00101;v00308;v00338;v00560;v00530;v\
    00560;v00550;v00550;v00638;v00579;v00544;v00659;v00611;v00706;v00683;v00706;v00697;v00718;v006\
    97;v00075;v00451;v02015;v00096;v00368;v01994;v00427;v01888;v01941;v02601;v02732;v02656;v02745;\
    v02685;v02766;v00101;v00374;v01997;v00084;v00280;v01960;v00101;v00309;v01978"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00078/m6468;v00289/m6472;v00348/m6472;v00093/m6470;v00383/m6472;v00101/m6466;v00373/m647\
    3;v00075/m6468;v00450/m6474;v00096/m6468;v00367/m6474;v00426/m6474;v00560/m6475;v00595/m6475;v\
    00623/m6475;v00644/m6477;v00664/m6478;v00101/m6465;v00373/m6479;v00084/m6466;v00279/m6479;v001\
    01/m6470;v00308/m6480;v00338/m6479;v00560/m6481;v00530/m6483;v00560/m6482;v00550/m6483;v00550/\
    m6484;v00638/m6485;v00579/m6486;v00544/m6486;v00659/m6487;v00611/m6488;v00706/m6489;v00683/m64\
    96;v00706/m6493;v00697/m6500;v00718/m6504;v00697/m6501;v00075/m6468;v00451/m6474;v02015/m7648;\
    v00096/m6468;v00368/m6474;v01994/m7648;v00427/m6474;v01888/m7648;v01941/m7648;v02601/m6595;v02\
    732/m6595;v02656/m6595;v02745/m6596;v02685/m6596;v02766/m6595;v00101/m6465;v00374/m6479;v01997\
    /m8031;v00084/m6466;v00280/m6479;v01960/m8031;v00101/m6470;v00309/m6480;v01978/m8032"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 005 from column 000. -/
def Row005From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 69) : Prop := Row005From000Test j = true

theorem Row005From000Tail : ∀ j : Fin 64, Row005From000Claim (indexAfter (n := 69) 5 j) := by
  exact RowCheck000325.sound (fun j : Fin 64 => Row005From000Test (indexAfter (n := 69) 5 j))
    (by checked_rfl)

theorem Row005From000Check : ∀ j : Fin 69, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 69) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows000From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00876 v02420;v00904 v02436;v00383;v00925 v02461;v00308;v01120 v02586;v00273;v0116\
      2 v02717;v00367;v01204 v02738;v01217 v02675;v01462 v02840;v01520 v02924;v01541 v02819;v0\
      1578 v03000;v01599 v02958;v00308;v01120 v02586;v00279;v01107 v02552;v00373;v01120 v02586\
      \x3bv01141 v02565;v01462 v02840;v01446 v02785;v01462 v02806;v01499 v02882;v01499 v02861;\
      v02049 v03110;v02028 v03089;v02086 v03197;v02128 v03163;v02107 v03147;v02292 v03356;v022\
      76 v03335;v02292 v03286;v02324 v03443;v02345 v03409;v02324 v03393;v00273;v01165 v02723;v\
      05108 v06361 v09574 v12566;v00367;v01205 v02741;v05136 v06375 v09581 v12573;v01220 v0267\
      8;v05122 v06235 v09553 v12559;v05129 v06312 v09586 v12578;v05504 v07717 v09631 v12843;v0\
      5581 v07749 v09666 v12929;v05546 v07755 v09624 v12887;v05602 v07775 v09699 v12941;v0559\
      5 v07762 v09692 v12935;v05609 v07768 v09678 v12947;v00308;v01123 v02592;v05073 v06340 v0\
      9520 v12528;v00279;v01108 v02555;v05066 v06333 v09508 v12516;v00373;v01121 v02589;v0510\
      1 v06354 v09520 v12528"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00876/m6508 v02420/m6533;v00904/m6509 v02436/m6534;v00383/m6472;v00925/m6508 v0246\
      1/m6533;v00308/m6472;v01120/m6512 v02586/m6535;v00273/m6472;v01162/m6512 v02717/m6535;v0\
      0367/m6472;v01204/m6512 v02738/m6535;v01217/m6512 v02675/m6536;v01462/m6514 v02840/m6537\
      \x3bv01520/m6514 v02924/m6538;v01541/m6514 v02819/m6538;v01578/m6514 v03000/m6538;v01599\
      /m6514 v02958/m6538;v00308/m6471;v01120/m6516 v02586/m6539;v00279/m6472;v01107/m6516 v02\
      552/m6539;v00373/m6472;v01120/m6517 v02586/m6540;v01141/m6517 v02565/m6540;v01462/m6518 \
      v02840/m6542;v01446/m6518 v02785/m6542;v01462/m6519 v02806/m6542;v01499/m6518 v02882/m65\
      42;v01499/m6519 v02861/m6542;v02049/m6520 v03110/m6543;v02028/m6521 v03089/m6544;v02086/\
      m6521 v03197/m6544;v02128/m6521 v03163/m6544;v02107/m6521 v03147/m6544;v02292/m6522 v033\
      56/m6547;v02276/m6524 v03335/m6548;v02292/m6527 v03286/m6548;v02324/m6524 v03443/m6548;v\
      02345/m6524 v03409/m6548;v02324/m6526 v03393/m6548;v00273/m6472;v01165/m6512 v02723/m653\
      5;v05108/m7634 v06361/m7637 v09574/m7642 v12566/m7647;v00367/m6472;v01205/m6513 v02741/m\
      6536;v05136/m7634 v06375/m7637 v09581/m7642 v12573/m7647;v01220/m6512 v02678/m6536;v0512\
      2/m7634 v06235/m7637 v09553/m7659 v12559/m7663;v05129/m7634 v06312/m7637 v09586/m7642 v1\
      2578/m7647;v05504/m8033 v07717/m8035 v09631/m8038 v12843/m8043;v05581/m8033 v07749/m803\
      5 v09666/m8039 v12929/m8043;v05546/m8033 v07755/m8036 v09624/m8039 v12887/m8044;v05602/m\
      8033 v07775/m8035 v09699/m8039 v12941/m8043;v05595/m8033 v07762/m8035 v09692/m8039 v1293\
      5/m8043;v05609/m8033 v07768/m8036 v09678/m8039 v12947/m8044;v00308/m6471;v01123/m6516 v0\
      2592/m6539;v05073/m8034 v06340/m8037 v09520/m8040 v12528/m8045;v00279/m6472;v01108/m651\
      7 v02555/m6540;v05066/m8034 v06333/m8037 v09508/m8040 v12516/m8045;v00373/m6472;v01121/m\
      6517 v02589/m6540;v05101/m8034 v06354/m8037 v09520/m8041 v12528/m8046"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 006 from column 000. -/
def Row006From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 69) : Prop := Row006From000Test j = true

theorem Row006From000Tail : ∀ j : Fin 63, Row006From000Claim (indexAfter (n := 69) 6 j) := by
  exact RowCheck000325.sound (fun j : Fin 63 => Row006From000Test (indexAfter (n := 69) 6 j))
    (by checked_rfl)

theorem Row006From000Check : ∀ j : Fin 69, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 69) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v00957 v02449;v00435;v00969 v02477;v00338;v01141 v02565;v00332;v01183 v02641;v0042\
      6;v01217 v02675;v01259 v02662;v01483 v02819;v01557 v02945;v01557 v02840;v01636 v02979;v0\
      1636 v02958;v00332;v01183 v02641;v00338;v01141 v02565;v00426;v01217 v02675;v01259 v02662\
      \x3bv01557 v02945;v01483 v02819;v01557 v02840;v01636 v02979;v01636 v02958;v02065 v03126;\
      v02065 v03126;v02165 v03246;v02181 v03176;v02181 v03176;v02308 v03372;v02308 v03372;v023\
      08 v03307;v02372 v03492;v02372 v03422;v02372 v03422;v00332;v01186 v02647;v05115 v06368 v\
      09541 v12549;v00426;v01218 v02681;v05164 v06389 v09553 v12559;v01260 v02665;v05150 v0624\
      2 v09548 v12556;v05157 v06319 v09560 v12559;v05511 v07723 v09624 v12836;v05588 v07755 v0\
      9673 v12887;v05553 v07788 v09631 v12881;v05630 v07815 v09685 v12901;v05623 v07794 v0967\
      8 v12894;v05637 v07808 v09692 v12915;v00332;v01186 v02647;v05115 v06368 v09541 v12549;v0\
      0338;v01144 v02571;v05080 v06347 v09513 v12521;v00426;v01218 v02681;v05164 v06389 v0955\
      3 v12559"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00957/m6506 v02449/m6530;v00435/m6471;v00969/m6506 v02477/m6530;v00338/m6471;v011\
      41/m6512 v02565/m6535;v00332/m6472;v01183/m6512 v02641/m6535;v00426/m6472;v01217/m6513 v\
      02675/m6535;v01259/m6512 v02662/m6535;v01483/m6514 v02819/m6537;v01557/m6514 v02945/m653\
      7;v01557/m6515 v02840/m6538;v01636/m6514 v02979/m6537;v01636/m6515 v02958/m6537;v00332/m\
      6471;v01183/m6516 v02641/m6539;v00338/m6472;v01141/m6516 v02565/m6539;v00426/m6471;v0121\
      7/m6517 v02675/m6539;v01259/m6516 v02662/m6539;v01557/m6518 v02945/m6542;v01483/m6518 v0\
      2819/m6542;v01557/m6519 v02840/m6541;v01636/m6518 v02979/m6542;v01636/m6519 v02958/m6542\
      \x3bv02065/m6520 v03126/m6543;v02065/m6521 v03126/m6544;v02165/m6520 v03246/m6543;v02181\
      /m6520 v03176/m6545;v02181/m6521 v03176/m6546;v02308/m6522 v03372/m6547;v02308/m6524 v03\
      372/m6548;v02308/m6525 v03307/m6547;v02372/m6522 v03492/m6547;v02372/m6523 v03422/m6549;\
      v02372/m6527 v03422/m6550;v00332/m6472;v01186/m6512 v02647/m6535;v05115/m7634 v06368/m76\
      37 v09541/m7642 v12549/m7647;v00426/m6472;v01218/m6513 v02681/m6535;v05164/m7634 v06389/\
      m7637 v09553/m7642 v12559/m7647;v01260/m6513 v02665/m6536;v05150/m7634 v06242/m7637 v095\
      48/m7642 v12556/m7647;v05157/m7634 v06319/m7637 v09560/m7642 v12559/m8042;v05511/m8033 v\
      07723/m8035 v09624/m8038 v12836/m8043;v05588/m8033 v07755/m8035 v09673/m8038 v12887/m804\
      3;v05553/m8033 v07788/m8035 v09631/m8039 v12881/m8043;v05630/m8033 v07815/m8035 v09685/m\
      8038 v12901/m8043;v05623/m8033 v07794/m8035 v09678/m8038 v12894/m8043;v05637/m8033 v0780\
      8/m8035 v09692/m8038 v12915/m8043;v00332/m6471;v01186/m6516 v02647/m6539;v05115/m8034 v0\
      6368/m8037 v09541/m8040 v12549/m8045;v00338/m6472;v01144/m6516 v02571/m6539;v05080/m803\
      4 v06347/m8037 v09513/m8040 v12521/m8045;v00426/m6471;v01218/m6517 v02681/m6539;v05164/m\
      8034 v06389/m8037 v09553/m8040 v12559/m8045"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 007 from column 000. -/
def Row007From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 69) : Prop := Row007From000Test j = true

theorem Row007From000Tail : ∀ j : Fin 62, Row007From000Claim (indexAfter (n := 69) 7 j) := by
  exact RowCheck000325.sound (fun j : Fin 62 => Row007From000Test (indexAfter (n := 69) 7 j))
    (by checked_rfl)

theorem Row007From000Check : ∀ j : Fin 69, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 69) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows008From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00071;v00459;v00101;v00308;v00096;v00367;v00075;v00273;v00332;v00550;v00644;v00664;v0\
    0585;v00616;v00096;v00367;v00101;v00308;v00075;v00273;v00332;v00644;v00550;v00664;v00585;v0061\
    6;v00544;v00544;v00525;v00541;v00541;v00697;v00697;v00718;v00678;v00694;v00694;v00096;v00368;v\
    01994;v00075;v00274;v01957;v00333;v01867;v01920;v02596;v02745;v02690;v02727;v02651;v02761;v000\
    96;v00368;v01994;v00101;v00309;v01978;v00075;v00274;v01957"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00071/m6470;v00459/m6471;v00101/m6469;v00308/m6474;v00096/m6468;v00367/m6474;v00075/m\
    6470;v00273/m6474;v00332/m6474;v00550/m6477;v00644/m6477;v00664/m6477;v00585/m6477;v00616/m647\
    7;v00096/m6467;v00367/m6480;v00101/m6470;v00308/m6480;v00075/m6469;v00273/m6480;v00332/m6480;v\
    00644/m6483;v00550/m6483;v00664/m6483;v00585/m6483;v00616/m6483;v00544/m6485;v00544/m6486;v005\
    25/m6487;v00541/m6487;v00541/m6488;v00697/m6498;v00697/m6500;v00718/m6503;v00678/m6503;v00694/\
    m6502;v00694/m6503;v00096/m6468;v00368/m6474;v01994/m7648;v00075/m6470;v00274/m6474;v01957/m76\
    48;v00333/m6474;v01867/m7648;v01920/m7648;v02596/m6596;v02745/m6596;v02690/m6595;v02727/m6596;\
    v02651/m6596;v02761/m6596;v00096/m6467;v00368/m6480;v01994/m8032;v00101/m6470;v00309/m6480;v01\
    978/m8032;v00075/m6469;v00274/m6480;v01957/m8032"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 008 from column 000. -/
def Row008From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 69) : Prop := Row008From000Test j = true

theorem Row008From000Tail : ∀ j : Fin 61, Row008From000Claim (indexAfter (n := 69) 8 j) := by
  exact RowCheck000325.sound (fun j : Fin 61 => Row008From000Test (indexAfter (n := 69) 8 j))
    (by checked_rfl)

theorem Row008From000Check : ∀ j : Fin 69, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 69) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v00985 v02493;v00373;v01120 v02586;v00367;v01204 v02738;v00450;v01162 v02717;v01\
      183 v02641;v01499 v02882;v01578 v03000;v01599 v02903;v01657 v03055;v01678 v03034;v00367;\
      v01204 v02738;v00373;v01120 v02586;v00450;v01162 v02717;v01183 v02641;v01578 v03000;v014\
      99 v02882;v01599 v02903;v01657 v03055;v01678 v03034;v02086 v03197;v02086 v03197;v02202 v\
      03262;v02218 v03197;v02218 v03197;v02324 v03443;v02324 v03443;v02345 v03323;v02388 v0350\
      8;v02404 v03443;v02404 v03443;v00367;v01205 v02741;v05136 v06375 v09581 v12573;v00450;v0\
      1163 v02720;v05206 v06396 v09574 v12566;v01184 v02644;v05185 v06249 v09541 v12549;v0519\
      9 v06326 v09593 v12582;v05525 v07743 v09645 v12855;v05602 v07775 v09699 v12941;v05567 v0\
      7815 v09659 v12901;v05665 v07861 v09732 v12985;v05651 v07835 v09713 v12966;v05672 v0785\
      4 v09725 v12991;v00367;v01205 v02741;v05136 v06375 v09581 v12573;v00373;v01121 v02589;v0\
      5101 v06354 v09520 v12528;v00450;v01163 v02720;v05206 v06396 v09574 v12566"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00985/m6506 v02493/m6528;v00373/m6471;v01120/m6513 v02586/m6536;v00367/m6472;v0\
      1204/m6512 v02738/m6535;v00450/m6472;v01162/m6513 v02717/m6536;v01183/m6513 v02641/m6536\
      \x3bv01499/m6514 v02882/m6537;v01578/m6514 v03000/m6538;v01599/m6515 v02903/m6538;v01657\
      /m6514 v03055/m6537;v01678/m6514 v03034/m6537;v00367/m6471;v01204/m6516 v02738/m6539;v00\
      373/m6472;v01120/m6517 v02586/m6540;v00450/m6471;v01162/m6517 v02717/m6540;v01183/m6517 \
      v02641/m6540;v01578/m6518 v03000/m6541;v01499/m6518 v02882/m6542;v01599/m6519 v02903/m65\
      41;v01657/m6518 v03055/m6542;v01678/m6518 v03034/m6542;v02086/m6520 v03197/m6543;v02086/\
      m6521 v03197/m6544;v02202/m6520 v03262/m6543;v02218/m6520 v03197/m6545;v02218/m6521 v031\
      97/m6546;v02324/m6522 v03443/m6547;v02324/m6524 v03443/m6548;v02345/m6525 v03323/m6547;v\
      02388/m6522 v03508/m6547;v02404/m6522 v03443/m6549;v02404/m6524 v03443/m6550;v00367/m647\
      2;v01205/m6513 v02741/m6536;v05136/m7634 v06375/m7637 v09581/m7642 v12573/m7647;v00450/m\
      6472;v01163/m6513 v02720/m6536;v05206/m7634 v06396/m7637 v09574/m7659 v12566/m7663;v0118\
      4/m6513 v02644/m6536;v05185/m7634 v06249/m7637 v09541/m7659 v12549/m7663;v05199/m7634 v0\
      6326/m7637 v09593/m7659 v12582/m7663;v05525/m8033 v07743/m8035 v09645/m8038 v12855/m8043\
      \x3bv05602/m8033 v07775/m8035 v09699/m8039 v12941/m8043;v05567/m8033 v07815/m8036 v09659\
      /m8039 v12901/m8044;v05665/m8033 v07861/m8035 v09732/m8038 v12985/m8043;v05651/m8033 v07\
      835/m8035 v09713/m8038 v12966/m8043;v05672/m8033 v07854/m8036 v09725/m8039 v12991/m8044;\
      v00367/m6471;v01205/m6517 v02741/m6540;v05136/m8034 v06375/m8037 v09581/m8040 v12573/m80\
      45;v00373/m6472;v01121/m6517 v02589/m6540;v05101/m8034 v06354/m8037 v09520/m8041 v12528/\
      m8046;v00450/m6471;v01163/m6517 v02720/m6540;v05206/m8034 v06396/m8037 v09574/m8041 v125\
      66/m8046"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 009 from column 000. -/
def Row009From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 69) : Prop := Row009From000Test j = true

theorem Row009From000Tail : ∀ j : Fin 60, Row009From000Claim (indexAfter (n := 69) 9 j) := by
  exact RowCheck000325.sound (fun j : Fin 60 => Row009From000Test (indexAfter (n := 69) 9 j))
    (by checked_rfl)

theorem Row009From000Check : ∀ j : Fin 69, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 69) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows008From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00078;v00289;v00093;v00383;v00106;v00317;v00348;v00530;v00550;v00550;v00560;v0\
      0560;v00075;v00450;v00096;v00367;v00101;v00373;v00426;v00579;v00544;v00611;v00638;v00659\
      \x3bv00595;v00644;v00560;v00623;v00664;v00683;v00697;v00697;v00706;v00706;v00718;v00093;\
      v00384;v02001;v00106;v00318;v01982;v00349;v01874;v01927;v02559;v02596;v02575;v02601;v025\
      80;v02614;v00075;v00451;v02015;v00096;v00368;v01994;v00101;v00374;v01997"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00078/m6465;v00289/m6473;v00093/m6466;v00383/m6473;v00106/m6467;v00317/m6473;v\
      00348/m6473;v00530/m6475;v00550/m6475;v00550/m6476;v00560/m6477;v00560/m6478;v00075/m646\
      5;v00450/m6479;v00096/m6465;v00367/m6479;v00101/m6467;v00373/m6480;v00426/m6479;v00579/m\
      6481;v00544/m6481;v00611/m6482;v00638/m6481;v00659/m6484;v00595/m6485;v00644/m6486;v0056\
      0/m6485;v00623/m6485;v00664/m6488;v00683/m6489;v00697/m6491;v00697/m6492;v00706/m6494;v0\
      0706/m6495;v00718/m6501;v00093/m6466;v00384/m6473;v02001/m7627;v00106/m6467;v00318/m6473\
      \x3bv01982/m7627;v00349/m6473;v01874/m7627;v01927/m7627;v02559/m6595;v02596/m6595;v02575\
      /m6595;v02601/m6596;v02580/m6596;v02614/m6595;v00075/m6465;v00451/m6479;v02015/m8031;v00\
      096/m6465;v00368/m6479;v01994/m8031;v00101/m6467;v00374/m6480;v01997/m8032"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 010 from column 000. -/
def Row010From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 69) : Prop := Row010From000Test j = true

theorem Row010From000Tail : ∀ j : Fin 59, Row010From000Claim (indexAfter (n := 69) 10 j) := by
  exact RowCheck000325.sound (fun j : Fin 59 => Row010From000Test (indexAfter (n := 69) 10 j))
    (by checked_rfl)

theorem Row010From000Check : ∀ j : Fin 69, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 69) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v00876 v02420;v00383;v00925 v02461;v00317;v00892 v02449;v00904 v02436;v01446 v\
      02785;v01499 v02882;v01499 v02861;v01462 v02840;v01462 v02806;v00273;v01162 v02717;v0036\
      7;v01204 v02738;v00308;v01120 v02586;v01217 v02675;v02028 v03089;v02086 v03197;v02107 v0\
      3147;v02049 v03110;v02128 v03163;v01520 v02924;v01578 v03000;v01462 v02840;v01541 v02819\
      \x3bv01599 v02958;v02276 v03335;v02324 v03443;v02324 v03393;v02292 v03356;v02292 v03286;\
      v02345 v03409;v00383;v00926 v02464;v04809 v06182 v07240 v12353;v00317;v00893 v02452;v047\
      89 v06169 v07221 v12348;v00907 v02440;v04757 v06087 v07226 v12341;v04802 v06143 v07233 v\
      12365;v05490 v09612 v07711 v12830;v05525 v09645 v07743 v12855;v05518 v09638 v07730 v1284\
      9;v05504 v09631 v07717 v12843;v05497 v09619 v07723 v12836;v05532 v09652 v07736 v12861;v0\
      0273;v01165 v02723;v05108 v06361 v09574 v12566;v00367;v01205 v02741;v05136 v06375 v0958\
      1 v12573;v00308;v01123 v02592;v05073 v06340 v09520 v12528"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00876/m6576 v02420/m6597;v00383/m6473;v00925/m6576 v02461/m6597;v00317/m6473;v0089\
    2/m6576 v02449/m6597;v00904/m6577 v02436/m6598;v01446/m6580 v02785/m6602;v01499/m6580 v02882/m\
    6602;v01499/m6581 v02861/m6602;v01462/m6580 v02840/m6602;v01462/m6581 v02806/m6602;v00273/m647\
    3;v01162/m6582 v02717/m6604;v00367/m6473;v01204/m6582 v02738/m6604;v00308/m6473;v01120/m6582 v\
    02586/m6604;v01217/m6582 v02675/m6605;v02028/m6584 v03089/m6606;v02086/m6584 v03197/m6606;v021\
    07/m6584 v03147/m6606;v02049/m6584 v03110/m6606;v02128/m6584 v03163/m6606;v01520/m6586 v02924/\
    m6610;v01578/m6586 v03000/m6610;v01462/m6586 v02840/m6611;v01541/m6586 v02819/m6610;v01599/m65\
    86 v02958/m6610;v02276/m6588 v03335/m6612;v02324/m6588 v03443/m6612;v02324/m6589 v03393/m6612;\
    v02292/m6588 v03356/m6612;v02292/m6589 v03286/m6612;v02345/m6588 v03409/m6612;v00383/m6473;v00\
    926/m6576 v02464/m6597;v04809/m7654 v06182/m7656 v07240/m7660 v12353/m7664;v00317/m6473;v00893\
    /m6576 v02452/m6597;v04789/m7654 v06169/m7656 v07221/m7660 v12348/m7664;v00907/m6577 v02440/m6\
    598;v04757/m7654 v06087/m7656 v07226/m8012 v12341/m8013;v04802/m7654 v06143/m7656 v07233/m801\
    2 v12365/m8013;v05490/m7320 v09612/m8050 v07711/m7326 v12830/m8060;v05525/m7320 v09645/m8050 v\
    07743/m7326 v12855/m8060;v05518/m7320 v09638/m8050 v07730/m7326 v12849/m8060;v05504/m7320 v096\
    31/m8050 v07717/m7326 v12843/m8060;v05497/m7320 v09619/m8050 v07723/m8055 v12836/m8061;v05532/\
    m7320 v09652/m8050 v07736/m8055 v12861/m8061;v00273/m6473;v01165/m6582 v02723/m6604;v05108/m80\
    48 v06361/m8052 v09574/m8056 v12566/m8062;v00367/m6473;v01205/m6583 v02741/m6605;v05136/m8048 \
    v06375/m8052 v09581/m8056 v12573/m8062;v00308/m6473;v01123/m6582 v02592/m6604;v05073/m8048 v06\
    340/m8052 v09520/m8056 v12528/m8062"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 011 from column 000. -/
def Row011From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 69) : Prop := Row011From000Test j = true

theorem Row011From000Tail : ∀ j : Fin 58, Row011From000Claim (indexAfter (n := 69) 11 j) := by
  exact RowCheck000325.sound (fun j : Fin 58 => Row011From000Test (indexAfter (n := 69) 11 j))
    (by checked_rfl)

theorem Row011From000Check : ∀ j : Fin 69, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 69) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock032.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows008From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v00071;v00459;v00093;v00383;v00435;v00550;v00585;v00616;v00644;v00664;v00096;v0036\
    7;v00075;v00273;v00101;v00308;v00332;v00544;v00525;v00541;v00544;v00541;v00644;v00585;v00550;v\
    00664;v00616;v00697;v00678;v00694;v00697;v00718;v00694;v00071;v00460;v02019;v00093;v00384;v020\
    01;v00436;v01892;v01945;v02596;v02727;v02651;v02745;v02690;v02761;v00096;v00368;v01994;v00075;\
    v00274;v01957;v00101;v00309;v01978"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v00071/m6466;v00459/m6473;v00093/m6468;v00383/m6474;v00435/m6473;v00550/m6475;v005\
    85/m6475;v00616/m6475;v00644/m6475;v00664/m6475;v00096/m6465;v00367/m6479;v00075/m6466;v00273/\
    m6479;v00101/m6468;v00308/m6479;v00332/m6479;v00544/m6481;v00525/m6482;v00541/m6482;v00544/m64\
    83;v00541/m6484;v00644/m6486;v00585/m6486;v00550/m6486;v00664/m6486;v00616/m6486;v00697/m6491;\
    v00678/m6574;v00694/m6493;v00697/m6496;v00718/m6574;v00694/m6497;v00071/m6466;v00460/m6473;v02\
    019/m7627;v00093/m6468;v00384/m6474;v02001/m7648;v00436/m6473;v01892/m7627;v01945/m7627;v02596\
    /m6595;v02727/m6595;v02651/m6595;v02745/m6595;v02690/m6596;v02761/m6595;v00096/m6465;v00368/m6\
    479;v01994/m8031;v00075/m6466;v00274/m6479;v01957/m8031;v00101/m6468;v00309/m6479;v01978/m8031"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 69) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 57, Row012From000Claim (indexAfter (n := 69) 12 j) := by
  exact RowCheck000325.sound (fun j : Fin 57 => Row012From000Test (indexAfter (n := 69) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 69, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 69) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v00985 v02493;v00383;v00925 v02461;v00969 v02477;v01499 v02882;v01657 v03055\
      \x3bv01678 v03034;v01578 v03000;v01599 v02903;v00367;v01204 v02738;v00450;v01162 v02717;\
      v00373;v01120 v02586;v01183 v02641;v02086 v03197;v02202 v03262;v02218 v03197;v02086 v031\
      97;v02218 v03197;v01578 v03000;v01657 v03055;v01499 v02882;v01599 v02903;v01678 v03034;v\
      02324 v03443;v02388 v03508;v02404 v03443;v02324 v03443;v02345 v03323;v02404 v03443;v0045\
      9;v00986 v02496;v04846 v06201 v07292 v12407;v00383;v00926 v02464;v04809 v06182 v07240 v1\
      2353;v00972 v02484;v04776 v06100 v07269 v12383;v04840 v06156 v07286 v12417;v05525 v0964\
      5 v07743 v12855;v05665 v09732 v07861 v12985;v05651 v09713 v07835 v12966;v05602 v09699 v0\
      7775 v12941;v05567 v09659 v07815 v12901;v05672 v09725 v07854 v12991;v00367;v01205 v02741\
      \x3bv05136 v06375 v09581 v12573;v00450;v01163 v02720;v05206 v06396 v09574 v12566;v00373;\
      v01121 v02589;v05101 v06354 v09520 v12528"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v00985/m6576 v02493/m6597;v00383/m6474;v00925/m6578 v02461/m6600;v00969/m657\
      7 v02477/m6599;v01499/m6580 v02882/m6602;v01657/m6580 v03055/m6602;v01678/m6580 v03034/m\
      6602;v01578/m6580 v03000/m6603;v01599/m6581 v02903/m6603;v00367/m6473;v01204/m6582 v0273\
      8/m6604;v00450/m6473;v01162/m6583 v02717/m6605;v00373/m6474;v01120/m6583 v02586/m6605;v0\
      1183/m6583 v02641/m6605;v02086/m6584 v03197/m6606;v02202/m6584 v03262/m6606;v02218/m658\
      4 v03197/m6607;v02086/m6585 v03197/m6608;v02218/m6585 v03197/m6609;v01578/m6586 v03000/m\
      6610;v01657/m6586 v03055/m6611;v01499/m6586 v02882/m6611;v01599/m6587 v02903/m6610;v0167\
      8/m6586 v03034/m6611;v02324/m6588 v03443/m6612;v02388/m6588 v03508/m6612;v02404/m6588 v0\
      3443/m6613;v02324/m6590 v03443/m6614;v02345/m6591 v03323/m6612;v02404/m6590 v03443/m6615\
      \x3bv00459/m6473;v00986/m6576 v02496/m6597;v04846/m7654 v06201/m7656 v07292/m7660 v12407\
      /m7664;v00383/m6474;v00926/m6578 v02464/m6600;v04809/m8047 v06182/m8049 v07240/m8053 v12\
      353/m8058;v00972/m6577 v02484/m6599;v04776/m7654 v06100/m7656 v07269/m8012 v12383/m8013;\
      v04840/m7654 v06156/m7656 v07286/m8012 v12417/m8013;v05525/m7320 v09645/m8050 v07743/m73\
      26 v12855/m8060;v05665/m7320 v09732/m8050 v07861/m7326 v12985/m8060;v05651/m7320 v09713/\
      m8050 v07835/m7326 v12966/m8060;v05602/m7320 v09699/m8051 v07775/m7326 v12941/m8060;v055\
      67/m7320 v09659/m8051 v07815/m8055 v12901/m8061;v05672/m7320 v09725/m8051 v07854/m8055 v\
      12991/m8061;v00367/m6473;v01205/m6583 v02741/m6605;v05136/m8048 v06375/m8052 v09581/m805\
      6 v12573/m8062;v00450/m6473;v01163/m6583 v02720/m6605;v05206/m8048 v06396/m8052 v09574/m\
      8057 v12566/m8063;v00373/m6474;v01121/m6583 v02589/m6605;v05101/m8048 v06354/m8052 v0952\
      0/m8057 v12528/m8063"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 69) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 56, Row013From000Claim (indexAfter (n := 69) 13 j) := by
  exact RowCheck000325.sound (fun j : Fin 56 => Row013From000Test (indexAfter (n := 69) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 69, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 69) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows008From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v00078;v00289;v00348;v00560;v00644;v00664;v00595;v00623;v00101;v00373;v0010\
      1;v00308;v00084;v00279;v00338;v00638;v00544;v00659;v00579;v00611;v00560;v00550;v00530;v0\
      0560;v00550;v00706;v00697;v00718;v00683;v00706;v00697;v00093;v00384;v02001;v00078;v00290\
      \x3bv01964;v00349;v01874;v01927;v02601;v02745;v02685;v02732;v02656;v02766;v00101;v00374;\
      v01997;v00101;v00309;v01978;v00084;v00280;v01960"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v00078/m6470;v00289/m6474;v00348/m6474;v00560/m6477;v00644/m6475;v00664/m6476;v0\
    0595/m6477;v00623/m6477;v00101/m6467;v00373/m6480;v00101/m6468;v00308/m6479;v00084/m6470;v0027\
    9/m6480;v00338/m6480;v00638/m6481;v00544/m6483;v00659/m6482;v00579/m6483;v00611/m6484;v00560/m\
    6485;v00550/m6486;v00530/m6486;v00560/m6487;v00550/m6488;v00706/m6494;v00697/m6496;v00718/m649\
    3;v00683/m6500;v00706/m6502;v00697/m6575;v00093/m6468;v00384/m6474;v02001/m7648;v00078/m6470;v\
    00290/m6474;v01964/m7648;v00349/m6474;v01874/m7648;v01927/m7648;v02601/m6596;v02745/m6595;v026\
    85/m6595;v02732/m6596;v02656/m6596;v02766/m6596;v00101/m6467;v00374/m6480;v01997/m8032;v00101/\
    m6468;v00309/m6479;v01978/m8031;v00084/m6470;v00280/m6480;v01960/m8032"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 69) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 55, Row014From000Claim (indexAfter (n := 69) 14 j) := by
  exact RowCheck000325.sound (fun j : Fin 55 => Row014From000Test (indexAfter (n := 69) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 69, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 69) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v00876 v02420;v00904 v02436;v01462 v02840;v01578 v03000;v01599 v02958;v01520 v0\
    2924;v01541 v02819;v00308;v01120 v02586;v00373;v01120 v02586;v00279;v01107 v02552;v01141 v0256\
    5;v02049 v03110;v02086 v03197;v02128 v03163;v02028 v03089;v02107 v03147;v01462 v02840;v01499 v\
    02882;v01446 v02785;v01462 v02806;v01499 v02861;v02292 v03356;v02324 v03443;v02345 v03409;v022\
    76 v03335;v02292 v03286;v02324 v03393;v00383;v00926 v02464;v04809 v06182 v07240 v12353;v00289;\
    v00877 v02423;v04782 v06162 v07215 v12335;v00907 v02440;v04757 v06087 v07226 v12341;v04802 v06\
    143 v07233 v12365;v05504 v09631 v07717 v12843;v05602 v09699 v07775 v12941;v05595 v09692 v0776\
    2 v12935;v05581 v09666 v07749 v12929;v05546 v09624 v07755 v12887;v05609 v09678 v07768 v12947;v\
    00308;v01123 v02592;v05073 v06340 v09520 v12528;v00373;v01121 v02589;v05101 v06354 v09520 v125\
    28;v00279;v01108 v02555;v05066 v06333 v09508 v12516"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v00876/m6578 v02420/m6600;v00904/m6579 v02436/m6601;v01462/m6580 v02840/m6\
      602;v01578/m6580 v03000/m6603;v01599/m6580 v02958/m6603;v01520/m6580 v02924/m6603;v01541\
      /m6580 v02819/m6603;v00308/m6473;v01120/m6582 v02586/m6604;v00373/m6474;v01120/m6583 v02\
      586/m6605;v00279/m6474;v01107/m6582 v02552/m6604;v01141/m6583 v02565/m6605;v02049/m6584 \
      v03110/m6606;v02086/m6585 v03197/m6608;v02128/m6585 v03163/m6608;v02028/m6585 v03089/m66\
      08;v02107/m6585 v03147/m6608;v01462/m6586 v02840/m6611;v01499/m6586 v02882/m6611;v01446/\
      m6586 v02785/m6611;v01462/m6587 v02806/m6611;v01499/m6587 v02861/m6611;v02292/m6588 v033\
      56/m6612;v02324/m6590 v03443/m6614;v02345/m6590 v03409/m6614;v02276/m6590 v03335/m6614;v\
      02292/m6593 v03286/m6614;v02324/m6592 v03393/m6614;v00383/m6474;v00926/m6578 v02464/m660\
      0;v04809/m8047 v06182/m8049 v07240/m8053 v12353/m8058;v00289/m6474;v00877/m6578 v02423/m\
      6600;v04782/m8047 v06162/m8049 v07215/m8053 v12335/m8058;v00907/m6579 v02440/m6601;v0475\
      7/m8047 v06087/m8049 v07226/m8054 v12341/m8059;v04802/m8047 v06143/m8049 v07233/m8054 v1\
      2365/m8059;v05504/m7320 v09631/m8050 v07717/m7326 v12843/m8060;v05602/m7320 v09699/m805\
      1 v07775/m7326 v12941/m8060;v05595/m7320 v09692/m8051 v07762/m7326 v12935/m8060;v05581/m\
      7320 v09666/m8051 v07749/m7326 v12929/m8060;v05546/m7320 v09624/m8051 v07755/m8055 v1288\
      7/m8061;v05609/m7320 v09678/m8051 v07768/m8055 v12947/m8061;v00308/m6473;v01123/m6582 v0\
      2592/m6604;v05073/m8048 v06340/m8052 v09520/m8056 v12528/m8062;v00373/m6474;v01121/m658\
      3 v02589/m6605;v05101/m8048 v06354/m8052 v09520/m8057 v12528/m8063;v00279/m6474;v01108/m\
      6583 v02555/m6605;v05066/m8048 v06333/m8052 v09508/m8056 v12516/m8062"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 69) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 54, Row015From000Claim (indexAfter (n := 69) 15 j) := by
  exact RowCheck000325.sound (fun j : Fin 54 => Row015From000Test (indexAfter (n := 69) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 69, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 69) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows016From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00957 v02449;v01483 v02819;v01636 v02979;v01636 v02958;v01557 v02945;v01\
      557 v02840;v00332;v01183 v02641;v00426;v01217 v02675;v00338;v01141 v02565;v01259 v02662;\
      v02065 v03126;v02165 v03246;v02181 v03176;v02065 v03126;v02181 v03176;v01557 v02945;v016\
      36 v02979;v01483 v02819;v01557 v02840;v01636 v02958;v02308 v03372;v02372 v03492;v02372 v\
      03422;v02308 v03372;v02308 v03307;v02372 v03422;v00435;v00970 v02478;v04828 v06195 v0726\
      9 v12383;v00348;v00905 v02437;v04795 v06175 v07226 v12341;v00958 v02450;v04764 v06094 v0\
      7252 v12378;v04822 v06150 v07263 v12401;v05511 v09624 v07723 v12836;v05630 v09685 v0781\
      5 v12901;v05623 v09678 v07794 v12894;v05588 v09673 v07755 v12887;v05553 v09631 v07788 v1\
      2881;v05637 v09692 v07808 v12915;v00332;v01186 v02647;v05115 v06368 v09541 v12549;v00426\
      \x3bv01218 v02681;v05164 v06389 v09553 v12559;v00338;v01144 v02571;v05080 v06347 v09513 \
      v12521"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00957/m6576 v02449/m6666;v01483/m6580 v02819/m6602;v01636/m6580 v02979/m\
      6602;v01636/m6581 v02958/m6602;v01557/m6580 v02945/m6602;v01557/m6581 v02840/m6603;v0033\
      2/m6473;v01183/m6582 v02641/m6604;v00426/m6473;v01217/m6583 v02675/m6604;v00338/m6474;v0\
      1141/m6582 v02565/m6604;v01259/m6582 v02662/m6604;v02065/m6584 v03126/m6606;v02165/m658\
      4 v03246/m6606;v02181/m6584 v03176/m6607;v02065/m6585 v03126/m6608;v02181/m6585 v03176/m\
      6609;v01557/m6586 v02945/m6611;v01636/m6586 v02979/m6611;v01483/m6586 v02819/m6611;v0155\
      7/m6587 v02840/m6610;v01636/m6587 v02958/m6611;v02308/m6588 v03372/m6612;v02372/m6588 v0\
      3492/m6612;v02372/m6589 v03422/m6613;v02308/m6590 v03372/m6614;v02308/m6591 v03307/m6612\
      \x3bv02372/m6593 v03422/m6615;v00435/m6473;v00970/m6576 v02478/m6666;v04828/m7654 v06195\
      /m7656 v07269/m7660 v12383/m7664;v00348/m6474;v00905/m6578 v02437/m6667;v04795/m8047 v06\
      175/m8049 v07226/m8053 v12341/m8058;v00958/m6576 v02450/m6666;v04764/m7654 v06094/m7656 \
      v07252/m7660 v12378/m7664;v04822/m7654 v06150/m7656 v07263/m7660 v12401/m7664;v05511/m73\
      20 v09624/m8050 v07723/m7326 v12836/m8060;v05630/m7320 v09685/m8050 v07815/m7326 v12901/\
      m8060;v05623/m7320 v09678/m8050 v07794/m7326 v12894/m8060;v05588/m7320 v09673/m8050 v077\
      55/m7326 v12887/m8060;v05553/m7320 v09631/m8051 v07788/m7326 v12881/m8060;v05637/m7320 v\
      09692/m8050 v07808/m7326 v12915/m8060;v00332/m6473;v01186/m6582 v02647/m6604;v05115/m804\
      8 v06368/m8052 v09541/m8056 v12549/m8062;v00426/m6473;v01218/m6583 v02681/m6604;v05164/m\
      8048 v06389/m8052 v09553/m8056 v12559/m8062;v00338/m6474;v01144/m6582 v02571/m6604;v0508\
      0/m8048 v06347/m8052 v09513/m8056 v12521/m8062"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 69) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 53, Row016From000Claim (indexAfter (n := 69) 16 j) := by
  exact RowCheck000325.sound (fun j : Fin 53 => Row016From000Test (indexAfter (n := 69) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 69, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 69) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03307;v01759 v03286;v01759 v03307;v01759 v03286;v00525;\
    v02202 v03262;v00544;v02086 v03197;v00544;v02086 v03197;v02165 v03246;v02785 v03520;v02806 v03\
    548;v02819 v03536;v02861 v03561;v02903 v03582;v02785 v03520;v02861 v03561;v02806 v03548;v0281\
    9 v03536;v02903 v03582;v03274 v03641;v03286 v03665;v03286 v03653;v03286 v03665;v03286 v03653;v\
    03323 v03686;v00550;v01500 v02885;v07116 v08831 v09834 v12621;v00560;v01463 v02843;v07109 v088\
    17 v09820 v12607;v01484 v02822;v07103 v08677 v09813 v12600;v07123 v08768 v09848 v12639;v07627 \
    v10411 v10411 v13623;v07637 v10432 v10453 v13642;v07631 v10425 v10439 v13635;v07637 v10453 v10\
    432 v13642;v07631 v10439 v10425 v13635;v07644 v10467 v10467 v13656;v00525;v02203 v03263;v0859\
    6 v09142 v12826 v13024;v00544;v02087 v03198;v08602 v09147 v12789 v13017;v00544;v02087 v03198;v\
    08602 v09147 v12789 v13017"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v01751/m6630 v03274/m6670;v01759/m6630 v03307/m6670;v01759/m6633 v03286/\
      m6671;v01759/m6636 v03307/m6672;v01759/m6638 v03286/m6673;v00525/m6476;v02202/m6644 v032\
      62/m6678;v00544/m6475;v02086/m6644 v03197/m6678;v00544/m6477;v02086/m6645 v03197/m6680;v\
      02165/m6644 v03246/m6678;v02785/m6646 v03520/m6682;v02806/m6646 v03548/m6686;v02819/m664\
      6 v03536/m6682;v02861/m6646 v03561/m6682;v02903/m6646 v03582/m6682;v02785/m6648 v03520/m\
      6690;v02861/m6648 v03561/m6690;v02806/m6648 v03548/m6694;v02819/m6648 v03536/m6690;v0290\
      3/m6648 v03582/m6690;v03274/m6650 v03641/m6698;v03286/m6650 v03665/m6698;v03286/m6651 v0\
      3653/m6698;v03286/m6652 v03665/m6702;v03286/m6653 v03653/m6702;v03323/m6650 v03686/m6698\
      \x3bv00550/m6475;v01500/m6628 v02885/m6668;v07116/m7687 v08831/m7692 v09834/m7696 v12621\
      /m7703;v00560/m6477;v01463/m6628 v02843/m6668;v07109/m7687 v08817/m7692 v09820/m7696 v12\
      607/m7703;v01484/m6628 v02822/m6668;v07103/m7687 v08677/m7692 v09813/m7696 v12600/m7703;\
      v07123/m7687 v08768/m7692 v09848/m7696 v12639/m7703;v07627/m8066 v10411/m8074 v10411/m80\
      83 v13623/m8094;v07637/m8064 v10432/m8074 v10453/m8083 v13642/m8093;v07631/m8064 v10425/\
      m8074 v10439/m8083 v13635/m8093;v07637/m8066 v10453/m8074 v10432/m8083 v13642/m8094;v076\
      31/m8066 v10439/m8074 v10425/m8083 v13635/m8094;v07644/m8066 v10467/m8074 v10467/m8083 v\
      13656/m8094;v00525/m6476;v02203/m6644 v03263/m6678;v08596/m8070 v09142/m8077 v12826/m808\
      7 v13024/m8098;v00544/m6475;v02087/m6644 v03198/m6678;v08602/m8070 v09147/m8077 v12789/m\
      8086 v13017/m8098;v00544/m6477;v02087/m6645 v03198/m6680;v08602/m8071 v09147/m8079 v1278\
      9/m8088 v13017/m8099"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 69) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 52, Row017From000Claim (indexAfter (n := 69) 17 j) := by
  exact RowCheck000325.sound (fun j : Fin 52 => Row017From000Test (indexAfter (n := 69) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 69, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 69) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows016From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v01775 v03464;v01791 v03372;v01807 v03480;v01819 v03422;v00544;v02086 v\
      03197;v00579;v02028 v03089;v00638;v02049 v03110;v02065 v03126;v02806 v03548;v02785 v0352\
      0;v02840 v03548;v02861 v03561;v02882 v03561;v02861 v03561;v03021 v03603;v02861 v03561;v0\
      2958 v03582;v03034 v03616;v03286 v03665;v03335 v03702;v03356 v03665;v03393 v03730;v0340\
      9 v03686;v03443 v03730;v00585;v01658 v03058;v07189 v08901 v10009 v12735;v00644;v01579 v0\
      3001;v07168 v08880 v09960 v12717;v01637 v02982;v07142 v08705 v09925 v12689;v07202 v0879\
      6 v10023 v12742;v07637 v10432 v10453 v13642;v07678 v10579 v10684 v13769;v07654 v10537 v1\
      0635 v13729;v07691 v10600 v10600 v13776;v07665 v10586 v10558 v13741;v07700 v10614 v1069\
      8 v13795;v00544;v02087 v03198;v08602 v09147 v12789 v13017;v00579;v02029 v03090;v08616 v0\
      9154 v12746 v13004;v00638;v02050 v03111;v08630 v09167 v12753 v13011"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v01775/m6630 v03464/m6670;v01791/m6631 v03372/m6671;v01807/m6630 v03480\
      /m6670;v01819/m6631 v03422/m6673;v00544/m6475;v02086/m6644 v03197/m6678;v00579/m6475;v02\
      028/m6644 v03089/m6678;v00638/m6475;v02049/m6644 v03110/m6678;v02065/m6644 v03126/m6678;\
      v02806/m6646 v03548/m6686;v02785/m6647 v03520/m6686;v02840/m6647 v03548/m6688;v02861/m66\
      47 v03561/m6686;v02882/m6647 v03561/m6688;v02861/m6648 v03561/m6690;v03021/m6648 v03603/\
      m6694;v02861/m6649 v03561/m6694;v02958/m6648 v03582/m6692;v03034/m6649 v03616/m6694;v032\
      86/m6650 v03665/m6698;v03335/m6650 v03702/m6698;v03356/m6650 v03665/m6700;v03393/m6650 v\
      03730/m6698;v03409/m6650 v03686/m6706;v03443/m6650 v03730/m6700;v00585/m6475;v01658/m662\
      8 v03058/m6668;v07189/m7687 v08901/m7692 v10009/m7696 v12735/m7703;v00644/m6475;v01579/m\
      6628 v03001/m6669;v07168/m7687 v08880/m7692 v09960/m7696 v12717/m7703;v01637/m6628 v0298\
      2/m6668;v07142/m7687 v08705/m7692 v09925/m7696 v12689/m7703;v07202/m7687 v08796/m7692 v1\
      0023/m7696 v12742/m7703;v07637/m8064 v10432/m8074 v10453/m8083 v13642/m8093;v07678/m806\
      4 v10579/m8074 v10684/m8083 v13769/m8093;v07654/m8064 v10537/m8074 v10635/m8083 v13729/m\
      8093;v07691/m8066 v10600/m8074 v10600/m8083 v13776/m8094;v07665/m8066 v10586/m8074 v1055\
      8/m8083 v13741/m8094;v07700/m8064 v10614/m8074 v10698/m8083 v13795/m8093;v00544/m6475;v0\
      2087/m6644 v03198/m6678;v08602/m8070 v09147/m8077 v12789/m8086 v13017/m8098;v00579/m6475\
      \x3bv02029/m6644 v03090/m6678;v08616/m8070 v09154/m8077 v12746/m8086 v13004/m8098;v00638\
      /m6475;v02050/m6644 v03111/m6678;v08630/m8070 v09167/m8077 v12753/m8086 v13011/m8098"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 69) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 51, Row018From000Claim (indexAfter (n := 69) 18 j) := by
  exact RowCheck000325.sound (fun j : Fin 51 => Row018From000Test (indexAfter (n := 69) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 69, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 69) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v01791 v03356;v01819 v03422;v01819 v03409;v00541;v02218 v03197;v00611;v0210\
    7 v03147;v00659;v02128 v03163;v02181 v03176;v02840 v03548;v02819 v03536;v02945 v03548;v02958 v\
    03582;v02979 v03582;v02882 v03561;v03034 v03616;v02903 v03582;v02979 v03582;v03076 v03632;v033\
    07 v03665;v03372 v03718;v03372 v03665;v03422 v03746;v03422 v03686;v03492 v03746;v00616;v01679 \
    v03037;v07196 v08894 v09988 v12703;v00664;v01600 v02959;v07175 v08873 v09953 v12696;v01637 v02\
    961;v07142 v08698 v09918 v12685;v07202 v08789 v10002 v12689;v07637 v10418 v10446 v13628;v0768\
    5 v10488 v10663 v13675;v07654 v10481 v10628 v13668;v07696 v10509 v10593 v13694;v07665 v10495 v\
    10551 v13687;v07700 v10523 v10677 v13715;v00541;v02219 v03198;v08609 v09147 v12789 v12922;v006\
    11;v02108 v03148;v08623 v09161 v12780 v12908;v00659;v02129 v03164;v08636 v09173 v12785 v12915"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v01791/m6635 v03356/m6670;v01819/m6632 v03422/m6670;v01819/m6634 v0340\
      9/m6670;v00541/m6476;v02218/m6644 v03197/m6679;v00611/m6476;v02107/m6644 v03147/m6678;v0\
      0659/m6476;v02128/m6645 v03163/m6680;v02181/m6644 v03176/m6679;v02840/m6646 v03548/m6687\
      \x3bv02819/m6647 v03536/m6686;v02945/m6646 v03548/m6689;v02958/m6647 v03582/m6687;v02979\
      /m6647 v03582/m6689;v02882/m6648 v03561/m6691;v03034/m6648 v03616/m6690;v02903/m6649 v03\
      582/m6694;v02979/m6648 v03582/m6693;v03076/m6648 v03632/m6696;v03307/m6650 v03665/m6699;\
      v03372/m6650 v03718/m6698;v03372/m6651 v03665/m6701;v03422/m6652 v03746/m6699;v03422/m66\
      53 v03686/m6707;v03492/m6650 v03746/m6701;v00616/m6475;v01679/m6628 v03037/m6668;v07196/\
      m7687 v08894/m7692 v09988/m7696 v12703/m8092;v00664/m6476;v01600/m6628 v02959/m6669;v071\
      75/m7687 v08873/m7692 v09953/m7696 v12696/m8092;v01637/m6629 v02961/m6668;v07142/m7688 v\
      08698/m7692 v09918/m7696 v12685/m7703;v07202/m7688 v08789/m7692 v10002/m7696 v12689/m809\
      2;v07637/m8065 v10418/m8074 v10446/m8083 v13628/m8093;v07685/m8064 v10488/m8074 v10663/m\
      8083 v13675/m8093;v07654/m8065 v10481/m8074 v10628/m8083 v13668/m8093;v07696/m8066 v1050\
      9/m8074 v10593/m8083 v13694/m8093;v07665/m8067 v10495/m8074 v10551/m8083 v13687/m8093;v0\
      7700/m8065 v10523/m8074 v10677/m8083 v13715/m8093;v00541/m6476;v02219/m6644 v03198/m6679\
      \x3bv08609/m8070 v09147/m8078 v12789/m8087 v12922/m8098;v00611/m6476;v02108/m6644 v03148\
      /m6678;v08623/m8070 v09161/m8077 v12780/m8087 v12908/m8098;v00659/m6476;v02129/m6645 v03\
      164/m6680;v08636/m8071 v09173/m8078 v12785/m8087 v12915/m8098"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 69) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 50, Row019From000Claim (indexAfter (n := 69) 19 j) := by
  exact RowCheck000325.sound (fun j : Fin 50 => Row019From000Test (indexAfter (n := 69) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 69, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 69) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows016From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v01775 v03464;v01791 v03372;v00544;v02086 v03197;v00638;v02049 v03110;v005\
    79;v02028 v03089;v02065 v03126;v02861 v03561;v02861 v03561;v02958 v03582;v03021 v03603;v03034 \
    v03616;v02806 v03548;v02861 v03561;v02785 v03520;v02840 v03548;v02882 v03561;v03286 v03665;v03\
    393 v03730;v03409 v03686;v03335 v03702;v03356 v03665;v03443 v03730;v00644;v01579 v03001;v0716\
    8 v08880 v09960 v12717;v00595;v01521 v02925;v07155 v08866 v09946 v12710;v01558 v02946;v07135 v\
    08691 v09911 v12678;v07182 v08782 v09974 v12728;v07637 v10453 v10432 v13642;v07691 v10600 v106\
    00 v13776;v07665 v10558 v10586 v13741;v07678 v10684 v10579 v13769;v07654 v10635 v10537 v13729;\
    v07700 v10698 v10614 v13795;v00544;v02087 v03198;v08602 v09147 v12789 v13017;v00638;v02050 v03\
    111;v08630 v09167 v12753 v13011;v00579;v02029 v03090;v08616 v09154 v12746 v13004"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v01775/m6636 v03464/m6672;v01791/m6637 v03372/m6673;v00544/m6477;v020\
      86/m6645 v03197/m6680;v00638/m6475;v02049/m6644 v03110/m6678;v00579/m6477;v02028/m6645 v\
      03089/m6680;v02065/m6645 v03126/m6680;v02861/m6646 v03561/m6682;v02861/m6647 v03561/m668\
      6;v02958/m6646 v03582/m6684;v03021/m6646 v03603/m6686;v03034/m6647 v03616/m6686;v02806/m\
      6648 v03548/m6694;v02861/m6649 v03561/m6694;v02785/m6649 v03520/m6694;v02840/m6649 v0354\
      8/m6696;v02882/m6649 v03561/m6696;v03286/m6652 v03665/m6702;v03393/m6650 v03730/m6698;v0\
      3409/m6651 v03686/m6700;v03335/m6652 v03702/m6702;v03356/m6652 v03665/m6704;v03443/m665\
      2 v03730/m6706;v00644/m6475;v01579/m6628 v03001/m6669;v07168/m7687 v08880/m7692 v09960/m\
      7696 v12717/m7703;v00595/m6477;v01521/m6628 v02925/m6669;v07155/m7687 v08866/m7692 v0994\
      6/m7696 v12710/m7703;v01558/m6628 v02946/m6669;v07135/m7687 v08691/m7692 v09911/m7696 v1\
      2678/m7703;v07182/m7687 v08782/m7692 v09974/m7696 v12728/m7703;v07637/m8066 v10453/m807\
      4 v10432/m8083 v13642/m8094;v07691/m8066 v10600/m8074 v10600/m8083 v13776/m8094;v07665/m\
      8064 v10558/m8074 v10586/m8083 v13741/m8093;v07678/m8066 v10684/m8074 v10579/m8083 v1376\
      9/m8094;v07654/m8066 v10635/m8074 v10537/m8083 v13729/m8094;v07700/m8066 v10698/m8074 v1\
      0614/m8083 v13795/m8094;v00544/m6477;v02087/m6645 v03198/m6680;v08602/m8071 v09147/m807\
      9 v12789/m8088 v13017/m8099;v00638/m6475;v02050/m6644 v03111/m6678;v08630/m8070 v09167/m\
      8077 v12753/m8086 v13011/m8098;v00579/m6477;v02029/m6645 v03090/m6680;v08616/m8071 v0915\
      4/m8079 v12746/m8088 v13004/m8099"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 69) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 49, Row020From000Claim (indexAfter (n := 69) 20 j) := by
  exact RowCheck000325.sound (fun j : Fin 49 => Row020From000Test (indexAfter (n := 69) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 69, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 69) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v01791 v03356;v00541;v02218 v03197;v00659;v02128 v03163;v00611;v02107 v03\
    147;v02181 v03176;v02882 v03561;v02903 v03582;v02979 v03582;v03034 v03616;v03076 v03632;v0284\
    0 v03548;v02958 v03582;v02819 v03536;v02945 v03548;v02979 v03582;v03307 v03665;v03422 v03746;v\
    03422 v03686;v03372 v03718;v03372 v03665;v03492 v03746;v00664;v01600 v02904;v07175 v08859 v098\
    83 v12664;v00623;v01542 v02820;v07162 v08845 v09869 v12657;v01558 v02841;v07135 v08684 v09862 \
    v12650;v07182 v08775 v09897 v12664;v07637 v10446 v10418 v13628;v07696 v10593 v10509 v13694;v07\
    665 v10551 v10495 v13687;v07685 v10663 v10488 v13675;v07654 v10628 v10481 v13668;v07700 v1067\
    7 v10523 v13715;v00541;v02219 v03198;v08609 v09147 v12789 v12922;v00659;v02129 v03164;v08636 v\
    09173 v12785 v12915;v00611;v02108 v03148;v08623 v09161 v12780 v12908"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01791/m6639 v03356/m6672;v00541/m6478;v02218/m6645 v03197/m6681;v00659/m\
    6478;v02128/m6644 v03163/m6678;v00611/m6478;v02107/m6645 v03147/m6680;v02181/m6645 v03176/m668\
    1;v02882/m6646 v03561/m6683;v02903/m6647 v03582/m6686;v02979/m6646 v03582/m6685;v03034/m6646 v\
    03616/m6682;v03076/m6646 v03632/m6688;v02840/m6648 v03548/m6695;v02958/m6649 v03582/m6695;v028\
    19/m6649 v03536/m6694;v02945/m6648 v03548/m6697;v02979/m6649 v03582/m6697;v03307/m6652 v03665/\
    m6703;v03422/m6650 v03746/m6698;v03422/m6651 v03686/m6701;v03372/m6652 v03718/m6702;v03372/m66\
    53 v03665/m6705;v03492/m6652 v03746/m6706;v00664/m6475;v01600/m6629 v02904/m6669;v07175/m7688 \
    v08859/m7692 v09883/m7696 v12664/m7703;v00623/m6477;v01542/m6628 v02820/m6669;v07162/m7687 v08\
    845/m7692 v09869/m7696 v12657/m7703;v01558/m6629 v02841/m6669;v07135/m7688 v08684/m7692 v09862\
    /m7696 v12650/m7703;v07182/m7688 v08775/m7692 v09897/m7696 v12664/m8092;v07637/m8067 v10446/m8\
    074 v10418/m8083 v13628/m8094;v07696/m8067 v10593/m8074 v10509/m8083 v13694/m8094;v07665/m806\
    5 v10551/m8074 v10495/m8083 v13687/m8094;v07685/m8066 v10663/m8074 v10488/m8083 v13675/m8094;v\
    07654/m8067 v10628/m8074 v10481/m8083 v13668/m8094;v07700/m8067 v10677/m8074 v10523/m8083 v137\
    15/m8094;v00541/m6478;v02219/m6645 v03198/m6681;v08609/m8071 v09147/m8080 v12789/m8089 v12922/\
    m8099;v00659/m6478;v02129/m6644 v03164/m6678;v08636/m8070 v09173/m8077 v12785/m8089 v12915/m80\
    99;v00611/m6478;v02108/m6645 v03148/m6680;v08623/m8071 v09161/m8079 v12780/m8089 v12908/m8099"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 69) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 48, Row021From000Claim (indexAfter (n := 69) 21 j) := by
  exact RowCheck000325.sound (fun j : Fin 48 => Row021From000Test (indexAfter (n := 69) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 69, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 69) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows016From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v00071;v00459;v00093;v00383;v00093;v00383;v00435;v00585;v00550;v00616;v0\
    0644;v00664;v00585;v00644;v00550;v00616;v00664;v00678;v00697;v00694;v00697;v00694;v00718;v0009\
    6;v00368;v01994;v00101;v00309;v01978;v00333;v01867;v01920;v02553;v02587;v02566;v02587;v02566;v\
    02608;v00071;v00460;v02019;v00093;v00384;v02001;v00093;v00384;v02001"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v00071/m6465;v00459/m6479;v00093/m6465;v00383/m6479;v00093/m6467;v00383/\
    m6480;v00435/m6479;v00585/m6481;v00550/m6481;v00616/m6481;v00644/m6481;v00664/m6481;v00585/m64\
    85;v00644/m6485;v00550/m6485;v00616/m6485;v00664/m6485;v00678/m6490;v00697/m6489;v00694/m6490;\
    v00697/m6494;v00694/m6495;v00718/m6490;v00096/m6465;v00368/m6473;v01994/m7627;v00101/m6467;v00\
    309/m6473;v01978/m7627;v00333/m6473;v01867/m7627;v01920/m7627;v02553/m6596;v02587/m6595;v02566\
    /m6595;v02587/m6596;v02566/m6596;v02608/m6596;v00071/m6465;v00460/m6479;v02019/m8031;v00093/m6\
    465;v00384/m6479;v02001/m8031;v00093/m6467;v00384/m6480;v02001/m8032"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 69) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 47, Row022From000Claim (indexAfter (n := 69) 22 j) := by
  exact RowCheck000325.sound (fun j : Fin 47 => Row022From000Test (indexAfter (n := 69) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 69, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 69) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v00985 v02493;v00383;v00925 v02461;v00383;v00925 v02461;v00969 v02477;v\
    01657 v03055;v01499 v02882;v01678 v03034;v01578 v03000;v01599 v02903;v01657 v03055;v01578 v030\
    00;v01499 v02882;v01678 v03034;v01599 v02903;v02388 v03508;v02324 v03443;v02404 v03443;v02324 \
    v03443;v02404 v03443;v02345 v03323;v00367;v01205 v02741;v05136 v06375 v09581 v12573;v00373;v01\
    121 v02589;v05101 v06354 v09520 v12528;v01184 v02644;v05185 v06249 v09541 v12549;v05199 v0632\
    6 v09593 v12582;v08296 v10373 v10373 v14649;v08246 v10359 v10387 v14654;v08301 v10380 v10293 v\
    14659;v08246 v10387 v10359 v14654;v08301 v10293 v10380 v14659;v08308 v10340 v10340 v14675;v004\
    59;v00986 v02496;v04846 v06201 v07292 v12407;v00383;v00926 v02464;v04809 v06182 v07240 v12353;\
    v00383;v00926 v02464;v04809 v06182 v07240 v12353"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v00985/m6654 v02493/m6708;v00383/m6479;v00925/m6654 v02461/m6708;v\
      00383/m6480;v00925/m6656 v02461/m6710;v00969/m6655 v02477/m6709;v01657/m6657 v03055/m671\
      1;v01499/m6657 v02882/m6711;v01678/m6657 v03034/m6711;v01578/m6657 v03000/m6712;v01599/m\
      6658 v02903/m6712;v01657/m6659 v03055/m6714;v01578/m6659 v03000/m6713;v01499/m6659 v0288\
      2/m6714;v01678/m6659 v03034/m6714;v01599/m6660 v02903/m6713;v02388/m6661 v03508/m6715;v0\
      2324/m6661 v03443/m6715;v02404/m6661 v03443/m6716;v02324/m6662 v03443/m6717;v02404/m666\
      2 v03443/m6718;v02345/m6663 v03323/m6715;v00367/m6479;v01205/m6642 v02741/m6676;v05136/m\
      7690 v06375/m7694 v09581/m7727 v12573/m7733;v00373/m6480;v01121/m6642 v02589/m6676;v0510\
      1/m7690 v06354/m7694 v09520/m7699 v12528/m7706;v01184/m6642 v02644/m6676;v05185/m7690 v0\
      6249/m7694 v09541/m7699 v12549/m7706;v05199/m7690 v06326/m7694 v09593/m7699 v12582/m7706\
      \x3bv08296/m8069 v10373/m8075 v10373/m8084 v14649/m8095;v08246/m8068 v10359/m8075 v10387\
      /m8085 v14654/m8096;v08301/m8068 v10380/m8075 v10293/m8084 v14659/m8095;v08246/m8069 v10\
      387/m8076 v10359/m8084 v14654/m8097;v08301/m8069 v10293/m8075 v10380/m8084 v14659/m8097;\
      v08308/m8069 v10340/m8076 v10340/m8085 v14675/m8095;v00459/m6479;v00986/m6654 v02496/m67\
      08;v04846/m8072 v06201/m8081 v07292/m8090 v12407/m8100;v00383/m6479;v00926/m6654 v02464/\
      m6708;v04809/m8072 v06182/m8081 v07240/m8090 v12353/m8100;v00383/m6480;v00926/m6656 v024\
      64/m6710;v04809/m8073 v06182/m8082 v07240/m8091 v12353/m8101"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 69) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 46, Row023From000Claim (indexAfter (n := 69) 23 j) := by
  exact RowCheck000325.sound (fun j : Fin 46 => Row023From000Test (indexAfter (n := 69) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 69, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 69) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock032.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows024From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00078;v00289;v00106;v00317;v00348;v00550;v00530;v00550;v00560;v0\
      0560;v00644;v00595;v00560;v00664;v00623;v00697;v00683;v00697;v00706;v00718;v00706;v00075\
      \x3bv00451;v02015;v00101;v00374;v01997;v00427;v01888;v01941;v02587;v02718;v02642;v02739;\
      v02676;v02752;v00093;v00384;v02001;v00078;v00290;v01964;v00106;v00318;v01982"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00078/m6466;v00289/m6479;v00106/m6468;v00317/m6479;v00348/m6479;v0055\
    0/m6481;v00530/m6481;v00550/m6482;v00560/m6483;v00560/m6484;v00644/m6485;v00595/m6486;v00560/m\
    6486;v00664/m6487;v00623/m6486;v00697/m6489;v00683/m6491;v00697/m6493;v00706/m6496;v00718/m674\
    8;v00706/m6497;v00075/m6466;v00451/m6473;v02015/m7627;v00101/m6468;v00374/m6474;v01997/m7648;v\
    00427/m6473;v01888/m7627;v01941/m7627;v02587/m6595;v02718/m6595;v02642/m6595;v02739/m6596;v026\
    76/m6596;v02752/m6595;v00093/m6465;v00384/m6479;v02001/m8031;v00078/m6466;v00290/m6479;v01964/\
    m8031;v00106/m6468;v00318/m6479;v01982/m8031"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 69) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 45, Row024From000Claim (indexAfter (n := 69) 24 j) := by
  exact RowCheck000325.sound (fun j : Fin 45 => Row024From000Test (indexAfter (n := 69) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 69, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 69) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v00876 v02420;v00317;v00892 v02449;v00904 v02436;v01499 v02882;v0144\
    6 v02785;v01499 v02861;v01462 v02840;v01462 v02806;v01578 v03000;v01520 v02924;v01462 v02840;v\
    01599 v02958;v01541 v02819;v02324 v03443;v02276 v03335;v02324 v03393;v02292 v03356;v02345 v034\
    09;v02292 v03286;v00273;v01165 v02723;v05108 v06361 v09574 v12566;v00308;v01123 v02592;v05073 \
    v06340 v09520 v12528;v01220 v02678;v05122 v06235 v09553 v12559;v05129 v06312 v09586 v12578;v08\
    246 v10359 v10387 v14654;v08227 v10354 v10373 v14649;v08253 v10366 v10293 v14659;v08234 v1035\
    9 v10359 v14654;v08260 v10288 v10392 v14670;v08267 v10319 v10326 v14666;v00383;v00926 v02464;v\
    04809 v06182 v07240 v12353;v00289;v00877 v02423;v04782 v06162 v07215 v12335;v00317;v00893 v024\
    52;v04789 v06169 v07221 v12348"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v00876/m6654 v02420/m6708;v00317/m6479;v00892/m6654 v02449/m6708;v009\
    04/m6655 v02436/m6776;v01499/m6657 v02882/m6711;v01446/m6657 v02785/m6711;v01499/m6658 v02861/\
    m6711;v01462/m6657 v02840/m6711;v01462/m6658 v02806/m6711;v01578/m6659 v03000/m6713;v01520/m66\
    59 v02924/m6713;v01462/m6659 v02840/m6714;v01599/m6659 v02958/m6713;v01541/m6659 v02819/m6713;\
    v02324/m6661 v03443/m6715;v02276/m6661 v03335/m6715;v02324/m6764 v03393/m6715;v02292/m6661 v03\
    356/m6715;v02345/m6661 v03409/m6715;v02292/m6764 v03286/m6715;v00273/m6479;v01165/m6643 v02723\
    /m6677;v05108/m7690 v06361/m7694 v09574/m7727 v12566/m7733;v00308/m6479;v01123/m6643 v02592/m6\
    677;v05073/m7690 v06340/m7694 v09520/m7727 v12528/m7733;v01220/m6643 v02678/m6676;v05122/m769\
    0 v06235/m7694 v09553/m7699 v12559/m7706;v05129/m7690 v06312/m7694 v09586/m7727 v12578/m7733;v\
    08246/m8068 v10359/m8075 v10387/m8085 v14654/m8096;v08227/m8068 v10354/m8076 v10373/m8085 v146\
    49/m8096;v08253/m8068 v10366/m8075 v10293/m8085 v14659/m8096;v08234/m8069 v10359/m8076 v10359/\
    m8085 v14654/m8117;v08260/m8068 v10288/m8076 v10392/m8085 v14670/m8096;v08267/m8068 v10319/m80\
    76 v10326/m8085 v14666/m8116;v00383/m6479;v00926/m6654 v02464/m6708;v04809/m8072 v06182/m8081 \
    v07240/m8090 v12353/m8100;v00289/m6479;v00877/m6654 v02423/m6708;v04782/m8072 v06162/m8081 v07\
    215/m8090 v12335/m8100;v00317/m6479;v00893/m6654 v02452/m6708;v04789/m8072 v06169/m8081 v07221\
    /m8090 v12348/m8100"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 69) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 44, Row025From000Claim (indexAfter (n := 69) 25 j) := by
  exact RowCheck000325.sound (fun j : Fin 44 => Row025From000Test (indexAfter (n := 69) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 69, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 69) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows024From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00078;v00289;v00348;v00644;v00560;v00664;v00595;v00623;v00550;v0056\
    0;v00530;v00550;v00560;v00697;v00706;v00718;v00683;v00697;v00706;v00101;v00374;v01997;v00084;v\
    00280;v01960;v00339;v01870;v01923;v02587;v02739;v02676;v02718;v02642;v02752;v00093;v00384;v020\
    01;v00106;v00318;v01982;v00078;v00290;v01964"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00078/m6469;v00289/m6480;v00348/m6480;v00644/m6481;v00560/m648\
      3;v00664/m6482;v00595/m6483;v00623/m6483;v00550/m6485;v00560/m6486;v00530/m6485;v00550/m\
      6487;v00560/m6488;v00697/m6494;v00706/m6496;v00718/m6492;v00683/m6498;v00697/m6502;v0070\
      6/m6503;v00101/m6468;v00374/m6474;v01997/m7648;v00084/m6470;v00280/m6474;v01960/m7648;v0\
      0339/m6474;v01870/m7648;v01923/m7648;v02587/m6596;v02739/m6596;v02676/m6595;v02718/m6596\
      \x3bv02642/m6596;v02752/m6596;v00093/m6467;v00384/m6480;v02001/m8032;v00106/m6468;v00318\
      /m6479;v01982/m8031;v00078/m6469;v00290/m6480;v01964/m8032"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 69) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 43, Row026From000Claim (indexAfter (n := 69) 26 j) := by
  exact RowCheck000325.sound (fun j : Fin 43 => Row026From000Test (indexAfter (n := 69) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 69, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 69) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v00876 v02420;v00904 v02436;v01578 v03000;v01462 v02840;v0159\
      9 v02958;v01520 v02924;v01541 v02819;v01499 v02882;v01462 v02840;v01446 v02785;v01499 v0\
      2861;v01462 v02806;v02324 v03443;v02292 v03356;v02345 v03409;v02276 v03335;v02324 v03393\
      \x3bv02292 v03286;v00308;v01123 v02592;v05073 v06340 v09520 v12528;v00279;v01108 v02555;\
      v05066 v06333 v09508 v12516;v01142 v02568;v05087 v06228 v09513 v12521;v05094 v06305 v095\
      27 v12538;v08246 v10387 v10359 v14654;v08234 v10359 v10359 v14654;v08260 v10392 v10288 v\
      14670;v08227 v10373 v10354 v14649;v08253 v10293 v10366 v14659;v08267 v10326 v10319 v1466\
      6;v00383;v00926 v02464;v04809 v06182 v07240 v12353;v00317;v00893 v02452;v04789 v06169 v0\
      7221 v12348;v00289;v00877 v02423;v04782 v06162 v07215 v12335"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v00876/m6656 v02420/m6710;v00904/m6753 v02436/m6778;v01578/m66\
      57 v03000/m6712;v01462/m6657 v02840/m6711;v01599/m6657 v02958/m6712;v01520/m6657 v02924/\
      m6712;v01541/m6657 v02819/m6712;v01499/m6659 v02882/m6714;v01462/m6659 v02840/m6714;v014\
      46/m6659 v02785/m6714;v01499/m6660 v02861/m6714;v01462/m6660 v02806/m6714;v02324/m6662 v\
      03443/m6717;v02292/m6661 v03356/m6715;v02345/m6662 v03409/m6717;v02276/m6662 v03335/m671\
      7;v02324/m6765 v03393/m6717;v02292/m6766 v03286/m6717;v00308/m6479;v01123/m6643 v02592/m\
      6677;v05073/m7690 v06340/m7694 v09520/m7727 v12528/m7733;v00279/m6480;v01108/m6642 v0255\
      5/m6676;v05066/m7690 v06333/m7694 v09508/m7727 v12516/m7733;v01142/m6642 v02568/m6676;v0\
      5087/m7690 v06228/m7694 v09513/m7699 v12521/m7706;v05094/m7690 v06305/m7694 v09527/m772\
      7 v12538/m7733;v08246/m8069 v10387/m8076 v10359/m8084 v14654/m8097;v08234/m8069 v10359/m\
      8076 v10359/m8085 v14654/m8117;v08260/m8069 v10392/m8076 v10288/m8085 v14670/m8119;v0822\
      7/m8069 v10373/m8076 v10354/m8085 v14649/m8119;v08253/m8069 v10293/m8076 v10366/m8084 v1\
      4659/m8118;v08267/m8069 v10326/m8076 v10319/m8085 v14666/m8119;v00383/m6480;v00926/m665\
      6 v02464/m6710;v04809/m8073 v06182/m8082 v07240/m8091 v12353/m8101;v00317/m6479;v00893/m\
      6654 v02452/m6708;v04789/m8072 v06169/m8081 v07221/m8090 v12348/m8100;v00289/m6480;v0087\
      7/m6656 v02423/m6710;v04782/m8073 v06162/m8082 v07215/m8091 v12335/m8101"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 69) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 42, Row027From000Claim (indexAfter (n := 69) 27 j) := by
  exact RowCheck000325.sound (fun j : Fin 42 => Row027From000Test (indexAfter (n := 69) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 69, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 69) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows024From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v00957 v02449;v01636 v02979;v01483 v02819;v01636 v02958;v0155\
      7 v02945;v01557 v02840;v01636 v02979;v01557 v02945;v01483 v02819;v01636 v02958;v01557 v0\
      2840;v02372 v03492;v02308 v03372;v02372 v03422;v02308 v03372;v02372 v03422;v02308 v03307\
      \x3bv00332;v01186 v02647;v05115 v06368 v09541 v12549;v00338;v01144 v02571;v05080 v06347 \
      v09513 v12521;v01260 v02665;v05150 v06242 v09548 v12556;v05157 v06319 v09560 v12559;v082\
      79 v10392 v10392 v14670;v08239 v10366 v10380 v14659;v08284 v10406 v10300 v14681;v08239 v\
      10380 v10366 v14659;v08284 v10300 v10406 v14681;v08291 v10333 v10333 v14670;v00435;v0097\
      0 v02478;v04828 v06195 v07269 v12383;v00348;v00905 v02437;v04795 v06175 v07226 v12341;v0\
      0348;v00905 v02437;v04795 v06175 v07226 v12341"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v00957/m6654 v02449/m6777;v01636/m6657 v02979/m6711;v01483/m6657 v\
    02819/m6711;v01636/m6658 v02958/m6711;v01557/m6657 v02945/m6711;v01557/m6658 v02840/m6712;v016\
    36/m6659 v02979/m6714;v01557/m6659 v02945/m6714;v01483/m6659 v02819/m6714;v01636/m6660 v02958/\
    m6714;v01557/m6660 v02840/m6713;v02372/m6661 v03492/m6715;v02308/m6661 v03372/m6715;v02372/m67\
    64 v03422/m6716;v02308/m6662 v03372/m6717;v02372/m6766 v03422/m6718;v02308/m6663 v03307/m6715;\
    v00332/m6479;v01186/m6643 v02647/m6677;v05115/m7690 v06368/m7694 v09541/m7727 v12549/m7733;v00\
    338/m6480;v01144/m6643 v02571/m6677;v05080/m7690 v06347/m7694 v09513/m7727 v12521/m7733;v01260\
    /m6642 v02665/m6676;v05150/m7690 v06242/m7694 v09548/m7727 v12556/m7733;v05157/m7690 v06319/m7\
    694 v09560/m7727 v12559/m8115;v08279/m8069 v10392/m8075 v10392/m8084 v14670/m8095;v08239/m806\
    8 v10366/m8076 v10380/m8085 v14659/m8117;v08284/m8068 v10406/m8076 v10300/m8085 v14681/m8095;v\
    08239/m8069 v10380/m8076 v10366/m8085 v14659/m8119;v08284/m8069 v10300/m8076 v10406/m8085 v146\
    81/m8116;v08291/m8069 v10333/m8076 v10333/m8085 v14670/m8116;v00435/m6479;v00970/m6654 v02478/\
    m6777;v04828/m8072 v06195/m8081 v07269/m8090 v12383/m8100;v00348/m6479;v00905/m6654 v02437/m67\
    77;v04795/m8072 v06175/m8081 v07226/m8090 v12341/m8100;v00348/m6480;v00905/m6656 v02437/m7164;\
    v04795/m8073 v06175/m8082 v07226/m8091 v12341/m8101"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 69) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 41, Row028From000Claim (indexAfter (n := 69) 28 j) := by
  exact RowCheck000325.sound (fun j : Fin 41 => Row028From000Test (indexAfter (n := 69) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 69, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 69) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775 v03464;v01759 v03307;v01791 v03372;v01807 v03480;v018\
      19 v03422;v03021 v03603;v02861 v03561;v02861 v03561;v03034 v03616;v02958 v03582;v03335 v\
      03702;v03286 v03665;v03356 v03665;v03393 v03730;v03443 v03730;v03409 v03686;v00544;v0208\
      7 v03198;v08602 v09147 v12789 v13017;v00638;v02050 v03111;v08630 v09167 v12753 v13011;v0\
      2066 v03127;v08556 v09111 v12759 v12972;v08582 v09135 v12773 v12991;v09855 v11115 v1345\
      8 v14720;v09806 v11082 v13505 v14727;v09862 v11128 v13479 v14734;v09876 v11156 v13465 v1\
      4773;v09890 v11135 v13472 v14759;v09897 v11149 v13491 v14766;v00585;v01658 v03058;v0718\
      9 v08901 v10009 v12735;v00550;v01500 v02885;v07116 v08831 v09834 v12621;v00644;v01579 v0\
      3001;v07168 v08880 v09960 v12717"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6754 v03464/m6779;v01759/m6754 v03307/m6779;v01791/m6755 \
    v03372/m6780;v01807/m6754 v03480/m6779;v01819/m6755 v03422/m6782;v03021/m6762 v03603/m6787;v02\
    861/m6762 v03561/m6783;v02861/m6763 v03561/m6787;v03034/m6763 v03616/m6787;v02958/m6762 v03582\
    /m6785;v03335/m6767 v03702/m6789;v03286/m6767 v03665/m6789;v03356/m6767 v03665/m6790;v03393/m6\
    767 v03730/m6789;v03443/m6767 v03730/m6790;v03409/m6767 v03686/m6794;v00544/m6481;v02087/m675\
    1 v03198/m6773;v08602/m7723 v09147/m7725 v12789/m7728 v13017/m7734;v00638/m6481;v02050/m6751 v\
    03111/m6773;v08630/m7723 v09167/m7725 v12753/m7728 v13011/m7734;v02066/m6751 v03127/m6773;v085\
    56/m7723 v09111/m7725 v12759/m7728 v12972/m7734;v08582/m7723 v09135/m7725 v12773/m7728 v12991/\
    m7734;v09855/m8103 v11115/m8108 v13458/m8112 v14720/m8120;v09806/m8103 v11082/m8108 v13505/m81\
    12 v14727/m8120;v09862/m8103 v11128/m8108 v13479/m8112 v14734/m8120;v09876/m8103 v11156/m8108 \
    v13465/m8112 v14773/m8120;v09890/m8103 v11135/m8108 v13472/m8112 v14759/m8120;v09897/m8103 v11\
    149/m8108 v13491/m8112 v14766/m8120;v00585/m6481;v01658/m7162 v03058/m7165;v07189/m8104 v08901\
    /m8110 v10009/m8114 v12735/m8122;v00550/m6481;v01500/m7162 v02885/m7165;v07116/m8104 v08831/m8\
    110 v09834/m8114 v12621/m8122;v00644/m6481;v01579/m7162 v03001/m7188;v07168/m8104 v08880/m811\
    0 v09960/m8114 v12717/m8122"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 69) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 40, Row029From000Claim (indexAfter (n := 69) 29 j) := by
  exact RowCheck000325.sound (fun j : Fin 40 => Row029From000Test (indexAfter (n := 69) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 69, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 69) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows024From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03286;v01759 v03307;v01759 v03286;v02861 v\
    03561;v02785 v03520;v02806 v03548;v02903 v03582;v02819 v03536;v03286 v03665;v03274 v03641;v032\
    86 v03653;v03286 v03665;v03323 v03686;v03286 v03653;v00525;v02203 v03263;v08596 v09142 v12826 \
    v13024;v00544;v02087 v03198;v08602 v09147 v12789 v13017;v02166 v03247;v08550 v09105 v12812 v12\
    979;v08576 v09130 v12822 v12998;v09806 v11082 v13505 v14727;v09799 v11076 v13599 v14780;v0981\
    3 v11089 v13498 v14787;v09827 v11108 v13552 v14819;v09841 v11095 v13585 v14805;v09848 v11102 v\
    13578 v14812;v00550;v01500 v02885;v07116 v08831 v09834 v12621;v00530;v01447 v02788;v07097 v088\
    03 v09799 v12586;v00560;v01463 v02843;v07109 v08817 v09820 v12607"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751/m6754 v03274/m6779;v01759/m6757 v03286/m6780;v01759/\
      m6760 v03307/m6781;v01759/m6761 v03286/m6782;v02861/m6762 v03561/m6783;v02785/m6762 v035\
      20/m6783;v02806/m6762 v03548/m6787;v02903/m6762 v03582/m6783;v02819/m6762 v03536/m6783;v\
      03286/m6767 v03665/m6789;v03274/m6767 v03641/m6789;v03286/m6768 v03653/m6789;v03286/m676\
      9 v03665/m6793;v03323/m6767 v03686/m6789;v03286/m6770 v03653/m6793;v00525/m6482;v02203/m\
      6751 v03263/m6773;v08596/m7723 v09142/m7725 v12826/m7729 v13024/m7734;v00544/m6483;v0208\
      7/m6752 v03198/m6775;v08602/m8102 v09147/m8107 v12789/m8111 v13017/m7773;v02166/m6751 v0\
      3247/m6773;v08550/m7723 v09105/m7725 v12812/m7728 v12979/m7734;v08576/m7723 v09130/m772\
      5 v12822/m7729 v12998/m7734;v09806/m8103 v11082/m8108 v13505/m8112 v14727/m8120;v09799/m\
      8103 v11076/m8108 v13599/m8113 v14780/m8120;v09813/m8103 v11089/m8108 v13498/m8113 v1478\
      7/m8120;v09827/m8103 v11108/m8108 v13552/m8112 v14819/m8120;v09841/m8103 v11095/m8108 v1\
      3585/m8112 v14805/m8120;v09848/m8103 v11102/m8108 v13578/m8113 v14812/m8120;v00550/m6481\
      \x3bv01500/m7162 v02885/m7165;v07116/m8104 v08831/m8110 v09834/m8114 v12621/m8122;v00530\
      /m6481;v01447/m7162 v02788/m7165;v07097/m8104 v08803/m8110 v09799/m8114 v12586/m8122;v00\
      560/m6483;v01463/m7162 v02843/m7165;v07109/m8104 v08817/m8110 v09820/m8114 v12607/m8122"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 69) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 39, Row030From000Claim (indexAfter (n := 69) 30 j) := by
  exact RowCheck000325.sound (fun j : Fin 39 => Row030From000Test (indexAfter (n := 69) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 69, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 69) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v01819 v03422;v01819 v03409;v03034 v03616;v0\
      2882 v03561;v02903 v03582;v03076 v03632;v02979 v03582;v03372 v03718;v03307 v03665;v0337\
      2 v03665;v03422 v03746;v03492 v03746;v03422 v03686;v00541;v02219 v03198;v08609 v09147 v1\
      2789 v12922;v00659;v02129 v03164;v08636 v09173 v12785 v12915;v02182 v03177;v08563 v0911\
      8 v12766 v12894;v08589 v09135 v12773 v12901;v09869 v11122 v13498 v14688;v09820 v11082 v1\
      3606 v14695;v09911 v11128 v13505 v14702;v09953 v11163 v13545 v14713;v09967 v11142 v1357\
      8 v14709;v09974 v11149 v13585 v14713;v00616;v01679 v03037;v07196 v08894 v09988 v12703;v0\
      0550;v01500 v02864;v07116 v08824 v09827 v12614;v00664;v01600 v02959;v07175 v08873 v0995\
      3 v12696"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6759 v03356/m6779;v01819/m6756 v03422/m6779;v01819/m675\
    8 v03409/m6779;v03034/m6762 v03616/m6783;v02882/m6762 v03561/m6784;v02903/m6763 v03582/m6787;v\
    03076/m6762 v03632/m6788;v02979/m6762 v03582/m6786;v03372/m6767 v03718/m6789;v03307/m6767 v036\
    65/m6791;v03372/m6768 v03665/m6792;v03422/m6769 v03746/m6791;v03492/m6767 v03746/m6792;v03422/\
    m6770 v03686/m6795;v00541/m6482;v02219/m6751 v03198/m6774;v08609/m7723 v09147/m8106 v12789/m77\
    29 v12922/m7734;v00659/m6482;v02129/m6752 v03164/m6775;v08636/m8102 v09173/m8106 v12785/m7729 \
    v12915/m7734;v02182/m6751 v03177/m6774;v08563/m7723 v09118/m7725 v12766/m7729 v12894/m7734;v08\
    589/m7723 v09135/m8106 v12773/m7729 v12901/m7734;v09869/m8103 v11122/m8108 v13498/m8112 v14688\
    /m8120;v09820/m8103 v11082/m8109 v13606/m8112 v14695/m8120;v09911/m8103 v11128/m8109 v13505/m8\
    113 v14702/m8120;v09953/m8103 v11163/m8109 v13545/m8112 v14713/m8121;v09967/m8103 v11142/m810\
    9 v13578/m8112 v14709/m8121;v09974/m8103 v11149/m8109 v13585/m8113 v14713/m8120;v00616/m6481;v\
    01679/m7162 v03037/m7165;v07196/m8104 v08894/m8110 v09988/m8114 v12703/m8123;v00550/m6482;v015\
    00/m7163 v02864/m7165;v07116/m8105 v08824/m8110 v09827/m8114 v12614/m8122;v00664/m6482;v01600/\
    m7162 v02959/m7188;v07175/m8104 v08873/m8110 v09953/m8114 v12696/m8123"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 69) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 38, Row031From000Claim (indexAfter (n := 69) 31 j) := by
  exact RowCheck000325.sound (fun j : Fin 38 => Row031From000Test (indexAfter (n := 69) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 69, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 69) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows032From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775 v03464;v01791 v03372;v02861 v03561;v02806 v03548;v0278\
    5 v03520;v02882 v03561;v02840 v03548;v03393 v03730;v03286 v03665;v03409 v03686;v03335 v03702;v\
    03443 v03730;v03356 v03665;v00544;v02087 v03198;v08602 v09147 v12789 v13017;v00579;v02029 v030\
    90;v08616 v09154 v12746 v13004;v02066 v03127;v08556 v09111 v12759 v12972;v08582 v09135 v12773 \
    v12991;v09876 v11156 v13465 v14773;v09827 v11108 v13552 v14819;v09918 v11189 v13484 v14851;v09\
    981 v11243 v13519 v14869;v09995 v11216 v13526 v14862;v10002 v11236 v13538 v14876;v00644;v0157\
    9 v03001;v07168 v08880 v09960 v12717;v00560;v01463 v02843;v07109 v08817 v09820 v12607;v00595;v\
    01521 v02925;v07155 v08866 v09946 v12710"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6760 v03464/m6781;v01791/m6820 v03372/m6782;v02861/m67\
    63 v03561/m6787;v02806/m6762 v03548/m6787;v02785/m6763 v03520/m6787;v02882/m6763 v03561/m6788;\
    v02840/m6763 v03548/m6788;v03393/m6767 v03730/m6789;v03286/m6769 v03665/m6793;v03409/m6768 v03\
    686/m6790;v03335/m6769 v03702/m6793;v03443/m6769 v03730/m6794;v03356/m6769 v03665/m6853;v00544\
    /m6483;v02087/m6752 v03198/m6775;v08602/m8102 v09147/m8107 v12789/m8111 v13017/m7773;v00579/m6\
    483;v02029/m6752 v03090/m6775;v08616/m8102 v09154/m8107 v12746/m8111 v13004/m7773;v02066/m675\
    2 v03127/m6775;v08556/m8102 v09111/m8107 v12759/m8111 v12972/m7773;v08582/m8102 v09135/m8107 v\
    12773/m8111 v12991/m7773;v09876/m8103 v11156/m8108 v13465/m8112 v14773/m8120;v09827/m8103 v111\
    08/m8108 v13552/m8112 v14819/m8120;v09918/m8103 v11189/m8108 v13484/m8113 v14851/m8120;v09981/\
    m8103 v11243/m8108 v13519/m8112 v14869/m8121;v09995/m8103 v11216/m8108 v13526/m8112 v14862/m81\
    21;v10002/m8103 v11236/m8108 v13538/m8112 v14876/m8121;v00644/m6481;v01579/m7162 v03001/m7188;\
    v07168/m8104 v08880/m8110 v09960/m8114 v12717/m8122;v00560/m6483;v01463/m7162 v02843/m7165;v07\
    109/m8104 v08817/m8110 v09820/m8114 v12607/m8122;v00595/m6483;v01521/m7162 v02925/m7188;v07155\
    /m8104 v08866/m8110 v09946/m8114 v12710/m8122"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 69) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 37, Row032From000Claim (indexAfter (n := 69) 32 j) := by
  exact RowCheck000325.sound (fun j : Fin 37 => Row032From000Test (indexAfter (n := 69) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 69, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 69) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v02958 v03582;v02840 v03548;v02819 v03536;v0297\
    9 v03582;v02945 v03548;v03422 v03746;v03307 v03665;v03422 v03686;v03372 v03718;v03492 v03746;v\
    03372 v03665;v00541;v02219 v03198;v08609 v09147 v12789 v12922;v00611;v02108 v03148;v08623 v091\
    61 v12780 v12908;v02182 v03177;v08563 v09118 v12766 v12894;v08589 v09135 v12773 v12901;v09883 \
    v11163 v13512 v14745;v09834 v11108 v13611 v14794;v09925 v11189 v13512 v14833;v09988 v11250 v13\
    559 v14844;v10016 v11223 v13592 v14837;v10023 v11236 v13592 v14851;v00664;v01600 v02904;v0717\
    5 v08859 v09883 v12664;v00560;v01463 v02807;v07109 v08810 v09806 v12593;v00623;v01542 v02820;v\
    07162 v08845 v09869 v12657"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6821 v03356/m6781;v02958/m6763 v03582/m6850;v028\
      40/m6762 v03548/m6850;v02819/m6763 v03536/m6787;v02979/m6763 v03582/m6851;v02945/m6762 v\
      03548/m6851;v03422/m6767 v03746/m6789;v03307/m6769 v03665/m6852;v03422/m6768 v03686/m679\
      2;v03372/m6769 v03718/m6793;v03492/m6769 v03746/m6794;v03372/m6770 v03665/m6854;v00541/m\
      6484;v02219/m6752 v03198/m6845;v08609/m8102 v09147/m8132 v12789/m7767 v12922/m7773;v0061\
      1/m6484;v02108/m6752 v03148/m6775;v08623/m8102 v09161/m8107 v12780/m7767 v12908/m7773;v0\
      2182/m6752 v03177/m6845;v08563/m8102 v09118/m8107 v12766/m7767 v12894/m7773;v08589/m810\
      2 v09135/m8132 v12773/m7767 v12901/m7773;v09883/m8103 v11163/m8108 v13512/m8112 v14745/m\
      8120;v09834/m8103 v11108/m8109 v13611/m8113 v14794/m8120;v09925/m8103 v11189/m8109 v1351\
      2/m8113 v14833/m8121;v09988/m8103 v11250/m8108 v13559/m8112 v14844/m8121;v10016/m8103 v1\
      1223/m8108 v13592/m8112 v14837/m8121;v10023/m8103 v11236/m8109 v13592/m8113 v14851/m8121\
      \x3bv00664/m6481;v01600/m7163 v02904/m7188;v07175/m8105 v08859/m8110 v09883/m8114 v12664\
      /m8122;v00560/m6484;v01463/m7163 v02807/m7188;v07109/m8105 v08810/m8110 v09806/m8114 v12\
      593/m8122;v00623/m6483;v01542/m7162 v02820/m7188;v07162/m8104 v08845/m8110 v09869/m8114 \
      v12657/m8122"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 69) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 36, Row033From000Claim (indexAfter (n := 69) 33 j) := by
  exact RowCheck000325.sound (fun j : Fin 36 => Row033From000Test (indexAfter (n := 69) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 69, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 69) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows032From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775 v03464;v01807 v03480;v01759 v03307;v01791 v03372;v018\
    19 v03422;v03335 v03702;v03393 v03730;v03443 v03730;v03286 v03665;v03356 v03665;v03409 v03686;\
    v00644;v01579 v03001;v07168 v08880 v09960 v12717;v00560;v01463 v02843;v07109 v08817 v09820 v12\
    607;v01558 v02946;v07135 v08691 v09911 v12678;v07182 v08782 v09974 v12728;v09855 v13458 v1111\
    5 v14720;v09876 v13465 v11156 v14773;v09890 v13472 v11135 v14759;v09806 v13505 v11082 v14727;v\
    09862 v13479 v11128 v14734;v09897 v13491 v11149 v14766;v00585;v01658 v03058;v07189 v08901 v100\
    09 v12735;v00644;v01579 v03001;v07168 v08880 v09960 v12717;v00550;v01500 v02885;v07116 v08831 \
    v09834 v12621"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6822 v03464/m6855;v01807/m6822 v03480/m6855;v01\
      759/m6822 v03307/m6855;v01791/m6823 v03372/m6856;v01819/m6823 v03422/m6858;v03335/m6831 \
      v03702/m6859;v03393/m6831 v03730/m6859;v03443/m6831 v03730/m6860;v03286/m6831 v03665/m68\
      59;v03356/m6831 v03665/m6860;v03409/m6831 v03686/m6863;v00644/m6486;v01579/m6816 v03001/\
      m6846;v07168/m7753 v08880/m7760 v09960/m7768 v12717/m7775;v00560/m6485;v01463/m6816 v028\
      43/m6847;v07109/m7753 v08817/m7760 v09820/m7768 v12607/m7775;v01558/m6816 v02946/m6846;v\
      07135/m7753 v08691/m7760 v09911/m7768 v12678/m7775;v07182/m7753 v08782/m7760 v09974/m776\
      8 v12728/m7775;v09855/m8125 v13458/m8133 v11115/m8139 v14720/m8147;v09876/m8125 v13465/m\
      8133 v11156/m8139 v14773/m8147;v09890/m8125 v13472/m8133 v11135/m8139 v14759/m8147;v0980\
      6/m8125 v13505/m8133 v11082/m8139 v14727/m8147;v09862/m8125 v13479/m8134 v11128/m8139 v1\
      4734/m8147;v09897/m8125 v13491/m8133 v11149/m8139 v14766/m8147;v00585/m6485;v01658/m718\
      4 v03058/m7190;v07189/m8128 v08901/m8136 v10009/m8142 v12735/m8151;v00644/m6485;v01579/m\
      7184 v03001/m7189;v07168/m8128 v08880/m8136 v09960/m8142 v12717/m8151;v00550/m6485;v0150\
      0/m7184 v02885/m7190;v07116/m8128 v08831/m8136 v09834/m8142 v12621/m8151"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 034 from column 000. -/
def Row034From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 69) : Prop := Row034From000Test j = true

theorem Row034From000Tail : ∀ j : Fin 35, Row034From000Claim (indexAfter (n := 69) 34 j) := by
  exact RowCheck000325.sound (fun j : Fin 35 => Row034From000Test (indexAfter (n := 69) 34 j))
    (by checked_rfl)

theorem Row034From000Check : ∀ j : Fin 69, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 69) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775 v03464;v01759 v03307;v01819 v03422;v01791 v03372;v03\
    393 v03730;v03335 v03702;v03443 v03730;v03286 v03665;v03409 v03686;v03356 v03665;v00585;v0165\
    8 v03058;v07189 v08901 v10009 v12735;v00550;v01500 v02885;v07116 v08831 v09834 v12621;v01637 v\
    02982;v07142 v08705 v09925 v12689;v07202 v08796 v10023 v12742;v09876 v13465 v11156 v14773;v099\
    81 v13519 v11243 v14869;v09995 v13526 v11216 v14862;v09827 v13552 v11108 v14819;v09918 v13484 \
    v11189 v14851;v10002 v13538 v11236 v14876;v00644;v01579 v03001;v07168 v08880 v09960 v12717;v00\
    595;v01521 v02925;v07155 v08866 v09946 v12710;v00560;v01463 v02843;v07109 v08817 v09820 v12607"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6824 v03464/m6857;v01759/m6824 v03307/m6857;v0\
      1819/m6826 v03422/m6856;v01791/m6825 v03372/m6858;v03393/m6831 v03730/m6859;v03335/m683\
      2 v03702/m6861;v03443/m6832 v03730/m6863;v03286/m6832 v03665/m6861;v03409/m6833 v03686/m\
      6860;v03356/m6832 v03665/m6862;v00585/m6486;v01658/m6816 v03058/m6847;v07189/m7753 v0890\
      1/m7760 v10009/m7768 v12735/m7775;v00550/m6486;v01500/m6816 v02885/m6847;v07116/m7753 v0\
      8831/m7760 v09834/m7768 v12621/m7775;v01637/m6816 v02982/m6847;v07142/m7753 v08705/m776\
      0 v09925/m7768 v12689/m7775;v07202/m7753 v08796/m7760 v10023/m7768 v12742/m7775;v09876/m\
      8125 v13465/m8133 v11156/m8139 v14773/m8147;v09981/m8125 v13519/m8133 v11243/m8139 v1486\
      9/m8146;v09995/m8125 v13526/m8133 v11216/m8139 v14862/m8146;v09827/m8125 v13552/m8133 v1\
      1108/m8139 v14819/m8147;v09918/m8125 v13484/m8134 v11189/m8139 v14851/m8147;v10002/m812\
      5 v13538/m8133 v11236/m8139 v14876/m8147;v00644/m6485;v01579/m7184 v03001/m7189;v07168/m\
      8128 v08880/m8136 v09960/m8142 v12717/m8151;v00595/m6486;v01521/m7184 v02925/m7189;v0715\
      5/m8128 v08866/m8136 v09946/m8142 v12710/m8151;v00560/m6486;v01463/m7184 v02843/m7190;v0\
      7109/m8128 v08817/m8136 v09820/m8142 v12607/m8151"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 035 from column 000. -/
def Row035From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 69) : Prop := Row035From000Test j = true

theorem Row035From000Tail : ∀ j : Fin 34, Row035From000Claim (indexAfter (n := 69) 35 j) := by
  exact RowCheck000325.sound (fun j : Fin 34 => Row035From000Test (indexAfter (n := 69) 35 j))
    (by checked_rfl)

theorem Row035From000Check : ∀ j : Fin 69, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 69) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block032 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block032



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block032.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block032.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row057From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row058From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row059From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row060From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row061From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row062From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row063From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row064From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row065From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row066From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row067From000,
  EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row068From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

/-- The gluing-cell identity asserted by the stored witness. -/
abbrev gluingWitness (i j : Fin block.flags.size) : Prop :=
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j)

/-- The collection of checked gluing identities for the given flag row. -/
abbrev cellsAtRow (i : Fin block.flags.size) : Prop :=
  ∀ j, i ≤ j → gluingWitness i j

theorem cellsSlice0 : ∀ k : Fin (indexSliceWidth 69 (0 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (0 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row000From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row001From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row002From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row003From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row004From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row005From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row006From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows000From000.Row007From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row008From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row009From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row010From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row011From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row012From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row013From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row014From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows008From000.Row015From000OK

theorem cellsSlice1 : ∀ k : Fin (indexSliceWidth 69 (1 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (1 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row016From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row017From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row018From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row019From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row020From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row021From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row022From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows016From000.Row023From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row024From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row025From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row026From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row027From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row028From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row029From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row030From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows024From000.Row031From000OK

theorem cellsSlice2 : ∀ k : Fin (indexSliceWidth 69 (2 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (2 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row032From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row033From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row034From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row035From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row036From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row037From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row038From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows032From000.Row039From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row040From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row041From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row042From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row043From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row044From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row045From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row046From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows040From000.Row047From000OK

theorem cellsSlice3 : ∀ k : Fin (indexSliceWidth 69 (3 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (3 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row048From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row049From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row050From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row051From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row052From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row053From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row054From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows048From000.Row055From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row056From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row057From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row058From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row059From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row060From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row061From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row062From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows056From000.Row063From000OK

theorem cellsSlice4 : ∀ k : Fin (indexSliceWidth 69 (4 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (4 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row064From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row065From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row066From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row067From000OK
  · exact EN.Certificate.ReplayGluingRows.Block032.Rows064From000.Row068From000OK

theorem cellsAll : ∀ i : Fin block.flags.size, cellsAtRow i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact cellsSlice0
  · exact cellsSlice1
  · exact cellsSlice2
  · exact cellsSlice3
  · exact cellsSlice4

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) : ∃ F G, decodeFlag root
    block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) :=
  cellsAll i j hupper


theorem flagPresent (i : Fin block.flags.size) : (decodeFlag root block.flags[i.val]).isSome := by
  obtain ⟨F, G, hF, hG, h⟩ := cellsOK i i le_rfl
  simp [hF]

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  (decodeFlag root block.flags[i.val]).get (flagPresent i)

theorem decode_eq (i : Fin block.flags.size) : decodeFlag root block.flags[i.val] = some (flags
    i) :=
  (Option.some_get (flagPresent i)).symm

theorem keys_eq (i j : Fin block.flags.size) (hupper : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  obtain ⟨F, G, hf, hg, hkeys⟩ := cellsOK i j hupper
  rw [decode_eq i, Option.some.injEq] at hf
  rw [decode_eq j, Option.some.injEq] at hg
  rw [hf, hg]
  exact hkeys



theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block032.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block032.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block032.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block032.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block032
end
end
