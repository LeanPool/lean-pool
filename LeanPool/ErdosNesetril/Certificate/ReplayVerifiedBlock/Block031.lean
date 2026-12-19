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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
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
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block031Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock031.B0003

/-! Check gluing witnesses and assemble the verified table for block 031. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock031.B0000 -/
section
/- ENReplay.Batches.GluingBlock031.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows000From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00069;v00091;v00091;v00074;v00269;v00100;v00304;v00328;v00092;v00363;v00074;v00269;v0009\
      2;v00363;v00100;v00304;v00328;v00524;v00540;v00540;v00540;v00540;v00070;v00446;v00092;v0\
      0363;v00092;v00363;v00422;v00575;v00540;v00610;v00634;v00658;v00575;v00634;v00540;v00610\
      \x3bv00658;v00677;v00693;v00693;v00693;v00693;v00717;v00985;v00093;v00383;v00925;v00093;\
      v00383;v00925;v00435;v00969;v00074;v00270;v01954;v00100;v00305;v01975;v00329;v01864;v000\
      92;v00364;v01991;v01917;v00074;v00270;v01954"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00069/m6465;v00091/m6465;v00091/m6467;v00074/m6467;v00269/m6471;v00100/m6465;v00304/m647\
      1;v00328/m6471;v00092/m6469;v00363/m6471;v00074/m6465;v00269/m6473;v00092/m6466;v00363/m\
      6473;v00100/m6467;v00304/m6473;v00328/m6473;v00524/m6475;v00540/m6475;v00540/m6476;v0054\
      0/m6477;v00540/m6478;v00070/m6465;v00446/m6479;v00092/m6465;v00363/m6479;v00092/m6467;v0\
      0363/m6480;v00422/m6479;v00575/m6481;v00540/m6481;v00610/m6481;v00634/m6481;v00658/m6481\
      \x3bv00575/m6485;v00634/m6485;v00540/m6485;v00610/m6485;v00658/m6485;v00677/m6489;v00693\
      /m6489;v00693/m6490;v00693/m6494;v00693/m6495;v00717/m6489;v00985/m6654;v00093/m6465;v00\
      383/m6479;v00925/m6654;v00093/m6467;v00383/m6480;v00925/m6656;v00435/m6479;v00969/m6654;\
      v00074/m6467;v00270/m6471;v01954/m7625;v00100/m6465;v00305/m6471;v01975/m7625;v00329/m64\
      71;v01864/m7625;v00092/m6469;v00364/m6471;v01991/m7625;v01917/m7625;v00074/m6465;v00270/\
      m6473;v01954/m7627"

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
    00693;v00693;v00717;v00693;v00925;v00078;v00289;v00876;v00106;v00317;v00892;v00348;v00904;v001\
    00;v00305;v01975;v00074;v00270;v01954;v00329;v01864;v00092;v00364;v01991;v01917;v00092;v00364;\
    v01991"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00069/m6466;v00091/m6468;v00100/m6465;v00304/m6471;v00074/m6468;v00269/m6472;v00328/m6472;v0\
    0092/m6470;v00363/m6472;v00092/m6466;v00363/m6473;v00070/m6466;v00446/m6473;v00092/m6468;v0036\
    3/m6474;v00422/m6473;v00540/m6475;v00575/m6475;v00610/m6475;v00634/m6475;v00658/m6475;v00092/m\
    6465;v00363/m6479;v00074/m6466;v00269/m6479;v00100/m6468;v00304/m6479;v00328/m6479;v00540/m648\
    1;v00524/m6481;v00540/m6482;v00540/m6483;v00540/m6484;v00634/m6485;v00575/m6486;v00540/m6486;v\
    00658/m6487;v00610/m6486;v00693/m6489;v00677/m6491;v00693/m6493;v00693/m6496;v00717/m6491;v006\
    93/m6497;v00925/m6654;v00078/m6466;v00289/m6479;v00876/m6654;v00106/m6468;v00317/m6479;v00892/\
    m6654;v00348/m6479;v00904/m6654;v00100/m6465;v00305/m6471;v01975/m7625;v00074/m6468;v00270/m64\
    72;v01954/m7626;v00329/m6472;v01864/m7626;v00092/m6470;v00364/m6472;v01991/m7626;v01917/m7626;\
    v00092/m6466;v00364/m6473;v01991/m7627"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows000From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00069;v00092;v00363;v00092;v00363;v00422;v00070;v00446;v00100;v00304;v00092;v00363;v00074;v\
    00269;v00328;v00540;v00634;v00658;v00575;v00610;v00092;v00363;v00100;v00304;v00074;v00269;v003\
    28;v00634;v00540;v00658;v00575;v00610;v00540;v00540;v00524;v00540;v00540;v00693;v00693;v00717;\
    v00677;v00693;v00693;v00925;v00106;v00317;v00892;v00078;v00289;v00876;v00348;v00904;v00092;v00\
    364;v01991;v00092;v00364;v01991;v00423;v01885;v00070;v00447;v02012;v01938;v00100;v00305;v01975"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00069/m6470;v00092/m6469;v00363/m6471;v00092/m6470;v00363/m6472;v00422/m6471;v00070/m6\
      470;v00446/m6471;v00100/m6467;v00304/m6473;v00092/m6468;v00363/m6474;v00074/m6470;v00269\
      /m6474;v00328/m6474;v00540/m6477;v00634/m6475;v00658/m6476;v00575/m6477;v00610/m6477;v00\
      092/m6467;v00363/m6480;v00100/m6468;v00304/m6479;v00074/m6469;v00269/m6480;v00328/m6480;\
      v00634/m6481;v00540/m6483;v00658/m6482;v00575/m6483;v00610/m6483;v00540/m6485;v00540/m64\
      86;v00524/m6485;v00540/m6487;v00540/m6488;v00693/m6494;v00693/m6496;v00717/m6492;v00677/\
      m6500;v00693/m6502;v00693/m6503;v00925/m6656;v00106/m6468;v00317/m6479;v00892/m6654;v000\
      78/m6469;v00289/m6480;v00876/m6656;v00348/m6480;v00904/m6656;v00092/m6469;v00364/m6471;v\
      01991/m7625;v00092/m6470;v00364/m6472;v01991/m7626;v00423/m6471;v01885/m7625;v00070/m647\
      0;v00447/m6471;v02012/m7625;v01938/m7625;v00100/m6467;v00305/m6473;v01975/m7627"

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
      v00706;v00706;v00697;v00697;v00718;v00989;v00102;v00389;v00932;v00097;v00386;v00929;v004\
      38;v00975;v00078;v00290;v01964;v00106;v00318;v01982;v00349;v01874;v00093;v00384;v02001;v\
      01927;v00084;v00280;v01960"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00078/m6467;v00289/m6471;v00106/m6465;v00317/m6471;v00348/m6471;v00093/m6469;v00383/m\
      6471;v00084/m6465;v00279/m6473;v00101/m6466;v00373/m6473;v00101/m6469;v00308/m6474;v0033\
      8/m6473;v00530/m6477;v00560/m6475;v00560/m6476;v00550/m6477;v00550/m6478;v00075/m6467;v0\
      0450/m6480;v00101/m6465;v00373/m6479;v00096/m6467;v00367/m6480;v00426/m6480;v00595/m6481\
      \x3bv00560/m6481;v00623/m6481;v00644/m6483;v00664/m6484;v00579/m6485;v00638/m6485;v00544\
      /m6485;v00611/m6487;v00659/m6488;v00683/m6494;v00706/m6489;v00706/m6490;v00697/m6498;v00\
      697/m6499;v00718/m6505;v00989/m6656;v00102/m6465;v00389/m6479;v00932/m6654;v00097/m6467;\
      v00386/m6480;v00929/m6656;v00438/m6480;v00975/m6656;v00078/m6467;v00290/m6471;v01964/m76\
      25;v00106/m6465;v00318/m6471;v01982/m7625;v00349/m6471;v01874/m7625;v00093/m6469;v00384/\
      m6471;v02001/m7625;v01927/m7625;v00084/m6465;v00280/m6473;v01960/m7627"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows000From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00876 v02420;v00317;v00892 v02449;v00904 v02436;v00383;v00925 v02461;v00279;v01107 v\
      02552;v00308;v01120 v02586;v00373;v01120 v02586;v01141 v02565;v01446 v02785;v01462 v0284\
      0;v01462 v02806;v01499 v02882;v01499 v02861;v00273;v01162 v02717;v00308;v01120 v02586;v0\
      0367;v01204 v02738;v01217 v02675;v01520 v02924;v01462 v02840;v01541 v02819;v01578 v03000\
      \x3bv01599 v02958;v02028 v03089;v02049 v03110;v02086 v03197;v02107 v03147;v02128 v03163;\
      v02276 v03335;v02292 v03356;v02292 v03286;v02324 v03443;v02324 v03393;v02345 v03409;v040\
      50 v05665 v05665 v07861;v00311;v01130 v02596;v03986 v05525 v05525 v07743;v00370;v01211 v\
      02745;v04011 v05602 v05602 v07775;v01227 v02690;v04036 v05567 v05630 v07815;v00289;v0087\
      7 v02423;v04782 v06162 v07215 v12335;v00317;v00893 v02452;v04789 v06169 v07221 v12348;v0\
      0907 v02440;v04757 v06087 v07226 v12341;v00383;v00926 v02464;v04809 v06182 v07240 v12353\
      \x3bv04802 v06143 v07233 v12365;v00279;v01108 v02555;v05066 v06333 v09508 v12516"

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
      v04050/m7628 v05665/m7629 v05665/m7630 v07861/m7631;v00311/m6471;v01130/m6516 v02596/m65\
      39;v03986/m7628 v05525/m7629 v05525/m7630 v07743/m7631;v00370/m6471;v01211/m6516 v02745/\
      m6539;v04011/m7628 v05602/m7629 v05602/m7630 v07775/m7631;v01227/m6516 v02690/m6540;v040\
      36/m7628 v05567/m7629 v05630/m7630 v07815/m7631;v00289/m6471;v00877/m6506 v02423/m6528;v\
      04782/m7632 v06162/m7635 v07215/m7638 v12335/m7643;v00317/m6471;v00893/m6506 v02452/m652\
      8;v04789/m7632 v06169/m7635 v07221/m7638 v12348/m7643;v00907/m6507 v02440/m6529;v04757/m\
      7632 v06087/m7635 v07226/m7639 v12341/m7644;v00383/m6471;v00926/m6506 v02464/m6528;v0480\
      9/m7632 v06182/m7635 v07240/m7638 v12353/m7643;v04802/m7632 v06143/m7635 v07233/m7639 v1\
      2365/m7644;v00279/m6471;v01108/m6513 v02555/m6536;v05066/m7634 v06333/m7637 v09508/m764\
      2 v12516/m7647"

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
    97;v00932;v00087;v00295;v00883;v00107;v00320;v00896;v00354;v00914;v00106;v00318;v01982;v00078;\
    v00290;v01964;v00349;v01874;v00093;v00384;v02001;v01927;v00101;v00374;v01997"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00078/m6468;v00289/m6472;v00348/m6472;v00093/m6470;v00383/m6472;v00101/m6466;v00373/m647\
    3;v00075/m6468;v00450/m6474;v00096/m6468;v00367/m6474;v00426/m6474;v00560/m6475;v00595/m6475;v\
    00623/m6475;v00644/m6477;v00664/m6478;v00101/m6465;v00373/m6479;v00084/m6466;v00279/m6479;v001\
    01/m6470;v00308/m6480;v00338/m6479;v00560/m6481;v00530/m6483;v00560/m6482;v00550/m6483;v00550/\
    m6484;v00638/m6485;v00579/m6486;v00544/m6486;v00659/m6487;v00611/m6488;v00706/m6489;v00683/m64\
    96;v00706/m6493;v00697/m6500;v00718/m6504;v00697/m6501;v00932/m6654;v00087/m6466;v00295/m6479;\
    v00883/m6654;v00107/m6470;v00320/m6480;v00896/m6656;v00354/m6479;v00914/m6654;v00106/m6465;v00\
    318/m6471;v01982/m7625;v00078/m6468;v00290/m6472;v01964/m7626;v00349/m6472;v01874/m7626;v00093\
    /m6470;v00384/m6472;v02001/m7626;v01927/m7626;v00101/m6466;v00374/m6473;v01997/m7627"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows000From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00876 v02420;v00904 v02436;v00383;v00925 v02461;v00308;v01120 v02586;v00273;v0116\
      2 v02717;v00367;v01204 v02738;v01217 v02675;v01462 v02840;v01520 v02924;v01541 v02819;v0\
      1578 v03000;v01599 v02958;v00308;v01120 v02586;v00279;v01107 v02552;v00373;v01120 v02586\
      \x3bv01141 v02565;v01462 v02840;v01446 v02785;v01462 v02806;v01499 v02882;v01499 v02861;\
      v02049 v03110;v02028 v03089;v02086 v03197;v02128 v03163;v02107 v03147;v02292 v03356;v022\
      76 v03335;v02292 v03286;v02324 v03443;v02345 v03409;v02324 v03393;v03986 v05525 v05525 v\
      07743;v00285;v01114 v02559;v03967 v05490 v05490 v07711;v00379;v01135 v02601;v03973 v0550\
      4 v05504 v07717;v01156 v02580;v03979 v05497 v05511 v07723;v00317;v00893 v02452;v04789 v0\
      6169 v07221 v12348;v00289;v00877 v02423;v04782 v06162 v07215 v12335;v00907 v02440;v0475\
      7 v06087 v07226 v12341;v00383;v00926 v02464;v04809 v06182 v07240 v12353;v04802 v06143 v0\
      7233 v12365;v00308;v01123 v02592;v05073 v06340 v09520 v12528"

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
      02345/m6524 v03409/m6548;v02324/m6526 v03393/m6548;v03986/m7628 v05525/m7629 v05525/m763\
      0 v07743/m7631;v00285/m6472;v01114/m6516 v02559/m6539;v03967/m7628 v05490/m7629 v05490/m\
      7630 v07711/m7631;v00379/m6472;v01135/m6517 v02601/m6540;v03973/m7628 v05504/m7629 v0550\
      4/m7630 v07717/m7631;v01156/m6517 v02580/m6540;v03979/m7628 v05497/m7629 v05511/m7630 v0\
      7723/m7631;v00317/m6471;v00893/m6506 v02452/m6528;v04789/m7632 v06169/m7635 v07221/m763\
      8 v12348/m7643;v00289/m6472;v00877/m6508 v02423/m6533;v04782/m7633 v06162/m7636 v07215/m\
      7640 v12335/m7645;v00907/m6509 v02440/m6534;v04757/m7633 v06087/m7636 v07226/m7641 v1234\
      1/m7646;v00383/m6472;v00926/m6508 v02464/m6533;v04809/m7633 v06182/m7636 v07240/m7640 v1\
      2353/m7645;v04802/m7633 v06143/m7636 v07233/m7641 v12365/m7646;v00308/m6472;v01123/m651\
      2 v02592/m6535;v05073/m7634 v06340/m7637 v09520/m7642 v12528/m7647"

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
      08 v03307;v02372 v03492;v02372 v03422;v02372 v03422;v04056 v05651 v05651 v07835;v00344;v\
      01151 v02575;v03992 v05518 v05518 v07730;v00429;v01232 v02685;v04017 v05595 v05595 v0776\
      2;v01266 v02669;v04043 v05560 v05623 v07794;v00348;v00905 v02437;v04795 v06175 v07226 v1\
      2341;v00348;v00905 v02437;v04795 v06175 v07226 v12341;v00958 v02450;v04764 v06094 v0725\
      2 v12378;v00435;v00970 v02478;v04828 v06195 v07269 v12383;v04822 v06150 v07263 v12401;v0\
      0338;v01144 v02571;v05080 v06347 v09513 v12521"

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
      v02372/m6527 v03422/m6550;v04056/m7628 v05651/m7629 v05651/m7630 v07835/m7631;v00344/m64\
      72;v01151/m6516 v02575/m6539;v03992/m7628 v05518/m7629 v05518/m7630 v07730/m7631;v00429/\
      m6471;v01232/m6517 v02685/m6539;v04017/m7628 v05595/m7629 v05595/m7630 v07762/m7631;v012\
      66/m6516 v02669/m6539;v04043/m7628 v05560/m7629 v05623/m7630 v07794/m7631;v00348/m6471;v\
      00905/m6506 v02437/m6530;v04795/m7632 v06175/m7635 v07226/m7638 v12341/m7643;v00348/m647\
      2;v00905/m6508 v02437/m6532;v04795/m7633 v06175/m7636 v07226/m7640 v12341/m7645;v00958/m\
      6506 v02450/m6530;v04764/m7632 v06094/m7635 v07252/m7638 v12378/m7643;v00435/m6471;v0097\
      0/m6506 v02478/m6530;v04828/m7632 v06195/m7635 v07269/m7638 v12383/m7643;v04822/m7632 v0\
      6150/m7635 v07263/m7638 v12401/m7643;v00338/m6471;v01144/m6512 v02571/m6535;v05080/m763\
      4 v06347/m7637 v09513/m7642 v12521/m7647"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows008From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00071;v00459;v00101;v00308;v00096;v00367;v00075;v00273;v00332;v00550;v00644;v00664;v0\
    0585;v00616;v00096;v00367;v00101;v00308;v00075;v00273;v00332;v00644;v00550;v00664;v00585;v0061\
    6;v00544;v00544;v00525;v00541;v00541;v00697;v00697;v00718;v00678;v00694;v00694;v00929;v00107;v\
    00320;v00896;v00079;v00292;v00880;v00351;v00910;v00093;v00384;v02001;v00093;v00384;v02001;v004\
    36;v01892;v00071;v00460;v02019;v01945;v00101;v00309;v01978"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00071/m6470;v00459/m6471;v00101/m6469;v00308/m6474;v00096/m6468;v00367/m6474;v00075/m\
    6470;v00273/m6474;v00332/m6474;v00550/m6477;v00644/m6477;v00664/m6477;v00585/m6477;v00616/m647\
    7;v00096/m6467;v00367/m6480;v00101/m6470;v00308/m6480;v00075/m6469;v00273/m6480;v00332/m6480;v\
    00644/m6483;v00550/m6483;v00664/m6483;v00585/m6483;v00616/m6483;v00544/m6485;v00544/m6486;v005\
    25/m6487;v00541/m6487;v00541/m6488;v00697/m6498;v00697/m6500;v00718/m6503;v00678/m6503;v00694/\
    m6502;v00694/m6503;v00929/m6656;v00107/m6470;v00320/m6480;v00896/m6656;v00079/m6469;v00292/m64\
    80;v00880/m6656;v00351/m6480;v00910/m6656;v00093/m6469;v00384/m6471;v02001/m7625;v00093/m6470;\
    v00384/m6472;v02001/m7626;v00436/m6471;v01892/m7625;v00071/m6470;v00460/m6471;v02019/m7625;v01\
    945/m7625;v00101/m6469;v00309/m6474;v01978/m7648"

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
      8;v02404 v03443;v02404 v03443;v04011 v05602 v05602 v07775;v00379;v01135 v02601;v03973 v0\
      5504 v05504 v07717;v00453;v01177 v02732;v03998 v05581 v05581 v07749;v01198 v02656;v0400\
      4 v05546 v05588 v07755;v00383;v00926 v02464;v04809 v06182 v07240 v12353;v00383;v00926 v0\
      2464;v04809 v06182 v07240 v12353;v00972 v02484;v04776 v06100 v07269 v12383;v00459;v0098\
      6 v02496;v04846 v06201 v07292 v12407;v04840 v06156 v07286 v12417;v00373;v01121 v02589;v0\
      5101 v06354 v09520 v12528"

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
      02388/m6522 v03508/m6547;v02404/m6522 v03443/m6549;v02404/m6524 v03443/m6550;v04011/m762\
      8 v05602/m7629 v05602/m7630 v07775/m7631;v00379/m6472;v01135/m6517 v02601/m6540;v03973/m\
      7628 v05504/m7629 v05504/m7630 v07717/m7631;v00453/m6471;v01177/m6517 v02732/m6540;v0399\
      8/m7628 v05581/m7629 v05581/m7630 v07749/m7631;v01198/m6517 v02656/m6540;v04004/m7628 v0\
      5546/m7629 v05588/m7630 v07755/m7631;v00383/m6471;v00926/m6506 v02464/m6528;v04809/m763\
      2 v06182/m7635 v07240/m7638 v12353/m7643;v00383/m6472;v00926/m6508 v02464/m6533;v04809/m\
      7633 v06182/m7636 v07240/m7640 v12353/m7645;v00972/m6507 v02484/m6531;v04776/m7632 v0610\
      0/m7635 v07269/m7639 v12383/m7644;v00459/m6471;v00986/m6506 v02496/m6528;v04846/m7632 v0\
      6201/m7635 v07292/m7638 v12407/m7643;v04840/m7632 v06156/m7635 v07286/m7639 v12417/m7644\
      \x3bv00373/m6471;v01121/m6513 v02589/m6536;v05101/m7634 v06354/m7637 v09520/m7659 v12528\
      /m7663"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows008From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00078;v00289;v00093;v00383;v00106;v00317;v00348;v00530;v00550;v00550;v00560;v0\
      0560;v00075;v00450;v00096;v00367;v00101;v00373;v00426;v00579;v00544;v00611;v00638;v00659\
      \x3bv00595;v00644;v00560;v00623;v00664;v00683;v00697;v00697;v00706;v00706;v00718;v00989;\
      v00097;v00386;v00929;v00102;v00389;v00932;v00438;v00975;v00084;v00280;v01960;v00101;v003\
      09;v01978;v00339;v01870;v00101;v00374;v01997;v01923;v00078;v00290;v01964"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00078/m6465;v00289/m6473;v00093/m6466;v00383/m6473;v00106/m6467;v00317/m6473;v\
      00348/m6473;v00530/m6475;v00550/m6475;v00550/m6476;v00560/m6477;v00560/m6478;v00075/m646\
      5;v00450/m6479;v00096/m6465;v00367/m6479;v00101/m6467;v00373/m6480;v00426/m6479;v00579/m\
      6481;v00544/m6481;v00611/m6482;v00638/m6481;v00659/m6484;v00595/m6485;v00644/m6486;v0056\
      0/m6485;v00623/m6485;v00664/m6488;v00683/m6489;v00697/m6491;v00697/m6492;v00706/m6494;v0\
      0706/m6495;v00718/m6501;v00989/m6654;v00097/m6465;v00386/m6479;v00929/m6654;v00102/m6467\
      \x3bv00389/m6480;v00932/m6656;v00438/m6479;v00975/m6654;v00084/m6465;v00280/m6471;v01960\
      /m7625;v00101/m6466;v00309/m6472;v01978/m7626;v00339/m6471;v01870/m7625;v00101/m6469;v00\
      374/m6471;v01997/m7625;v01923/m7625;v00078/m6465;v00290/m6473;v01964/m7627"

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
      v02345 v03409;v04050 v05665 v05665 v07861;v00370;v01211 v02745;v04011 v05602 v05602 v077\
      75;v00311;v01130 v02596;v03986 v05525 v05525 v07743;v01227 v02690;v04036 v05567 v05630 v\
      07815;v00279;v01108 v02555;v05066 v06333 v09508 v12516;v00373;v01121 v02589;v05101 v0635\
      4 v09520 v12528;v01142 v02568;v05087 v06228 v09513 v12521;v00308;v01123 v02592;v05073 v0\
      6340 v09520 v12528;v05094 v06305 v09527 v12538;v00289;v00877 v02423;v04782 v06162 v0721\
      5 v12335"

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
    v02292/m6588 v03356/m6612;v02292/m6589 v03286/m6612;v02345/m6588 v03409/m6612;v04050/m7649 v05\
    665/m7650 v05665/m7651 v07861/m7652;v00370/m6473;v01211/m6582 v02745/m6604;v04011/m7649 v05602\
    /m7650 v05602/m7651 v07775/m7652;v00311/m6473;v01130/m6582 v02596/m6604;v03986/m7649 v05525/m7\
    650 v05525/m7651 v07743/m7652;v01227/m6582 v02690/m6605;v04036/m7649 v05567/m7650 v05630/m765\
    1 v07815/m7652;v00279/m6473;v01108/m6510 v02555/m6595;v05066/m7653 v06333/m7655 v09508/m7657 v\
    12516/m7662;v00373/m6473;v01121/m6510 v02589/m6595;v05101/m7653 v06354/m7655 v09520/m7657 v125\
    28/m7661;v01142/m6510 v02568/m6595;v05087/m7653 v06228/m7655 v09513/m7657 v12521/m7661;v00308/\
    m6474;v01123/m6511 v02592/m6596;v05073/m7653 v06340/m7655 v09520/m7658 v12528/m7662;v05094/m76\
    53 v06305/m7655 v09527/m7658 v12538/m7662;v00289/m6473;v00877/m6576 v02423/m6597;v04782/m7654 \
    v06162/m7656 v07215/m7660 v12335/m7664"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock031.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows008From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v00071;v00459;v00093;v00383;v00435;v00550;v00585;v00616;v00644;v00664;v00096;v0036\
    7;v00075;v00273;v00101;v00308;v00332;v00544;v00525;v00541;v00544;v00541;v00644;v00585;v00550;v\
    00664;v00616;v00697;v00678;v00694;v00697;v00718;v00694;v00929;v00079;v00292;v00880;v00107;v003\
    20;v00896;v00351;v00910;v00101;v00309;v01978;v00075;v00274;v01957;v00333;v01867;v00096;v00368;\
    v01994;v01920;v00093;v00384;v02001"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v00071/m6466;v00459/m6473;v00093/m6468;v00383/m6474;v00435/m6473;v00550/m6475;v005\
    85/m6475;v00616/m6475;v00644/m6475;v00664/m6475;v00096/m6465;v00367/m6479;v00075/m6466;v00273/\
    m6479;v00101/m6468;v00308/m6479;v00332/m6479;v00544/m6481;v00525/m6482;v00541/m6482;v00544/m64\
    83;v00541/m6484;v00644/m6486;v00585/m6486;v00550/m6486;v00664/m6486;v00616/m6486;v00697/m6491;\
    v00678/m6574;v00694/m6493;v00697/m6496;v00718/m6574;v00694/m6497;v00929/m6654;v00079/m6466;v00\
    292/m6479;v00880/m6654;v00107/m6468;v00320/m6479;v00896/m6654;v00351/m6479;v00910/m6654;v00101\
    /m6466;v00309/m6472;v01978/m7626;v00075/m6468;v00274/m6472;v01957/m7626;v00333/m6472;v01867/m7\
    626;v00096/m6468;v00368/m6472;v01994/m7626;v01920/m7626;v00093/m6466;v00384/m6473;v02001/m7627"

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
      02324 v03443;v02388 v03508;v02404 v03443;v02324 v03443;v02345 v03323;v02404 v03443;v0401\
      1 v05602 v05602 v07775;v00453;v01177 v02732;v03998 v05581 v05581 v07749;v00379;v01135 v0\
      2601;v03973 v05504 v05504 v07717;v01198 v02656;v04004 v05546 v05588 v07755;v00373;v0112\
      1 v02589;v05101 v06354 v09520 v12528;v00450;v01163 v02720;v05206 v06396 v09574 v12566;v0\
      1184 v02644;v05185 v06249 v09541 v12549;v00367;v01205 v02741;v05136 v06375 v09581 v12573\
      \x3bv05199 v06326 v09593 v12582;v00383;v00926 v02464;v04809 v06182 v07240 v12353"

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
      \x3bv04011/m7649 v05602/m7650 v05602/m7651 v07775/m7652;v00453/m6473;v01177/m6583 v02732\
      /m6605;v03998/m7649 v05581/m7650 v05581/m7651 v07749/m7652;v00379/m6474;v01135/m6583 v02\
      601/m6605;v03973/m7649 v05504/m7650 v05504/m7651 v07717/m7652;v01198/m6583 v02656/m6605;\
      v04004/m7649 v05546/m7650 v05588/m7651 v07755/m7652;v00373/m6473;v01121/m6510 v02589/m65\
      95;v05101/m7653 v06354/m7655 v09520/m7657 v12528/m7661;v00450/m6474;v01163/m6510 v02720/\
      m6595;v05206/m7653 v06396/m7655 v09574/m7657 v12566/m7661;v01184/m6510 v02644/m6595;v051\
      85/m7653 v06249/m7655 v09541/m7657 v12549/m7661;v00367/m6474;v01205/m6510 v02741/m6595;v\
      05136/m7653 v06375/m7655 v09581/m7657 v12573/m7662;v05199/m7653 v06326/m7655 v09593/m765\
      7 v12582/m7661;v00383/m6473;v00926/m6576 v02464/m6597;v04809/m7654 v06182/m7656 v07240/m\
      7660 v12353/m7664"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows008From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v00078;v00289;v00348;v00560;v00644;v00664;v00595;v00623;v00101;v00373;v0010\
      1;v00308;v00084;v00279;v00338;v00638;v00544;v00659;v00579;v00611;v00560;v00550;v00530;v0\
      0560;v00550;v00706;v00697;v00718;v00683;v00706;v00697;v00932;v00107;v00320;v00896;v00087\
      \x3bv00295;v00883;v00354;v00914;v00101;v00374;v01997;v00096;v00368;v01994;v00427;v01888;\
      v00075;v00451;v02015;v01941;v00106;v00318;v01982"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v00078/m6470;v00289/m6474;v00348/m6474;v00560/m6477;v00644/m6475;v00664/m6476;v0\
    0595/m6477;v00623/m6477;v00101/m6467;v00373/m6480;v00101/m6468;v00308/m6479;v00084/m6470;v0027\
    9/m6480;v00338/m6480;v00638/m6481;v00544/m6483;v00659/m6482;v00579/m6483;v00611/m6484;v00560/m\
    6485;v00550/m6486;v00530/m6486;v00560/m6487;v00550/m6488;v00706/m6494;v00697/m6496;v00718/m649\
    3;v00683/m6500;v00706/m6502;v00697/m6575;v00932/m6656;v00107/m6468;v00320/m6479;v00896/m6654;v\
    00087/m6469;v00295/m6480;v00883/m6656;v00354/m6480;v00914/m6656;v00101/m6469;v00374/m6471;v019\
    97/m7625;v00096/m6468;v00368/m6472;v01994/m7626;v00427/m6472;v01888/m7626;v00075/m6470;v00451/\
    m6472;v02015/m7626;v01941/m7626;v00106/m6467;v00318/m6473;v01982/m7627"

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
    76 v03335;v02292 v03286;v02324 v03393;v03986 v05525 v05525 v07743;v00379;v01135 v02601;v03973 \
    v05504 v05504 v07717;v00285;v01114 v02559;v03967 v05490 v05490 v07711;v01156 v02580;v03979 v05\
    497 v05511 v07723;v00308;v01123 v02592;v05073 v06340 v09520 v12528;v00367;v01205 v02741;v0513\
    6 v06375 v09581 v12573;v01220 v02678;v05122 v06235 v09553 v12559;v00273;v01165 v02723;v05108 v\
    06361 v09574 v12566;v05129 v06312 v09586 v12578;v00317;v00893 v02452;v04789 v06169 v07221 v123\
    48"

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
      02292/m6593 v03286/m6614;v02324/m6592 v03393/m6614;v03986/m7649 v05525/m7650 v05525/m765\
      1 v07743/m7652;v00379/m6474;v01135/m6583 v02601/m6605;v03973/m7649 v05504/m7650 v05504/m\
      7651 v07717/m7652;v00285/m6474;v01114/m6582 v02559/m6604;v03967/m7649 v05490/m7650 v0549\
      0/m7651 v07711/m7652;v01156/m6583 v02580/m6605;v03979/m7649 v05497/m7650 v05511/m7651 v0\
      7723/m7652;v00308/m6474;v01123/m6511 v02592/m6596;v05073/m7653 v06340/m7655 v09520/m765\
      8 v12528/m7662;v00367/m6474;v01205/m6510 v02741/m6595;v05136/m7653 v06375/m7655 v09581/m\
      7657 v12573/m7662;v01220/m6511 v02678/m6595;v05122/m7653 v06235/m7655 v09553/m7657 v1255\
      9/m7661;v00273/m6474;v01165/m6511 v02723/m6596;v05108/m7653 v06361/m7655 v09574/m7658 v1\
      2566/m7662;v05129/m7653 v06312/m7655 v09586/m7658 v12578/m7662;v00317/m6473;v00893/m657\
      6 v02452/m6597;v04789/m7654 v06169/m7656 v07221/m7660 v12348/m7664"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows016From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00957 v02449;v01483 v02819;v01636 v02979;v01636 v02958;v01557 v02945;v01557 v\
    02840;v00332;v01183 v02641;v00426;v01217 v02675;v00338;v01141 v02565;v01259 v02662;v02065 v031\
    26;v02165 v03246;v02181 v03176;v02065 v03126;v02181 v03176;v01557 v02945;v01636 v02979;v01483 \
    v02819;v01557 v02840;v01636 v02958;v02308 v03372;v02372 v03492;v02372 v03422;v02308 v03372;v02\
    308 v03307;v02372 v03422;v04056 v05651 v05651 v07835;v00429;v01232 v02685;v04017 v05595 v0559\
    5 v07762;v00344;v01151 v02575;v03992 v05518 v05518 v07730;v01266 v02669;v04043 v05560 v05623 v\
    07794;v00338;v01144 v02571;v05080 v06347 v09513 v12521;v00426;v01218 v02681;v05164 v06389 v095\
    53 v12559;v01260 v02665;v05150 v06242 v09548 v12556;v00332;v01186 v02647;v05115 v06368 v09541 \
    v12549;v05157 v06319 v09560 v12559;v00348;v00905 v02437;v04795 v06175 v07226 v12341"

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
      \x3bv02372/m6593 v03422/m6615;v04056/m7649 v05651/m7650 v05651/m7651 v07835/m7652;v00429\
      /m6473;v01232/m6583 v02685/m6604;v04017/m7649 v05595/m7650 v05595/m7651 v07762/m7652;v00\
      344/m6474;v01151/m6582 v02575/m6604;v03992/m7649 v05518/m7650 v05518/m7651 v07730/m7652;\
      v01266/m6582 v02669/m6604;v04043/m7649 v05560/m7650 v05623/m7651 v07794/m7652;v00338/m64\
      73;v01144/m6511 v02571/m6596;v05080/m7653 v06347/m7655 v09513/m7658 v12521/m7662;v00426/\
      m6474;v01218/m6510 v02681/m6596;v05164/m7653 v06389/m7655 v09553/m7658 v12559/m7662;v012\
      60/m6510 v02665/m6595;v05150/m7653 v06242/m7655 v09548/m7657 v12556/m7662;v00332/m6474;v\
      01186/m6511 v02647/m6596;v05115/m7653 v06368/m7655 v09541/m7658 v12549/m7662;v05157/m765\
      3 v06319/m7655 v09560/m7658 v12559/m7700;v00348/m6473;v00905/m6576 v02437/m6666;v04795/m\
      7654 v06175/m7656 v07226/m7660 v12341/m7664"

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
    03323 v03686;v04620 v06805 v06805 v08133;v00547;v02101 v03212;v04578 v06703 v06703 v08101;v005\
    47;v02101 v03212;v04578 v06703 v06703 v08101;v02176 v03257;v04607 v06735 v06760 v08127;v00530;\
    v01447 v02788;v07097 v08803 v09799 v12586;v00560;v01463 v02843;v07109 v08817 v09820 v12607;v01\
    484 v02822;v07103 v08677 v09813 v12600;v00550;v01500 v02885;v07116 v08831 v09834 v12621;v0712\
    3 v08768 v09848 v12639;v00530;v01447 v02788;v07097 v08803 v09799 v12586"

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
      \x3bv04620/m7665 v06805/m7670 v06805/m7675 v08133/m7679;v00547/m6475;v02101/m6644 v03212\
      /m6678;v04578/m7665 v06703/m7670 v06703/m7675 v08101/m7679;v00547/m6477;v02101/m6645 v03\
      212/m6680;v04578/m7666 v06703/m7671 v06703/m7676 v08101/m7681;v02176/m6644 v03257/m6678;\
      v04607/m7665 v06735/m7670 v06760/m7675 v08127/m7679;v00530/m6477;v01447/m6626 v02788/m66\
      64;v07097/m7685 v08803/m7691 v09799/m7695 v12586/m7701;v00560/m6475;v01463/m6626 v02843/\
      m6664;v07109/m7685 v08817/m7691 v09820/m7695 v12607/m7701;v01484/m6626 v02822/m6664;v071\
      03/m7685 v08677/m7691 v09813/m7695 v12600/m7701;v00550/m6477;v01500/m6626 v02885/m6664;v\
      07116/m7685 v08831/m7691 v09834/m7695 v12621/m7701;v07123/m7685 v08768/m7691 v09848/m769\
      5 v12639/m7701;v00530/m6475;v01447/m6628 v02788/m6668;v07097/m7687 v08803/m7692 v09799/m\
      7696 v12586/m7703"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows016From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v01775 v03464;v01791 v03372;v01807 v03480;v01819 v03422;v00544;v02086 v\
      03197;v00579;v02028 v03089;v00638;v02049 v03110;v02065 v03126;v02806 v03548;v02785 v0352\
      0;v02840 v03548;v02861 v03561;v02882 v03561;v02861 v03561;v03021 v03603;v02861 v03561;v0\
      2958 v03582;v03034 v03616;v03286 v03665;v03335 v03702;v03356 v03665;v03393 v03730;v0340\
      9 v03686;v03443 v03730;v04578 v06703 v06703 v08101;v00582;v02043 v03104;v04560 v06655 v0\
      6655 v08067;v00641;v02060 v03121;v04566 v06662 v06662 v08073;v02080 v03141;v04571 v0666\
      8 v06675 v08078;v00560;v01463 v02843;v07109 v08817 v09820 v12607;v00595;v01521 v02925;v0\
      7155 v08866 v09946 v12710;v01558 v02946;v07135 v08691 v09911 v12678;v00644;v01579 v03001\
      \x3bv07168 v08880 v09960 v12717;v07182 v08782 v09974 v12728;v00550;v01500 v02885;v07116 \
      v08831 v09834 v12621"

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
      03730/m6698;v03409/m6650 v03686/m6706;v03443/m6650 v03730/m6700;v04578/m7665 v06703/m767\
      0 v06703/m7675 v08101/m7679;v00582/m6475;v02043/m6644 v03104/m6678;v04560/m7665 v06655/m\
      7670 v06655/m7675 v08067/m7679;v00641/m6475;v02060/m6644 v03121/m6678;v04566/m7665 v0666\
      2/m7670 v06662/m7675 v08073/m7679;v02080/m6644 v03141/m6678;v04571/m7665 v06668/m7670 v0\
      6675/m7675 v08078/m7679;v00560/m6475;v01463/m6626 v02843/m6664;v07109/m7685 v08817/m769\
      1 v09820/m7695 v12607/m7701;v00595/m6475;v01521/m6626 v02925/m6665;v07155/m7685 v08866/m\
      7691 v09946/m7695 v12710/m7701;v01558/m6626 v02946/m6665;v07135/m7685 v08691/m7691 v0991\
      1/m7695 v12678/m7701;v00644/m6477;v01579/m6626 v03001/m6665;v07168/m7685 v08880/m7691 v0\
      9960/m7695 v12717/m7701;v07182/m7685 v08782/m7691 v09974/m7695 v12728/m7701;v00550/m6475\
      \x3bv01500/m6628 v02885/m6668;v07116/m7687 v08831/m7692 v09834/m7696 v12621/m7703"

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
    07 v03665;v03372 v03718;v03372 v03665;v03422 v03746;v03422 v03686;v03492 v03746;v04625 v06786 \
    v06786 v08101;v00612;v02122 v03157;v04584 v06682 v06682 v08085;v00660;v02143 v03170;v04590 v06\
    689 v06689 v08090;v02196 v03186;v04613 v06722 v06747 v08094;v00560;v01463 v02807;v07109 v0881\
    0 v09806 v12593;v00623;v01542 v02820;v07162 v08845 v09869 v12657;v01558 v02841;v07135 v08684 v\
    09862 v12650;v00664;v01600 v02904;v07175 v08859 v09883 v12664;v07182 v08775 v09897 v12664;v005\
    50;v01500 v02864;v07116 v08824 v09827 v12614"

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
      53 v03686/m6707;v03492/m6650 v03746/m6701;v04625/m7665 v06786/m7670 v06786/m7675 v08101/\
      m7680;v00612/m6476;v02122/m6644 v03157/m6679;v04584/m7665 v06682/m7670 v06682/m7675 v080\
      85/m7679;v00660/m6476;v02143/m6645 v03170/m6679;v04590/m7666 v06689/m7671 v06689/m7676 v\
      08090/m7681;v02196/m6644 v03186/m6679;v04613/m7665 v06722/m7670 v06747/m7675 v08094/m768\
      0;v00560/m6476;v01463/m6627 v02807/m6665;v07109/m7686 v08810/m7691 v09806/m7695 v12593/m\
      7701;v00623/m6475;v01542/m6626 v02820/m6665;v07162/m7685 v08845/m7691 v09869/m7695 v1265\
      7/m7701;v01558/m6627 v02841/m6665;v07135/m7686 v08684/m7691 v09862/m7695 v12650/m7701;v0\
      0664/m6477;v01600/m6627 v02904/m6665;v07175/m7686 v08859/m7691 v09883/m7695 v12664/m7701\
      \x3bv07182/m7686 v08775/m7691 v09897/m7695 v12664/m7702;v00550/m6476;v01500/m6629 v02864\
      /m6668;v07116/m7688 v08824/m7692 v09827/m7696 v12614/m7703"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows016From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v01775 v03464;v01791 v03372;v00544;v02086 v03197;v00638;v02049 v03110\
      \x3bv00579;v02028 v03089;v02065 v03126;v02861 v03561;v02861 v03561;v02958 v03582;v03021 \
      v03603;v03034 v03616;v02806 v03548;v02861 v03561;v02785 v03520;v02840 v03548;v02882 v035\
      61;v03286 v03665;v03393 v03730;v03409 v03686;v03335 v03702;v03356 v03665;v03443 v03730;v\
      04578 v06703 v06703 v08101;v00641;v02060 v03121;v04566 v06662 v06662 v08073;v00582;v0204\
      3 v03104;v04560 v06655 v06655 v08067;v02080 v03141;v04571 v06668 v06675 v08078;v00550;v0\
      1500 v02885;v07116 v08831 v09834 v12621;v00644;v01579 v03001;v07168 v08880 v09960 v12717\
      \x3bv01637 v02982;v07142 v08705 v09925 v12689;v00585;v01658 v03058;v07189 v08901 v10009 \
      v12735;v07202 v08796 v10023 v12742;v00560;v01463 v02843;v07109 v08817 v09820 v12607"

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
      2 v03730/m6706;v04578/m7666 v06703/m7671 v06703/m7676 v08101/m7681;v00641/m6475;v02060/m\
      6644 v03121/m6678;v04566/m7665 v06662/m7670 v06662/m7675 v08073/m7679;v00582/m6477;v0204\
      3/m6645 v03104/m6680;v04560/m7666 v06655/m7671 v06655/m7676 v08067/m7681;v02080/m6645 v0\
      3141/m6680;v04571/m7666 v06668/m7671 v06675/m7676 v08078/m7681;v00550/m6477;v01500/m662\
      6 v02885/m6664;v07116/m7685 v08831/m7691 v09834/m7695 v12621/m7701;v00644/m6477;v01579/m\
      6626 v03001/m6665;v07168/m7685 v08880/m7691 v09960/m7695 v12717/m7701;v01637/m6626 v0298\
      2/m6664;v07142/m7685 v08705/m7691 v09925/m7695 v12689/m7701;v00585/m6477;v01658/m6626 v0\
      3058/m6664;v07189/m7685 v08901/m7691 v10009/m7695 v12735/m7701;v07202/m7685 v08796/m769\
      1 v10023/m7695 v12742/m7701;v00560/m6477;v01463/m6628 v02843/m6668;v07109/m7687 v08817/m\
      7692 v09820/m7696 v12607/m7703"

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
    03422 v03686;v03372 v03718;v03372 v03665;v03492 v03746;v04625 v06786 v06786 v08101;v00660;v021\
    43 v03170;v04590 v06689 v06689 v08090;v00612;v02122 v03157;v04584 v06682 v06682 v08085;v02196 \
    v03186;v04613 v06722 v06747 v08094;v00550;v01500 v02864;v07116 v08824 v09827 v12614;v00664;v01\
    600 v02959;v07175 v08873 v09953 v12696;v01637 v02961;v07142 v08698 v09918 v12685;v00616;v0167\
    9 v03037;v07196 v08894 v09988 v12703;v07202 v08789 v10002 v12689;v00560;v01463 v02807;v07109 v\
    08810 v09806 v12593"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01791/m6639 v03356/m6672;v00541/m6478;v02218/m6645 v03197/m6681;v00659/m\
    6478;v02128/m6644 v03163/m6678;v00611/m6478;v02107/m6645 v03147/m6680;v02181/m6645 v03176/m668\
    1;v02882/m6646 v03561/m6683;v02903/m6647 v03582/m6686;v02979/m6646 v03582/m6685;v03034/m6646 v\
    03616/m6682;v03076/m6646 v03632/m6688;v02840/m6648 v03548/m6695;v02958/m6649 v03582/m6695;v028\
    19/m6649 v03536/m6694;v02945/m6648 v03548/m6697;v02979/m6649 v03582/m6697;v03307/m6652 v03665/\
    m6703;v03422/m6650 v03746/m6698;v03422/m6651 v03686/m6701;v03372/m6652 v03718/m6702;v03372/m66\
    53 v03665/m6705;v03492/m6652 v03746/m6706;v04625/m7666 v06786/m7671 v06786/m7676 v08101/m7682;\
    v00660/m6478;v02143/m6644 v03170/m6681;v04590/m7665 v06689/m7670 v06689/m7675 v08090/m7679;v00\
    612/m6478;v02122/m6645 v03157/m6681;v04584/m7666 v06682/m7671 v06682/m7676 v08085/m7681;v02196\
    /m6645 v03186/m6681;v04613/m7666 v06722/m7671 v06747/m7676 v08094/m7682;v00550/m6478;v01500/m6\
    627 v02864/m6664;v07116/m7686 v08824/m7691 v09827/m7695 v12614/m7701;v00664/m6478;v01600/m662\
    6 v02959/m6665;v07175/m7685 v08873/m7691 v09953/m7695 v12696/m7702;v01637/m6627 v02961/m6664;v\
    07142/m7686 v08698/m7691 v09918/m7695 v12685/m7701;v00616/m6477;v01679/m6626 v03037/m6664;v071\
    96/m7685 v08894/m7691 v09988/m7695 v12703/m7702;v07202/m7686 v08789/m7691 v10002/m7695 v12689/\
    m7702;v00560/m6478;v01463/m6629 v02807/m6669;v07109/m7688 v08810/m7692 v09806/m7696 v12593/m77\
    03"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows016From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v00071;v00459;v00093;v00383;v00093;v00383;v00435;v00585;v00550;v00616;v0\
    0644;v00664;v00585;v00644;v00550;v00616;v00664;v00678;v00697;v00694;v00697;v00694;v00718;v0099\
    3;v00094;v00393;v00936;v00094;v00393;v00936;v00442;v00980;v00075;v00274;v01957;v00101;v00309;v\
    01978;v00333;v01867;v00096;v00368;v01994;v01920;v00075;v00274;v01957"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v00071/m6465;v00459/m6479;v00093/m6465;v00383/m6479;v00093/m6467;v00383/\
    m6480;v00435/m6479;v00585/m6481;v00550/m6481;v00616/m6481;v00644/m6481;v00664/m6481;v00585/m64\
    85;v00644/m6485;v00550/m6485;v00616/m6485;v00664/m6485;v00678/m6490;v00697/m6489;v00694/m6490;\
    v00697/m6494;v00694/m6495;v00718/m6490;v00993/m6654;v00094/m6465;v00393/m6479;v00936/m6654;v00\
    094/m6467;v00393/m6480;v00936/m6656;v00442/m6479;v00980/m6654;v00075/m6467;v00274/m6471;v01957\
    /m7625;v00101/m6465;v00309/m6471;v01978/m7625;v00333/m6471;v01867/m7625;v00096/m6467;v00368/m6\
    471;v01994/m7625;v01920/m7625;v00075/m6465;v00274/m6473;v01957/m7627"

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
    v03443;v02404 v03443;v02345 v03323;v03869 v04895 v04895 v07402;v00393;v00936 v02472;v03849 v04\
    874 v04874 v07350;v00393;v00936 v02472;v03849 v04874 v04874 v07350;v00980 v02488;v03864 v0488\
    0 v04890 v07379;v00450;v01163 v02720;v05206 v06396 v09574 v12566;v00373;v01121 v02589;v05101 v\
    06354 v09520 v12528;v01184 v02644;v05185 v06249 v09541 v12549;v00367;v01205 v02741;v05136 v063\
    75 v09581 v12573;v05199 v06326 v09593 v12582;v00450;v01163 v02720;v05206 v06396 v09574 v12566"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v00985/m6654 v02493/m6708;v00383/m6479;v00925/m6654 v02461/m6708;v\
      00383/m6480;v00925/m6656 v02461/m6710;v00969/m6655 v02477/m6709;v01657/m6657 v03055/m671\
      1;v01499/m6657 v02882/m6711;v01678/m6657 v03034/m6711;v01578/m6657 v03000/m6712;v01599/m\
      6658 v02903/m6712;v01657/m6659 v03055/m6714;v01578/m6659 v03000/m6713;v01499/m6659 v0288\
      2/m6714;v01678/m6659 v03034/m6714;v01599/m6660 v02903/m6713;v02388/m6661 v03508/m6715;v0\
      2324/m6661 v03443/m6715;v02404/m6661 v03443/m6716;v02324/m6662 v03443/m6717;v02404/m666\
      2 v03443/m6718;v02345/m6663 v03323/m6715;v03869/m7667 v04895/m7672 v04895/m7677 v07402/m\
      7683;v00393/m6479;v00936/m6654 v02472/m6708;v03849/m7667 v04874/m7672 v04874/m7677 v0735\
      0/m7683;v00393/m6480;v00936/m6656 v02472/m6710;v03849/m7669 v04874/m7674 v04874/m7678 v0\
      7350/m7684;v00980/m6655 v02488/m6709;v03864/m7668 v04880/m7673 v04890/m7677 v07379/m7683\
      \x3bv00450/m6480;v01163/m6640 v02720/m6674;v05206/m7689 v06396/m7693 v09574/m7697 v12566\
      /m7704;v00373/m6479;v01121/m6640 v02589/m6674;v05101/m7689 v06354/m7693 v09520/m7697 v12\
      528/m7704;v01184/m6640 v02644/m6674;v05185/m7689 v06249/m7693 v09541/m7697 v12549/m7704;\
      v00367/m6480;v01205/m6640 v02741/m6674;v05136/m7689 v06375/m7693 v09581/m7698 v12573/m77\
      05;v05199/m7689 v06326/m7693 v09593/m7697 v12582/m7704;v00450/m6479;v01163/m6642 v02720/\
      m6676;v05206/m7690 v06396/m7694 v09574/m7699 v12566/m7706"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock031.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows024From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00078;v00289;v00106;v00317;v00348;v00550;v00530;v00550;v00560;v0\
      0560;v00644;v00595;v00560;v00664;v00623;v00697;v00683;v00697;v00706;v00718;v00706;v00936\
      \x3bv00081;v00299;v00887;v00110;v00324;v00900;v00358;v00919;v00101;v00309;v01978;v00084;\
      v00280;v01960;v00339;v01870;v00101;v00374;v01997;v01923;v00096;v00368;v01994"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00078/m6466;v00289/m6479;v00106/m6468;v00317/m6479;v00348/m6479;v0055\
    0/m6481;v00530/m6481;v00550/m6482;v00560/m6483;v00560/m6484;v00644/m6485;v00595/m6486;v00560/m\
    6486;v00664/m6487;v00623/m6486;v00697/m6489;v00683/m6491;v00697/m6493;v00706/m6496;v00718/m674\
    8;v00706/m6497;v00936/m6654;v00081/m6466;v00299/m6479;v00887/m6654;v00110/m6468;v00324/m6479;v\
    00900/m6654;v00358/m6479;v00919/m6654;v00101/m6465;v00309/m6471;v01978/m7625;v00084/m6466;v002\
    80/m6472;v01960/m7626;v00339/m6472;v01870/m7626;v00101/m6470;v00374/m6472;v01997/m7626;v01923/\
    m7626;v00096/m6465;v00368/m6473;v01994/m7627"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v00876 v02420;v00317;v00892 v02449;v00904 v02436;v01499 v02882;v\
      01446 v02785;v01499 v02861;v01462 v02840;v01462 v02806;v01578 v03000;v01520 v02924;v0146\
      2 v02840;v01599 v02958;v01541 v02819;v02324 v03443;v02276 v03335;v02324 v03393;v02292 v0\
      3356;v02345 v03409;v02292 v03286;v03849 v04874 v04874 v07350;v00299;v00887 v02431;v0383\
      4 v04852 v04852 v07325;v00324;v00900 v02457;v03839 v04863 v04863 v07331;v00919 v02445;v0\
      3843 v04858 v04868 v07336;v00373;v01121 v02589;v05101 v06354 v09520 v12528;v00279;v0110\
      8 v02555;v05066 v06333 v09508 v12516;v01142 v02568;v05087 v06228 v09513 v12521;v00308;v0\
      1123 v02592;v05073 v06340 v09520 v12528;v05094 v06305 v09527 v12538;v00367;v01205 v02741\
      \x3bv05136 v06375 v09581 v12573"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v00876/m6654 v02420/m6708;v00317/m6479;v00892/m6654 v02449/m6708;v009\
    04/m6655 v02436/m6776;v01499/m6657 v02882/m6711;v01446/m6657 v02785/m6711;v01499/m6658 v02861/\
    m6711;v01462/m6657 v02840/m6711;v01462/m6658 v02806/m6711;v01578/m6659 v03000/m6713;v01520/m66\
    59 v02924/m6713;v01462/m6659 v02840/m6714;v01599/m6659 v02958/m6713;v01541/m6659 v02819/m6713;\
    v02324/m6661 v03443/m6715;v02276/m6661 v03335/m6715;v02324/m6764 v03393/m6715;v02292/m6661 v03\
    356/m6715;v02345/m6661 v03409/m6715;v02292/m6764 v03286/m6715;v03849/m7667 v04874/m7672 v04874\
    /m7677 v07350/m7683;v00299/m6479;v00887/m6654 v02431/m6708;v03834/m7667 v04852/m7672 v04852/m7\
    677 v07325/m7683;v00324/m6479;v00900/m6654 v02457/m6708;v03839/m7667 v04863/m7672 v04863/m767\
    7 v07331/m7683;v00919/m6655 v02445/m6776;v03843/m7668 v04858/m7710 v04868/m7677 v07336/m7683;v\
    00373/m6479;v01121/m6640 v02589/m6674;v05101/m7689 v06354/m7693 v09520/m7697 v12528/m7704;v002\
    79/m6479;v01108/m6640 v02555/m6674;v05066/m7689 v06333/m7693 v09508/m7698 v12516/m7705;v01142/\
    m6640 v02568/m6674;v05087/m7689 v06228/m7693 v09513/m7697 v12521/m7704;v00308/m6480;v01123/m66\
    41 v02592/m6675;v05073/m7689 v06340/m7693 v09520/m7698 v12528/m7705;v05094/m7689 v06305/m7693 \
    v09527/m7698 v12538/m7705;v00367/m6479;v01205/m6642 v02741/m6676;v05136/m7690 v06375/m7694 v09\
    581/m7727 v12573/m7733"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows024From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00078;v00289;v00348;v00644;v00560;v00664;v00595;v00623;v00550;v0056\
    0;v00530;v00550;v00560;v00697;v00706;v00718;v00683;v00697;v00706;v00936;v00110;v00324;v00900;v\
    00081;v00299;v00887;v00358;v00919;v00096;v00368;v01994;v00101;v00374;v01997;v00427;v01888;v000\
    75;v00451;v02015;v01941;v00101;v00309;v01978"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00078/m6469;v00289/m6480;v00348/m6480;v00644/m6481;v00560/m648\
      3;v00664/m6482;v00595/m6483;v00623/m6483;v00550/m6485;v00560/m6486;v00530/m6485;v00550/m\
      6487;v00560/m6488;v00697/m6494;v00706/m6496;v00718/m6492;v00683/m6498;v00697/m6502;v0070\
      6/m6503;v00936/m6656;v00110/m6468;v00324/m6479;v00900/m6654;v00081/m6469;v00299/m6480;v0\
      0887/m6656;v00358/m6480;v00919/m6656;v00096/m6467;v00368/m6471;v01994/m7625;v00101/m6470\
      \x3bv00374/m6472;v01997/m7626;v00427/m6471;v01888/m7625;v00075/m6469;v00451/m6471;v02015\
      /m7625;v01941/m7625;v00101/m6467;v00309/m6473;v01978/m7627"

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
      \x3bv02292 v03286;v03849 v04874 v04874 v07350;v00324;v00900 v02457;v03839 v04863 v04863 \
      v07331;v00299;v00887 v02431;v03834 v04852 v04852 v07325;v00919 v02445;v03843 v04858 v048\
      68 v07336;v00367;v01205 v02741;v05136 v06375 v09581 v12573;v00308;v01123 v02592;v05073 v\
      06340 v09520 v12528;v01220 v02678;v05122 v06235 v09553 v12559;v00273;v01165 v02723;v0510\
      8 v06361 v09574 v12566;v05129 v06312 v09586 v12578;v00373;v01121 v02589;v05101 v06354 v0\
      9520 v12528"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v00876/m6656 v02420/m6710;v00904/m6753 v02436/m6778;v01578/m66\
      57 v03000/m6712;v01462/m6657 v02840/m6711;v01599/m6657 v02958/m6712;v01520/m6657 v02924/\
      m6712;v01541/m6657 v02819/m6712;v01499/m6659 v02882/m6714;v01462/m6659 v02840/m6714;v014\
      46/m6659 v02785/m6714;v01499/m6660 v02861/m6714;v01462/m6660 v02806/m6714;v02324/m6662 v\
      03443/m6717;v02292/m6661 v03356/m6715;v02345/m6662 v03409/m6717;v02276/m6662 v03335/m671\
      7;v02324/m6765 v03393/m6717;v02292/m6766 v03286/m6717;v03849/m7669 v04874/m7674 v04874/m\
      7678 v07350/m7684;v00324/m6479;v00900/m6654 v02457/m6708;v03839/m7667 v04863/m7672 v0486\
      3/m7677 v07331/m7683;v00299/m6480;v00887/m6656 v02431/m6710;v03834/m7669 v04852/m7674 v0\
      4852/m7678 v07325/m7684;v00919/m6753 v02445/m6778;v03843/m7707 v04858/m7713 v04868/m767\
      8 v07336/m7684;v00367/m6480;v01205/m6640 v02741/m6674;v05136/m7689 v06375/m7693 v09581/m\
      7698 v12573/m7705;v00308/m6480;v01123/m6641 v02592/m6675;v05073/m7689 v06340/m7693 v0952\
      0/m7698 v12528/m7705;v01220/m6641 v02678/m6674;v05122/m7689 v06235/m7693 v09553/m7697 v1\
      2559/m7704;v00273/m6480;v01165/m6641 v02723/m6675;v05108/m7689 v06361/m7693 v09574/m769\
      8 v12566/m7705;v05129/m7689 v06312/m7693 v09586/m7698 v12578/m7705;v00373/m6480;v01121/m\
      6642 v02589/m6676;v05101/m7690 v06354/m7694 v09520/m7699 v12528/m7706"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows024From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v00957 v02449;v01636 v02979;v01483 v02819;v01636 v02958;v0155\
      7 v02945;v01557 v02840;v01636 v02979;v01557 v02945;v01483 v02819;v01636 v02958;v01557 v0\
      2840;v02372 v03492;v02308 v03372;v02372 v03422;v02308 v03372;v02372 v03422;v02308 v03307\
      \x3bv03864 v04880 v04880 v07320;v00358;v00919 v02445;v03843 v04858 v04858 v07302;v00358;\
      v00919 v02445;v03843 v04858 v04858 v07302;v00965 v02457;v03859 v04863 v04868 v07308;v004\
      26;v01218 v02681;v05164 v06389 v09553 v12559;v00338;v01144 v02571;v05080 v06347 v09513 v\
      12521;v01260 v02665;v05150 v06242 v09548 v12556;v00332;v01186 v02647;v05115 v06368 v0954\
      1 v12549;v05157 v06319 v09560 v12559;v00426;v01218 v02681;v05164 v06389 v09553 v12559"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v00957/m6654 v02449/m6777;v01636/m6657 v02979/m6711;v01483/m6657 v\
    02819/m6711;v01636/m6658 v02958/m6711;v01557/m6657 v02945/m6711;v01557/m6658 v02840/m6712;v016\
    36/m6659 v02979/m6714;v01557/m6659 v02945/m6714;v01483/m6659 v02819/m6714;v01636/m6660 v02958/\
    m6714;v01557/m6660 v02840/m6713;v02372/m6661 v03492/m6715;v02308/m6661 v03372/m6715;v02372/m67\
    64 v03422/m6716;v02308/m6662 v03372/m6717;v02372/m6766 v03422/m6718;v02308/m6663 v03307/m6715;\
    v03864/m7667 v04880/m7711 v04880/m7716 v07320/m7683;v00358/m6479;v00919/m6654 v02445/m6777;v03\
    843/m7667 v04858/m7711 v04858/m7716 v07302/m7683;v00358/m6480;v00919/m6656 v02445/m7164;v03843\
    /m7669 v04858/m7712 v04858/m7717 v07302/m7684;v00965/m6654 v02457/m6777;v03859/m7667 v04863/m7\
    711 v04868/m7716 v07308/m7683;v00426/m6480;v01218/m6640 v02681/m6675;v05164/m7689 v06389/m769\
    3 v09553/m7698 v12559/m7705;v00338/m6479;v01144/m6641 v02571/m6675;v05080/m7689 v06347/m7693 v\
    09513/m7698 v12521/m7705;v01260/m6640 v02665/m6674;v05150/m7689 v06242/m7693 v09548/m7698 v125\
    56/m7705;v00332/m6480;v01186/m6641 v02647/m6675;v05115/m7689 v06368/m7693 v09541/m7698 v12549/\
    m7705;v05157/m7689 v06319/m7693 v09560/m7698 v12559/m7730;v00426/m6479;v01218/m6642 v02681/m66\
    77;v05164/m7690 v06389/m7694 v09553/m7727 v12559/m7733"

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
      03702;v03286 v03665;v03356 v03665;v03393 v03730;v03443 v03730;v03409 v03686;v04198 v0580\
      9 v05809 v08061;v00556;v01514 v02897;v04144 v05726 v05726 v07943;v00650;v01593 v03015;v0\
      4168 v05773 v05773 v07975;v01651 v02994;v04191 v05766 v05790 v08015;v00595;v01521 v02925\
      \x3bv07155 v08866 v09946 v12710;v00560;v01463 v02843;v07109 v08817 v09820 v12607;v01558 \
      v02946;v07135 v08691 v09911 v12678;v00644;v01579 v03001;v07168 v08880 v09960 v12717;v071\
      82 v08782 v09974 v12728;v00579;v02029 v03090;v08616 v09154 v12746 v13004"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6754 v03464/m6779;v01759/m6754 v03307/m6779;v01791/m6755 \
    v03372/m6780;v01807/m6754 v03480/m6779;v01819/m6755 v03422/m6782;v03021/m6762 v03603/m6787;v02\
    861/m6762 v03561/m6783;v02861/m6763 v03561/m6787;v03034/m6763 v03616/m6787;v02958/m6762 v03582\
    /m6785;v03335/m6767 v03702/m6789;v03286/m6767 v03665/m6789;v03356/m6767 v03665/m6790;v03393/m6\
    767 v03730/m6789;v03443/m6767 v03730/m6790;v03409/m6767 v03686/m6794;v04198/m7708 v05809/m771\
    4 v05809/m7718 v08061/m7720;v00556/m6481;v01514/m7162 v02897/m7165;v04144/m7708 v05726/m7714 v\
    05726/m7718 v07943/m7720;v00650/m6481;v01593/m7162 v03015/m7188;v04168/m7708 v05773/m7715 v057\
    73/m7719 v07975/m7720;v01651/m7162 v02994/m7165;v04191/m7708 v05766/m7714 v05790/m7718 v08015/\
    m7720;v00595/m6481;v01521/m6749 v02925/m6771;v07155/m7721 v08866/m7724 v09946/m7726 v12710/m77\
    31;v00560/m6481;v01463/m6749 v02843/m6772;v07109/m7721 v08817/m7724 v09820/m7726 v12607/m7731;\
    v01558/m6749 v02946/m6771;v07135/m7721 v08691/m7724 v09911/m7726 v12678/m7731;v00644/m6483;v01\
    579/m6749 v03001/m6771;v07168/m7721 v08880/m7724 v09960/m7726 v12717/m7731;v07182/m7721 v08782\
    /m7724 v09974/m7726 v12728/m7731;v00579/m6481;v02029/m6751 v03090/m6773;v08616/m7723 v09154/m7\
    725 v12746/m7728 v13004/m7734"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows024From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03286;v01759 v03307;v01759 v03286;v02861 v\
    03561;v02785 v03520;v02806 v03548;v02903 v03582;v02819 v03536;v03286 v03665;v03274 v03641;v032\
    86 v03653;v03286 v03665;v03323 v03686;v03286 v03653;v04144 v05726 v05726 v07943;v00534;v01457 \
    v02800;v04127 v05686 v05686 v07911;v00570;v01477 v02855;v04132 v05705 v05705 v07917;v01494 v02\
    834;v04138 v05698 v05712 v07923;v00560;v01463 v02843;v07109 v08817 v09820 v12607;v00530;v0144\
    7 v02788;v07097 v08803 v09799 v12586;v01484 v02822;v07103 v08677 v09813 v12600;v00550;v01500 v\
    02885;v07116 v08831 v09834 v12621;v07123 v08768 v09848 v12639;v00544;v02087 v03198;v08602 v091\
    47 v12789 v13017"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751/m6754 v03274/m6779;v01759/m6757 v03286/m6780;v01759/\
      m6760 v03307/m6781;v01759/m6761 v03286/m6782;v02861/m6762 v03561/m6783;v02785/m6762 v035\
      20/m6783;v02806/m6762 v03548/m6787;v02903/m6762 v03582/m6783;v02819/m6762 v03536/m6783;v\
      03286/m6767 v03665/m6789;v03274/m6767 v03641/m6789;v03286/m6768 v03653/m6789;v03286/m676\
      9 v03665/m6793;v03323/m6767 v03686/m6789;v03286/m6770 v03653/m6793;v04144/m7708 v05726/m\
      7714 v05726/m7718 v07943/m7720;v00534/m6481;v01457/m7162 v02800/m7165;v04127/m7708 v0568\
      6/m7714 v05686/m7718 v07911/m7720;v00570/m6483;v01477/m7162 v02855/m7165;v04132/m7708 v0\
      5705/m7714 v05705/m7718 v07917/m7720;v01494/m7162 v02834/m7165;v04138/m7708 v05698/m771\
      4 v05712/m7718 v07923/m7720;v00560/m6481;v01463/m6749 v02843/m6772;v07109/m7721 v08817/m\
      7724 v09820/m7726 v12607/m7731;v00530/m6483;v01447/m6749 v02788/m6772;v07097/m7721 v0880\
      3/m7724 v09799/m7726 v12586/m7731;v01484/m6749 v02822/m6772;v07103/m7721 v08677/m7724 v0\
      9813/m7726 v12600/m7731;v00550/m6483;v01500/m6749 v02885/m6772;v07116/m7721 v08831/m772\
      4 v09834/m7726 v12621/m7731;v07123/m7721 v08768/m7724 v09848/m7726 v12639/m7731;v00544/m\
      6481;v02087/m6751 v03198/m6773;v08602/m7723 v09147/m7725 v12789/m7728 v13017/m7734"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v01819 v03422;v01819 v03409;v03034 v03616;v02882 \
    v03561;v02903 v03582;v03076 v03632;v02979 v03582;v03372 v03718;v03307 v03665;v03372 v03665;v03\
    422 v03746;v03492 v03746;v03422 v03686;v04204 v05802 v05802 v08035;v00556;v01514 v02876;v0414\
    4 v05719 v05719 v07930;v00670;v01614 v02973;v04174 v05759 v05759 v07962;v01651 v02973;v04191 v\
    05759 v05785 v07994;v00623;v01542 v02820;v07162 v08845 v09869 v12657;v00560;v01463 v02807;v071\
    09 v08810 v09806 v12593;v01558 v02841;v07135 v08684 v09862 v12650;v00664;v01600 v02904;v07175 \
    v08859 v09883 v12664;v07182 v08775 v09897 v12664;v00611;v02108 v03148;v08623 v09161 v12780 v12\
    908"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6759 v03356/m6779;v01819/m6756 v03422/m6779;v01819/m675\
    8 v03409/m6779;v03034/m6762 v03616/m6783;v02882/m6762 v03561/m6784;v02903/m6763 v03582/m6787;v\
    03076/m6762 v03632/m6788;v02979/m6762 v03582/m6786;v03372/m6767 v03718/m6789;v03307/m6767 v036\
    65/m6791;v03372/m6768 v03665/m6792;v03422/m6769 v03746/m6791;v03492/m6767 v03746/m6792;v03422/\
    m6770 v03686/m6795;v04204/m7708 v05802/m7714 v05802/m7718 v08035/m7720;v00556/m6482;v01514/m71\
    63 v02876/m7165;v04144/m7709 v05719/m7714 v05719/m7718 v07930/m7720;v00670/m6482;v01614/m7162 \
    v02973/m7188;v04174/m7708 v05759/m7715 v05759/m7719 v07962/m7720;v01651/m7163 v02973/m7165;v04\
    191/m7709 v05759/m7714 v05785/m7718 v07994/m7720;v00623/m6481;v01542/m6749 v02820/m6771;v07162\
    /m7721 v08845/m7724 v09869/m7726 v12657/m7731;v00560/m6482;v01463/m6750 v02807/m6771;v07109/m7\
    722 v08810/m7724 v09806/m7726 v12593/m7731;v01558/m6750 v02841/m6771;v07135/m7722 v08684/m772\
    4 v09862/m7726 v12650/m7731;v00664/m6483;v01600/m6750 v02904/m6771;v07175/m7722 v08859/m7724 v\
    09883/m7726 v12664/m7731;v07182/m7722 v08775/m7724 v09897/m7726 v12664/m7732;v00611/m6482;v021\
    08/m6751 v03148/m6773;v08623/m7723 v09161/m7725 v12780/m7729 v12908/m7734"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows032From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775 v03464;v01791 v03372;v02861 v03561;v02806 v03548;v0278\
    5 v03520;v02882 v03561;v02840 v03548;v03393 v03730;v03286 v03665;v03409 v03686;v03335 v03702;v\
    03443 v03730;v03356 v03665;v04168 v05773 v05773 v07975;v00570;v01477 v02855;v04132 v05705 v057\
    05 v07917;v00605;v01535 v02939;v04150 v05740 v05740 v07949;v01572 v02954;v04161 v05747 v05752 \
    v07955;v00644;v01579 v03001;v07168 v08880 v09960 v12717;v00550;v01500 v02885;v07116 v08831 v09\
    834 v12621;v01637 v02982;v07142 v08705 v09925 v12689;v00585;v01658 v03058;v07189 v08901 v1000\
    9 v12735;v07202 v08796 v10023 v12742;v00638;v02050 v03111;v08630 v09167 v12753 v13011"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6760 v03464/m6781;v01791/m6820 v03372/m6782;v02861/m67\
    63 v03561/m6787;v02806/m6762 v03548/m6787;v02785/m6763 v03520/m6787;v02882/m6763 v03561/m6788;\
    v02840/m6763 v03548/m6788;v03393/m6767 v03730/m6789;v03286/m6769 v03665/m6793;v03409/m6768 v03\
    686/m6790;v03335/m6769 v03702/m6793;v03443/m6769 v03730/m6794;v03356/m6769 v03665/m6853;v04168\
    /m7708 v05773/m7715 v05773/m7719 v07975/m7720;v00570/m6483;v01477/m7162 v02855/m7165;v04132/m7\
    708 v05705/m7714 v05705/m7718 v07917/m7720;v00605/m6483;v01535/m7162 v02939/m7188;v04150/m770\
    8 v05740/m7715 v05740/m7719 v07949/m7720;v01572/m7162 v02954/m7165;v04161/m7708 v05747/m7714 v\
    05752/m7719 v07955/m7720;v00644/m6483;v01579/m6749 v03001/m6771;v07168/m7721 v08880/m7724 v099\
    60/m7726 v12717/m7731;v00550/m6483;v01500/m6749 v02885/m6772;v07116/m7721 v08831/m7724 v09834/\
    m7726 v12621/m7731;v01637/m6749 v02982/m6772;v07142/m7721 v08705/m7724 v09925/m7726 v12689/m77\
    31;v00585/m6483;v01658/m6749 v03058/m6772;v07189/m7721 v08901/m7724 v10009/m7726 v12735/m7731;\
    v07202/m7721 v08796/m7724 v10023/m7726 v12742/m7731;v00638/m6481;v02050/m6751 v03111/m6773;v08\
    630/m7723 v09167/m7725 v12753/m7728 v13011/m7734"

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
    03372 v03665;v04174 v05733 v05733 v07905;v00570;v01477 v02815;v04132 v05693 v05693 v07873;v006\
    30;v01552 v02834;v04156 v05698 v05698 v07879;v01572 v02855;v04161 v05705 v05712 v07885;v00664;\
    v01600 v02959;v07175 v08873 v09953 v12696;v00550;v01500 v02864;v07116 v08824 v09827 v12614;v01\
    637 v02961;v07142 v08698 v09918 v12685;v00616;v01679 v03037;v07196 v08894 v09988 v12703;v0720\
    2 v08789 v10002 v12689;v00659;v02129 v03164;v08636 v09173 v12785 v12915"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6821 v03356/m6781;v02958/m6763 v03582/m6850;v028\
      40/m6762 v03548/m6850;v02819/m6763 v03536/m6787;v02979/m6763 v03582/m6851;v02945/m6762 v\
      03548/m6851;v03422/m6767 v03746/m6789;v03307/m6769 v03665/m6852;v03422/m6768 v03686/m679\
      2;v03372/m6769 v03718/m6793;v03492/m6769 v03746/m6794;v03372/m6770 v03665/m6854;v04174/m\
      7709 v05733/m7715 v05733/m7719 v07905/m7720;v00570/m6484;v01477/m7163 v02815/m7165;v0413\
      2/m7709 v05693/m7714 v05693/m7718 v07873/m7720;v00630/m6483;v01552/m7162 v02834/m7188;v0\
      4156/m7708 v05698/m7715 v05698/m7719 v07879/m7720;v01572/m7163 v02855/m7188;v04161/m770\
      9 v05705/m7715 v05712/m7719 v07885/m7720;v00664/m6484;v01600/m6749 v02959/m6771;v07175/m\
      7721 v08873/m7724 v09953/m7726 v12696/m7732;v00550/m6484;v01500/m6750 v02864/m6772;v0711\
      6/m7722 v08824/m7724 v09827/m7726 v12614/m7731;v01637/m6750 v02961/m6772;v07142/m7722 v0\
      8698/m7724 v09918/m7726 v12685/m7731;v00616/m6483;v01679/m6749 v03037/m6772;v07196/m772\
      1 v08894/m7724 v09988/m7726 v12703/m7732;v07202/m7722 v08789/m7724 v10002/m7726 v12689/m\
      7732;v00659/m6484;v02129/m6751 v03164/m6773;v08636/m7723 v09173/m7725 v12785/m7767 v1291\
      5/m7773"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows032From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775 v03464;v01807 v03480;v01759 v03307;v01791 v03372\
      \x3bv01819 v03422;v03335 v03702;v03393 v03730;v03443 v03730;v03286 v03665;v03356 v03665;\
      v03409 v03686;v04198 v05809 v05809 v08061;v00650;v01593 v03015;v04168 v05773 v05773 v079\
      75;v00556;v01514 v02897;v04144 v05726 v05726 v07943;v01651 v02994;v04191 v05766 v05790 v\
      08015;v00579;v02029 v03090;v08616 v09154 v12746 v13004;v00638;v02050 v03111;v08630 v0916\
      7 v12753 v13011;v02066 v03127;v08556 v09111 v12759 v12972;v00544;v02087 v03198;v08602 v0\
      9147 v12789 v13017;v08582 v09135 v12773 v12991;v00595;v01521 v02925;v07155 v08866 v0994\
      6 v12710"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6822 v03464/m6855;v01807/m6822 v03480/m6855;v01\
      759/m6822 v03307/m6855;v01791/m6823 v03372/m6856;v01819/m6823 v03422/m6858;v03335/m6831 \
      v03702/m6859;v03393/m6831 v03730/m6859;v03443/m6831 v03730/m6860;v03286/m6831 v03665/m68\
      59;v03356/m6831 v03665/m6860;v03409/m6831 v03686/m6863;v04198/m7735 v05809/m7740 v05809/\
      m7744 v08061/m7747;v00650/m6485;v01593/m7184 v03015/m7189;v04168/m7735 v05773/m7739 v057\
      73/m7743 v07975/m7747;v00556/m6485;v01514/m7184 v02897/m7190;v04144/m7735 v05726/m7740 v\
      05726/m7744 v07943/m7747;v01651/m7184 v02994/m7190;v04191/m7735 v05766/m7740 v05790/m774\
      4 v08015/m7747;v00579/m6485;v02029/m6812 v03090/m6839;v08616/m7750 v09154/m7755 v12746/m\
      7762 v13004/m7770;v00638/m6485;v02050/m6812 v03111/m6839;v08630/m7750 v09167/m7755 v1275\
      3/m7762 v13011/m7770;v02066/m6812 v03127/m6839;v08556/m7750 v09111/m7755 v12759/m7762 v1\
      2972/m7770;v00544/m6485;v02087/m6812 v03198/m6839;v08602/m7750 v09147/m7755 v12789/m776\
      2 v13017/m7770;v08582/m7750 v09135/m7755 v12773/m7762 v12991/m7770;v00595/m6485;v01521/m\
      6816 v02925/m6846;v07155/m7753 v08866/m7760 v09946/m7768 v12710/m7775"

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
    393 v03730;v03335 v03702;v03443 v03730;v03286 v03665;v03409 v03686;v03356 v03665;v04168 v0577\
    3 v05773 v07975;v00605;v01535 v02939;v04150 v05740 v05740 v07949;v00570;v01477 v02855;v04132 v\
    05705 v05705 v07917;v01572 v02954;v04161 v05747 v05752 v07955;v00638;v02050 v03111;v08630 v091\
    67 v12753 v13011;v00579;v02029 v03090;v08616 v09154 v12746 v13004;v02066 v03127;v08556 v09111 \
    v12759 v12972;v00544;v02087 v03198;v08602 v09147 v12789 v13017;v08582 v09135 v12773 v12991;v00\
    644;v01579 v03001;v07168 v08880 v09960 v12717"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6824 v03464/m6857;v01759/m6824 v03307/m6857;v01819/\
    m6826 v03422/m6856;v01791/m6825 v03372/m6858;v03393/m6831 v03730/m6859;v03335/m6832 v03702/m68\
    61;v03443/m6832 v03730/m6863;v03286/m6832 v03665/m6861;v03409/m6833 v03686/m6860;v03356/m6832 \
    v03665/m6862;v04168/m7735 v05773/m7739 v05773/m7743 v07975/m7747;v00605/m6486;v01535/m7184 v02\
    939/m7189;v04150/m7735 v05740/m7739 v05740/m7743 v07949/m7747;v00570/m6486;v01477/m7184 v02855\
    /m7190;v04132/m7735 v05705/m7740 v05705/m7744 v07917/m7747;v01572/m7184 v02954/m7190;v04161/m7\
    735 v05747/m7740 v05752/m7743 v07955/m7747;v00638/m6485;v02050/m6812 v03111/m6839;v08630/m775\
    0 v09167/m7755 v12753/m7762 v13011/m7770;v00579/m6486;v02029/m6813 v03090/m6840;v08616/m7751 v\
    09154/m7756 v12746/m7763 v13004/m7771;v02066/m6813 v03127/m6840;v08556/m7751 v09111/m7756 v127\
    59/m7763 v12972/m7771;v00544/m6486;v02087/m6813 v03198/m6840;v08602/m7751 v09147/m7756 v12789/\
    m7763 v13017/m7771;v08582/m7751 v09135/m7756 v12773/m7763 v12991/m7771;v00644/m6486;v01579/m68\
    16 v03001/m6846;v07168/m7753 v08880/m7760 v09960/m7768 v12717/m7775"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block031 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block031



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block031.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block031.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row057From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row058From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row059From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row060From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row061From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row062From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row063From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row064From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row065From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row066From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row067From000,
  EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row068From000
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
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row000From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row001From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row002From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row003From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row004From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row005From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row006From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows000From000.Row007From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row008From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row009From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row010From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row011From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row012From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row013From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row014From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows008From000.Row015From000OK

theorem cellsSlice1 : ∀ k : Fin (indexSliceWidth 69 (1 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (1 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row016From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row017From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row018From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row019From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row020From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row021From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row022From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows016From000.Row023From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row024From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row025From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row026From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row027From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row028From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row029From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row030From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows024From000.Row031From000OK

theorem cellsSlice2 : ∀ k : Fin (indexSliceWidth 69 (2 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (2 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row032From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row033From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row034From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row035From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row036From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row037From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row038From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows032From000.Row039From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row040From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row041From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row042From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row043From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row044From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row045From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row046From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows040From000.Row047From000OK

theorem cellsSlice3 : ∀ k : Fin (indexSliceWidth 69 (3 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (3 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row048From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row049From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row050From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row051From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row052From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row053From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row054From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows048From000.Row055From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row056From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row057From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row058From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row059From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row060From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row061From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row062From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows056From000.Row063From000OK

theorem cellsSlice4 : ∀ k : Fin (indexSliceWidth 69 (4 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (4 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row064From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row065From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row066From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row067From000OK
  · exact EN.Certificate.ReplayGluingRows.Block031.Rows064From000.Row068From000OK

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
    EN.Certificate.ReplaySquareRows.Block031.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block031.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block031.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block031.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block031
end
end
