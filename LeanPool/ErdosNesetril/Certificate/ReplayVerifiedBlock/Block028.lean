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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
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
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block028Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock028.B0003

/-! Check gluing witnesses and assemble the verified table for block 028. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock028.B0000 -/
section
/- ENReplay.Batches.GluingBlock028.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows000From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00069;v00091;v00091;v00074;v00269;v00100;v00304;v00328;v00092;v00363;v00074;v00269;v0009\
      2;v00363;v00100;v00304;v00328;v00524;v00540;v00540;v00540;v00540;v00070;v00446;v00092;v0\
      0363;v00092;v00363;v00422;v00575;v00540;v00610;v00634;v00658;v00575;v00634;v00540;v00610\
      \x3bv00658;v00677;v00693;v00693;v00693;v00693;v00717;v00078;v00289;v00876;v00106;v00317;\
      v00892;v00348;v00904;v00093;v00383;v00925;v00084;v00279;v00279;v01107;v00101;v00373;v003\
      08;v01120;v00338;v01141;v00101;v00308;v00373"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00069/m6465;v00091/m6465;v00091/m6467;v00074/m6467;v00269/m6471;v00100/m6465;v00304/m647\
      1;v00328/m6471;v00092/m6469;v00363/m6471;v00074/m6465;v00269/m6473;v00092/m6466;v00363/m\
      6473;v00100/m6467;v00304/m6473;v00328/m6473;v00524/m6475;v00540/m6475;v00540/m6476;v0054\
      0/m6477;v00540/m6478;v00070/m6465;v00446/m6479;v00092/m6465;v00363/m6479;v00092/m6467;v0\
      0363/m6480;v00422/m6479;v00575/m6481;v00540/m6481;v00610/m6481;v00634/m6481;v00658/m6481\
      \x3bv00575/m6485;v00634/m6485;v00540/m6485;v00610/m6485;v00658/m6485;v00677/m6489;v00693\
      /m6489;v00693/m6490;v00693/m6494;v00693/m6495;v00717/m6489;v00078/m6467;v00289/m6471;v00\
      876/m6506;v00106/m6465;v00317/m6471;v00892/m6506;v00348/m6471;v00904/m6506;v00093/m6469;\
      v00383/m6471;v00925/m6506;v00084/m6465;v00279/m6473;v00279/m6471;v01107/m6511;v00101/m64\
      66;v00373/m6473;v00308/m6472;v01120/m6510;v00338/m6471;v01141/m6510;v00101/m6469;v00308/\
      m6474;v00373/m6471"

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
    00693;v00693;v00717;v00693;v00106;v00317;v00892;v00078;v00289;v00876;v00348;v00904;v00093;v003\
    83;v00925;v00101;v00373;v00308;v01120;v00075;v00450;v00273;v01162;v00332;v01183;v00096;v00367;\
    v00367"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00069/m6466;v00091/m6468;v00100/m6465;v00304/m6471;v00074/m6468;v00269/m6472;v00328/m6472;v0\
    0092/m6470;v00363/m6472;v00092/m6466;v00363/m6473;v00070/m6466;v00446/m6473;v00092/m6468;v0036\
    3/m6474;v00422/m6473;v00540/m6475;v00575/m6475;v00610/m6475;v00634/m6475;v00658/m6475;v00092/m\
    6465;v00363/m6479;v00074/m6466;v00269/m6479;v00100/m6468;v00304/m6479;v00328/m6479;v00540/m648\
    1;v00524/m6481;v00540/m6482;v00540/m6483;v00540/m6484;v00634/m6485;v00575/m6486;v00540/m6486;v\
    00658/m6487;v00610/m6486;v00693/m6489;v00677/m6491;v00693/m6493;v00693/m6496;v00717/m6491;v006\
    93/m6497;v00106/m6465;v00317/m6471;v00892/m6506;v00078/m6468;v00289/m6472;v00876/m6508;v00348/\
    m6472;v00904/m6508;v00093/m6470;v00383/m6472;v00925/m6508;v00101/m6466;v00373/m6473;v00308/m64\
    72;v01120/m6510;v00075/m6468;v00450/m6474;v00273/m6472;v01162/m6510;v00332/m6472;v01183/m6510;\
    v00096/m6468;v00367/m6474;v00367/m6472"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows000From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00069;v00092;v00363;v00092;v00363;v00422;v00070;v00446;v00100;v00304;v00092;v00363;v00074;v\
    00269;v00328;v00540;v00634;v00658;v00575;v00610;v00092;v00363;v00100;v00304;v00074;v00269;v003\
    28;v00634;v00540;v00658;v00575;v00610;v00540;v00540;v00524;v00540;v00540;v00693;v00693;v00717;\
    v00677;v00693;v00693;v00093;v00383;v00925;v00093;v00383;v00925;v00435;v00969;v00071;v00459;v00\
    985;v00101;v00308;v00373;v01120;v00096;v00367;v00367;v01204;v00426;v01217;v00075;v00273;v00450"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00069/m6470;v00092/m6469;v00363/m6471;v00092/m6470;v00363/m6472;v00422/m6471;v00070/m6\
      470;v00446/m6471;v00100/m6467;v00304/m6473;v00092/m6468;v00363/m6474;v00074/m6470;v00269\
      /m6474;v00328/m6474;v00540/m6477;v00634/m6475;v00658/m6476;v00575/m6477;v00610/m6477;v00\
      092/m6467;v00363/m6480;v00100/m6468;v00304/m6479;v00074/m6469;v00269/m6480;v00328/m6480;\
      v00634/m6481;v00540/m6483;v00658/m6482;v00575/m6483;v00610/m6483;v00540/m6485;v00540/m64\
      86;v00524/m6485;v00540/m6487;v00540/m6488;v00693/m6494;v00693/m6496;v00717/m6492;v00677/\
      m6500;v00693/m6502;v00693/m6503;v00093/m6469;v00383/m6471;v00925/m6506;v00093/m6470;v003\
      83/m6472;v00925/m6508;v00435/m6471;v00969/m6506;v00071/m6470;v00459/m6471;v00985/m6506;v\
      00101/m6469;v00308/m6474;v00373/m6471;v01120/m6511;v00096/m6468;v00367/m6474;v00367/m647\
      2;v01204/m6511;v00426/m6472;v01217/m6511;v00075/m6470;v00273/m6474;v00450/m6472"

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
      v00706;v00706;v00697;v00697;v00718;v00081;v00299;v00887;v00110;v00324;v00900;v00358;v009\
      19;v00094;v00393;v00936;v00087;v00285;v00295;v01114;v00107;v00379;v00320;v01135;v00354;v\
      01156;v00102;v00311;v00389"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00078/m6467;v00289/m6471;v00106/m6465;v00317/m6471;v00348/m6471;v00093/m6469;v00383/m\
      6471;v00084/m6465;v00279/m6473;v00101/m6466;v00373/m6473;v00101/m6469;v00308/m6474;v0033\
      8/m6473;v00530/m6477;v00560/m6475;v00560/m6476;v00550/m6477;v00550/m6478;v00075/m6467;v0\
      0450/m6480;v00101/m6465;v00373/m6479;v00096/m6467;v00367/m6480;v00426/m6480;v00595/m6481\
      \x3bv00560/m6481;v00623/m6481;v00644/m6483;v00664/m6484;v00579/m6485;v00638/m6485;v00544\
      /m6485;v00611/m6487;v00659/m6488;v00683/m6494;v00706/m6489;v00706/m6490;v00697/m6498;v00\
      697/m6499;v00718/m6505;v00081/m6467;v00299/m6471;v00887/m6506;v00110/m6465;v00324/m6471;\
      v00900/m6506;v00358/m6471;v00919/m6506;v00094/m6469;v00393/m6471;v00936/m6506;v00087/m64\
      67;v00285/m6473;v00295/m6471;v01114/m6511;v00107/m6466;v00379/m6473;v00320/m6472;v01135/\
      m6510;v00354/m6471;v01156/m6510;v00102/m6469;v00311/m6474;v00389/m6471"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows000From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00876 v02420;v00317;v00892 v02449;v00904 v02436;v00383;v00925 v02461;v00279;v01107 v\
      02552;v00308;v01120 v02586;v00373;v01120 v02586;v01141 v02565;v01446 v02785;v01462 v0284\
      0;v01462 v02806;v01499 v02882;v01499 v02861;v00273;v01162 v02717;v00308;v01120 v02586;v0\
      0367;v01204 v02738;v01217 v02675;v01520 v02924;v01462 v02840;v01541 v02819;v01578 v03000\
      \x3bv01599 v02958;v02028 v03089;v02049 v03110;v02086 v03197;v02107 v03147;v02128 v03163;\
      v02276 v03335;v02292 v03356;v02292 v03286;v02324 v03443;v02324 v03393;v02345 v03409;v002\
      99;v00887 v02431;v03834 v04852 v04852 v07325;v00324;v00900 v02457;v03839 v04863 v04863 v\
      07331;v00919 v02445;v03843 v04858 v04868 v07336;v00393;v00936 v02472;v03849 v04874 v0487\
      4 v07350;v00295;v01114 v02559;v00883 v02427;v03967 v05490 v06069 v09612;v00320;v01135 v0\
      2601;v00896 v02450;v03973 v05504 v06094 v09631;v00914 v02440;v03979 v05511 v06087 v09624\
      \x3bv00389;v01130 v02596;v00932 v02468"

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
      v00299/m6471;v00887/m6506 v02431/m6528;v03834/m6551 v04852/m6557 v04852/m6564 v07325/m65\
      70;v00324/m6471;v00900/m6506 v02457/m6528;v03839/m6551 v04863/m6557 v04863/m6564 v07331/\
      m6570;v00919/m6507 v02445/m6529;v03843/m6552 v04858/m6558 v04868/m6564 v07336/m6570;v003\
      93/m6471;v00936/m6506 v02472/m6528;v03849/m6551 v04874/m6557 v04874/m6564 v07350/m6570;v\
      00295/m6471;v01114/m6513 v02559/m6536;v00883/m6506 v02427/m6528;v03967/m6555 v05490/m656\
      3 v06069/m6568 v09612/m6572;v00320/m6472;v01135/m6512 v02601/m6535;v00896/m6508 v02450/m\
      6533;v03973/m6555 v05504/m6563 v06094/m6568 v09631/m6572;v00914/m6507 v02440/m6531;v0397\
      9/m6556 v05511/m6563 v06087/m6569 v09624/m6572;v00389/m6471;v01130/m6513 v02596/m6536;v0\
      0932/m6506 v02468/m6528"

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
    97;v00110;v00324;v00900;v00081;v00299;v00887;v00358;v00919;v00094;v00393;v00936;v00107;v00379;\
    v00320;v01135;v00079;v00453;v00292;v01177;v00351;v01198;v00097;v00370;v00386"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00078/m6468;v00289/m6472;v00348/m6472;v00093/m6470;v00383/m6472;v00101/m6466;v00373/m647\
    3;v00075/m6468;v00450/m6474;v00096/m6468;v00367/m6474;v00426/m6474;v00560/m6475;v00595/m6475;v\
    00623/m6475;v00644/m6477;v00664/m6478;v00101/m6465;v00373/m6479;v00084/m6466;v00279/m6479;v001\
    01/m6470;v00308/m6480;v00338/m6479;v00560/m6481;v00530/m6483;v00560/m6482;v00550/m6483;v00550/\
    m6484;v00638/m6485;v00579/m6486;v00544/m6486;v00659/m6487;v00611/m6488;v00706/m6489;v00683/m64\
    96;v00706/m6493;v00697/m6500;v00718/m6504;v00697/m6501;v00110/m6465;v00324/m6471;v00900/m6506;\
    v00081/m6468;v00299/m6472;v00887/m6508;v00358/m6472;v00919/m6508;v00094/m6470;v00393/m6472;v00\
    936/m6508;v00107/m6466;v00379/m6473;v00320/m6472;v01135/m6510;v00079/m6468;v00453/m6474;v00292\
    /m6472;v01177/m6510;v00351/m6472;v01198/m6510;v00097/m6470;v00370/m6474;v00386/m6472"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows000From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00876 v02420;v00904 v02436;v00383;v00925 v02461;v00308;v01120 v02586;v00273;v0116\
      2 v02717;v00367;v01204 v02738;v01217 v02675;v01462 v02840;v01520 v02924;v01541 v02819;v0\
      1578 v03000;v01599 v02958;v00308;v01120 v02586;v00279;v01107 v02552;v00373;v01120 v02586\
      \x3bv01141 v02565;v01462 v02840;v01446 v02785;v01462 v02806;v01499 v02882;v01499 v02861;\
      v02049 v03110;v02028 v03089;v02086 v03197;v02128 v03163;v02107 v03147;v02292 v03356;v022\
      76 v03335;v02292 v03286;v02324 v03443;v02345 v03409;v02324 v03393;v00324;v00900 v02457;v\
      03839 v04863 v04863 v07331;v00299;v00887 v02431;v03834 v04852 v04852 v07325;v00919 v0244\
      5;v03843 v04858 v04868 v07336;v00393;v00936 v02472;v03849 v04874 v04874 v07350;v00320;v0\
      1135 v02601;v00896 v02450;v03973 v05504 v06094 v09631;v00292;v01177 v02732;v00880 v02421\
      \x3bv03998 v05581 v06189 v09666;v00910 v02437;v04004 v05588 v06175 v09673;v00386;v01211 \
      v02745;v00929 v02462"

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
      02345/m6524 v03409/m6548;v02324/m6526 v03393/m6548;v00324/m6471;v00900/m6506 v02457/m652\
      8;v03839/m6551 v04863/m6557 v04863/m6564 v07331/m6570;v00299/m6472;v00887/m6508 v02431/m\
      6533;v03834/m6553 v04852/m6561 v04852/m6567 v07325/m6571;v00919/m6509 v02445/m6534;v0384\
      3/m6554 v04858/m6562 v04868/m6567 v07336/m6571;v00393/m6472;v00936/m6508 v02472/m6533;v0\
      3849/m6553 v04874/m6561 v04874/m6567 v07350/m6571;v00320/m6472;v01135/m6512 v02601/m6535\
      \x3bv00896/m6508 v02450/m6533;v03973/m6555 v05504/m6563 v06094/m6568 v09631/m6572;v00292\
      /m6472;v01177/m6512 v02732/m6535;v00880/m6508 v02421/m6533;v03998/m6555 v05581/m6563 v06\
      189/m6568 v09666/m6573;v00910/m6509 v02437/m6534;v04004/m6556 v05588/m6563 v06175/m6569 \
      v09673/m6572;v00386/m6472;v01211/m6513 v02745/m6536;v00929/m6508 v02462/m6533"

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
      08 v03307;v02372 v03492;v02372 v03422;v02372 v03422;v00358;v00919 v02445;v03843 v04858 v\
      04858 v07302;v00358;v00919 v02445;v03843 v04858 v04858 v07302;v00965 v02457;v03859 v0486\
      3 v04868 v07308;v00442;v00980 v02488;v03864 v04880 v04880 v07320;v00354;v01156 v02580;v0\
      0914 v02440;v03979 v05497 v06087 v09619;v00351;v01198 v02656;v00910 v02437;v04004 v0554\
      6 v06175 v09624;v00961 v02452;v04030 v05553 v06169 v09631;v00438;v01227 v02690;v00975 v0\
      2480"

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
      v02372/m6527 v03422/m6550;v00358/m6471;v00919/m6506 v02445/m6530;v03843/m6551 v04858/m65\
      59 v04858/m6565 v07302/m6570;v00358/m6472;v00919/m6508 v02445/m6532;v03843/m6553 v04858/\
      m6560 v04858/m6566 v07302/m6571;v00965/m6506 v02457/m6530;v03859/m6551 v04863/m6559 v048\
      68/m6565 v07308/m6570;v00442/m6471;v00980/m6506 v02488/m6530;v03864/m6551 v04880/m6559 v\
      04880/m6565 v07320/m6570;v00354/m6471;v01156/m6512 v02580/m6535;v00914/m6506 v02440/m653\
      0;v03979/m6555 v05497/m6563 v06087/m6568 v09619/m6572;v00351/m6472;v01198/m6512 v02656/m\
      6535;v00910/m6508 v02437/m6533;v04004/m6555 v05546/m6563 v06175/m6568 v09624/m6573;v0096\
      1/m6508 v02452/m6532;v04030/m6555 v05553/m6563 v06169/m6568 v09631/m6573;v00438/m6472;v0\
      1227/m6513 v02690/m6535;v00975/m6508 v02480/m6532"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows008From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00071;v00459;v00101;v00308;v00096;v00367;v00075;v00273;v00332;v00550;v00644;v00664;v0\
    0585;v00616;v00096;v00367;v00101;v00308;v00075;v00273;v00332;v00644;v00550;v00664;v00585;v0061\
    6;v00544;v00544;v00525;v00541;v00541;v00697;v00697;v00718;v00678;v00694;v00694;v00094;v00393;v\
    00936;v00094;v00393;v00936;v00442;v00980;v00072;v00466;v00993;v00102;v00311;v00389;v01130;v000\
    97;v00370;v00386;v01211;v00438;v01227;v00076;v00276;v00462"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00071/m6470;v00459/m6471;v00101/m6469;v00308/m6474;v00096/m6468;v00367/m6474;v00075/m\
    6470;v00273/m6474;v00332/m6474;v00550/m6477;v00644/m6477;v00664/m6477;v00585/m6477;v00616/m647\
    7;v00096/m6467;v00367/m6480;v00101/m6470;v00308/m6480;v00075/m6469;v00273/m6480;v00332/m6480;v\
    00644/m6483;v00550/m6483;v00664/m6483;v00585/m6483;v00616/m6483;v00544/m6485;v00544/m6486;v005\
    25/m6487;v00541/m6487;v00541/m6488;v00697/m6498;v00697/m6500;v00718/m6503;v00678/m6503;v00694/\
    m6502;v00694/m6503;v00094/m6469;v00393/m6471;v00936/m6506;v00094/m6470;v00393/m6472;v00936/m65\
    08;v00442/m6471;v00980/m6506;v00072/m6470;v00466/m6471;v00993/m6506;v00102/m6469;v00311/m6474;\
    v00389/m6471;v01130/m6511;v00097/m6470;v00370/m6474;v00386/m6472;v01211/m6511;v00438/m6472;v01\
    227/m6511;v00076/m6470;v00276/m6474;v00462/m6472"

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
      8;v02404 v03443;v02404 v03443;v00393;v00936 v02472;v03849 v04874 v04874 v07350;v00393;v0\
      0936 v02472;v03849 v04874 v04874 v07350;v00980 v02488;v03864 v04880 v04890 v07379;v00466\
      \x3bv00993 v02501;v03869 v04895 v04895 v07402;v00389;v01130 v02596;v00932 v02468;v03986 \
      v05525 v06075 v09645;v00386;v01211 v02745;v00929 v02462;v04011 v05602 v06125 v09699;v009\
      75 v02480;v04036 v05630 v06118 v09685;v00462;v01172 v02727;v00989 v02494"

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
      02388/m6522 v03508/m6547;v02404/m6522 v03443/m6549;v02404/m6524 v03443/m6550;v00393/m647\
      1;v00936/m6506 v02472/m6528;v03849/m6551 v04874/m6557 v04874/m6564 v07350/m6570;v00393/m\
      6472;v00936/m6508 v02472/m6533;v03849/m6553 v04874/m6561 v04874/m6567 v07350/m6571;v0098\
      0/m6507 v02488/m6531;v03864/m6552 v04880/m6618 v04890/m6564 v07379/m6570;v00466/m6471;v0\
      0993/m6506 v02501/m6528;v03869/m6551 v04895/m6557 v04895/m6564 v07402/m6570;v00389/m6471\
      \x3bv01130/m6513 v02596/m6536;v00932/m6506 v02468/m6528;v03986/m6555 v05525/m6563 v06075\
      /m6568 v09645/m6572;v00386/m6472;v01211/m6513 v02745/m6536;v00929/m6508 v02462/m6533;v04\
      011/m6555 v05602/m6563 v06125/m6568 v09699/m6573;v00975/m6509 v02480/m6594;v04036/m6556 \
      v05630/m6563 v06118/m6569 v09685/m6572;v00462/m6472;v01172/m6513 v02727/m6536;v00989/m65\
      08 v02494/m6533"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows008From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00078;v00289;v00093;v00383;v00106;v00317;v00348;v00530;v00550;v00550;v00560;v0\
      0560;v00075;v00450;v00096;v00367;v00101;v00373;v00426;v00579;v00544;v00611;v00638;v00659\
      \x3bv00595;v00644;v00560;v00623;v00664;v00683;v00697;v00697;v00706;v00706;v00718;v00087;\
      v00295;v00883;v00107;v00320;v00896;v00354;v00914;v00102;v00389;v00932;v00087;v00295;v002\
      85;v01114;v00102;v00389;v00311;v01130;v00344;v01151;v00107;v00320;v00379"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00078/m6465;v00289/m6473;v00093/m6466;v00383/m6473;v00106/m6467;v00317/m6473;v\
      00348/m6473;v00530/m6475;v00550/m6475;v00550/m6476;v00560/m6477;v00560/m6478;v00075/m646\
      5;v00450/m6479;v00096/m6465;v00367/m6479;v00101/m6467;v00373/m6480;v00426/m6479;v00579/m\
      6481;v00544/m6481;v00611/m6482;v00638/m6481;v00659/m6484;v00595/m6485;v00644/m6486;v0056\
      0/m6485;v00623/m6485;v00664/m6488;v00683/m6489;v00697/m6491;v00697/m6492;v00706/m6494;v0\
      0706/m6495;v00718/m6501;v00087/m6467;v00295/m6471;v00883/m6506;v00107/m6466;v00320/m6472\
      \x3bv00896/m6508;v00354/m6471;v00914/m6506;v00102/m6469;v00389/m6471;v00932/m6506;v00087\
      /m6465;v00295/m6473;v00285/m6471;v01114/m6510;v00102/m6466;v00389/m6473;v00311/m6472;v01\
      130/m6510;v00344/m6471;v01151/m6510;v00107/m6469;v00320/m6474;v00379/m6471"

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
      v02345 v03409;v00285;v01114 v02559;v03967 v05490 v05490 v07711;v00379;v01135 v02601;v039\
      73 v05504 v05504 v07717;v01156 v02580;v03979 v05497 v05511 v07723;v00311;v01130 v02596;v\
      03986 v05525 v05525 v07743;v00295;v00883 v02427;v01114 v02559;v03967 v06069 v05490 v0961\
      2;v00389;v00932 v02468;v01130 v02596;v03986 v06075 v05525 v09645;v01151 v02575;v03992 v0\
      6081 v05518 v09638;v00320;v00896 v02450;v01135 v02601"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00876/m6576 v02420/m6597;v00383/m6473;v00925/m6576 v02461/m6597;v00317/m6473;\
      v00892/m6576 v02449/m6597;v00904/m6577 v02436/m6598;v01446/m6580 v02785/m6602;v01499/m65\
      80 v02882/m6602;v01499/m6581 v02861/m6602;v01462/m6580 v02840/m6602;v01462/m6581 v02806/\
      m6602;v00273/m6473;v01162/m6582 v02717/m6604;v00367/m6473;v01204/m6582 v02738/m6604;v003\
      08/m6473;v01120/m6582 v02586/m6604;v01217/m6582 v02675/m6605;v02028/m6584 v03089/m6606;v\
      02086/m6584 v03197/m6606;v02107/m6584 v03147/m6606;v02049/m6584 v03110/m6606;v02128/m658\
      4 v03163/m6606;v01520/m6586 v02924/m6610;v01578/m6586 v03000/m6610;v01462/m6586 v02840/m\
      6611;v01541/m6586 v02819/m6610;v01599/m6586 v02958/m6610;v02276/m6588 v03335/m6612;v0232\
      4/m6588 v03443/m6612;v02324/m6589 v03393/m6612;v02292/m6588 v03356/m6612;v02292/m6589 v0\
      3286/m6612;v02345/m6588 v03409/m6612;v00285/m6473;v01114/m6511 v02559/m6596;v03967/m661\
      6 v05490/m6619 v05490/m6621 v07711/m6623;v00379/m6473;v01135/m6510 v02601/m6595;v03973/m\
      6616 v05504/m6619 v05504/m6621 v07717/m6623;v01156/m6510 v02580/m6595;v03979/m6616 v0549\
      7/m6619 v05511/m6621 v07723/m6623;v00311/m6474;v01130/m6511 v02596/m6596;v03986/m6616 v0\
      5525/m6619 v05525/m6621 v07743/m6623;v00295/m6473;v00883/m6576 v02427/m6597;v01114/m651\
      0 v02559/m6595;v03967/m6617 v06069/m6620 v05490/m6622 v09612/m6624;v00389/m6473;v00932/m\
      6576 v02468/m6597;v01130/m6510 v02596/m6595;v03986/m6617 v06075/m6620 v05525/m6622 v0964\
      5/m6624;v01151/m6510 v02575/m6595;v03992/m6617 v06081/m6620 v05518/m6622 v09638/m6624;v0\
      0320/m6474;v00896/m6578 v02450/m6600;v01135/m6511 v02601/m6596"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock028.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows008From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v00071;v00459;v00093;v00383;v00435;v00550;v00585;v00616;v00644;v00664;v00096;v0036\
    7;v00075;v00273;v00101;v00308;v00332;v00544;v00525;v00541;v00544;v00541;v00644;v00585;v00550;v\
    00664;v00616;v00697;v00678;v00694;v00697;v00718;v00694;v00107;v00320;v00896;v00079;v00292;v008\
    80;v00351;v00910;v00097;v00386;v00929;v00102;v00389;v00311;v01130;v00076;v00462;v00276;v01172;\
    v00335;v01193;v00097;v00386;v00370"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v00071/m6466;v00459/m6473;v00093/m6468;v00383/m6474;v00435/m6473;v00550/m6475;v005\
    85/m6475;v00616/m6475;v00644/m6475;v00664/m6475;v00096/m6465;v00367/m6479;v00075/m6466;v00273/\
    m6479;v00101/m6468;v00308/m6479;v00332/m6479;v00544/m6481;v00525/m6482;v00541/m6482;v00544/m64\
    83;v00541/m6484;v00644/m6486;v00585/m6486;v00550/m6486;v00664/m6486;v00616/m6486;v00697/m6491;\
    v00678/m6574;v00694/m6493;v00697/m6496;v00718/m6574;v00694/m6497;v00107/m6466;v00320/m6472;v00\
    896/m6508;v00079/m6468;v00292/m6472;v00880/m6508;v00351/m6472;v00910/m6508;v00097/m6470;v00386\
    /m6472;v00929/m6508;v00102/m6466;v00389/m6473;v00311/m6472;v01130/m6510;v00076/m6468;v00462/m6\
    474;v00276/m6472;v01172/m6510;v00335/m6472;v01193/m6510;v00097/m6468;v00386/m6474;v00370/m6472"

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
      02324 v03443;v02388 v03508;v02404 v03443;v02324 v03443;v02345 v03323;v02404 v03443;v0037\
      9;v01135 v02601;v03973 v05504 v05504 v07717;v00453;v01177 v02732;v03998 v05581 v05581 v0\
      7749;v01198 v02656;v04004 v05546 v05588 v07755;v00370;v01211 v02745;v04011 v05602 v0560\
      2 v07775;v00389;v00932 v02468;v01130 v02596;v03986 v06075 v05525 v09645;v00462;v00989 v0\
      2494;v01172 v02727;v04050 v06106 v05665 v09732;v01193 v02651;v04056 v06112 v05651 v09713\
      \x3bv00386;v00929 v02462;v01211 v02745"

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
      \x3bv00379/m6473;v01135/m6510 v02601/m6595;v03973/m6616 v05504/m6619 v05504/m6621 v07717\
      /m6623;v00453/m6474;v01177/m6510 v02732/m6595;v03998/m6616 v05581/m6619 v05581/m6621 v07\
      749/m6623;v01198/m6510 v02656/m6595;v04004/m6616 v05546/m6619 v05588/m6621 v07755/m6623;\
      v00370/m6474;v01211/m6511 v02745/m6596;v04011/m6616 v05602/m6619 v05602/m6621 v07775/m66\
      23;v00389/m6473;v00932/m6576 v02468/m6597;v01130/m6510 v02596/m6595;v03986/m6617 v06075/\
      m6620 v05525/m6622 v09645/m6624;v00462/m6474;v00989/m6578 v02494/m6600;v01172/m6510 v027\
      27/m6595;v04050/m6617 v06106/m6620 v05665/m6622 v09732/m6624;v01193/m6510 v02651/m6595;v\
      04056/m6617 v06112/m6620 v05651/m6622 v09713/m6624;v00386/m6474;v00929/m6578 v02462/m660\
      0;v01211/m6510 v02745/m6595"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows008From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v00078;v00289;v00348;v00560;v00644;v00664;v00595;v00623;v00101;v00373;v0010\
      1;v00308;v00084;v00279;v00338;v00638;v00544;v00659;v00579;v00611;v00560;v00550;v00530;v0\
      0560;v00550;v00706;v00697;v00718;v00683;v00706;v00697;v00102;v00389;v00932;v00097;v00386\
      \x3bv00929;v00438;v00975;v00076;v00462;v00989;v00107;v00320;v00379;v01135;v00097;v00386;\
      v00370;v01211;v00429;v01232;v00079;v00292;v00453"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v00078/m6470;v00289/m6474;v00348/m6474;v00560/m6477;v00644/m6475;v00664/m6476;v0\
    0595/m6477;v00623/m6477;v00101/m6467;v00373/m6480;v00101/m6468;v00308/m6479;v00084/m6470;v0027\
    9/m6480;v00338/m6480;v00638/m6481;v00544/m6483;v00659/m6482;v00579/m6483;v00611/m6484;v00560/m\
    6485;v00550/m6486;v00530/m6486;v00560/m6487;v00550/m6488;v00706/m6494;v00697/m6496;v00718/m649\
    3;v00683/m6500;v00706/m6502;v00697/m6575;v00102/m6469;v00389/m6471;v00932/m6506;v00097/m6470;v\
    00386/m6472;v00929/m6508;v00438/m6472;v00975/m6508;v00076/m6470;v00462/m6472;v00989/m6508;v001\
    07/m6469;v00320/m6474;v00379/m6471;v01135/m6511;v00097/m6468;v00386/m6474;v00370/m6472;v01211/\
    m6510;v00429/m6472;v01232/m6511;v00079/m6470;v00292/m6474;v00453/m6472"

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
    76 v03335;v02292 v03286;v02324 v03393;v00311;v01130 v02596;v03986 v05525 v05525 v07743;v00370;\
    v01211 v02745;v04011 v05602 v05602 v07775;v01227 v02690;v04036 v05567 v05630 v07815;v00276;v01\
    172 v02727;v04050 v05665 v05665 v07861;v00320;v00896 v02450;v01135 v02601;v03973 v06094 v0550\
    4 v09631;v00386;v00929 v02462;v01211 v02745;v04011 v06125 v05602 v09699;v01232 v02685;v04017 v\
    06150 v05595 v09692;v00292;v00880 v02421;v01177 v02732"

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
      02292/m6593 v03286/m6614;v02324/m6592 v03393/m6614;v00311/m6474;v01130/m6511 v02596/m659\
      6;v03986/m6616 v05525/m6619 v05525/m6621 v07743/m6623;v00370/m6474;v01211/m6511 v02745/m\
      6596;v04011/m6616 v05602/m6619 v05602/m6621 v07775/m6623;v01227/m6511 v02690/m6595;v0403\
      6/m6616 v05567/m6619 v05630/m6621 v07815/m6623;v00276/m6474;v01172/m6511 v02727/m6596;v0\
      4050/m6616 v05665/m6619 v05665/m6621 v07861/m6623;v00320/m6474;v00896/m6578 v02450/m6600\
      \x3bv01135/m6511 v02601/m6596;v03973/m6617 v06094/m6620 v05504/m6622 v09631/m6624;v00386\
      /m6474;v00929/m6578 v02462/m6600;v01211/m6510 v02745/m6595;v04011/m6617 v06125/m6620 v05\
      602/m6622 v09699/m6625;v01232/m6511 v02685/m6595;v04017/m6617 v06150/m6620 v05595/m6622 \
      v09692/m6625;v00292/m6474;v00880/m6578 v02421/m6600;v01177/m6511 v02732/m6596"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows016From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00957 v02449;v01483 v02819;v01636 v02979;v01636 v02958;v01557 v02945;v01\
      557 v02840;v00332;v01183 v02641;v00426;v01217 v02675;v00338;v01141 v02565;v01259 v02662;\
      v02065 v03126;v02165 v03246;v02181 v03176;v02065 v03126;v02181 v03176;v01557 v02945;v016\
      36 v02979;v01483 v02819;v01557 v02840;v01636 v02958;v02308 v03372;v02372 v03492;v02372 v\
      03422;v02308 v03372;v02308 v03307;v02372 v03422;v00344;v01151 v02575;v03992 v05518 v0551\
      8 v07730;v00429;v01232 v02685;v04017 v05595 v05595 v07762;v01266 v02669;v04043 v05560 v0\
      5623 v07794;v00335;v01193 v02651;v04056 v05651 v05651 v07835;v00354;v00914 v02440;v0115\
      6 v02580;v03979 v06087 v05497 v09619;v00438;v00975 v02480;v01227 v02690;v04036 v06118 v0\
      5567 v09659;v01266 v02669;v04043 v06143 v05560 v09652;v00351;v00910 v02437;v01198 v02656"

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
      \x3bv02372/m6593 v03422/m6615;v00344/m6473;v01151/m6511 v02575/m6596;v03992/m6616 v05518\
      /m6619 v05518/m6621 v07730/m6623;v00429/m6474;v01232/m6510 v02685/m6596;v04017/m6616 v05\
      595/m6619 v05595/m6621 v07762/m6623;v01266/m6511 v02669/m6596;v04043/m6616 v05560/m6619 \
      v05623/m6621 v07794/m6623;v00335/m6474;v01193/m6511 v02651/m6596;v04056/m6616 v05651/m66\
      19 v05651/m6621 v07835/m6623;v00354/m6473;v00914/m6576 v02440/m6666;v01156/m6511 v02580/\
      m6596;v03979/m6617 v06087/m6620 v05497/m6622 v09619/m6625;v00438/m6474;v00975/m6578 v024\
      80/m6667;v01227/m6510 v02690/m6596;v04036/m6617 v06118/m6620 v05567/m6622 v09659/m6625;v\
      01266/m6510 v02669/m6595;v04043/m6617 v06143/m6620 v05560/m6622 v09652/m6625;v00351/m647\
      4;v00910/m6578 v02437/m6600;v01198/m6511 v02656/m6596"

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
    ";;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03307;v01759 v03286;v01759 v03307;v01759 v03286;v0\
      0525;v02202 v03262;v00544;v02086 v03197;v00544;v02086 v03197;v02165 v03246;v02785 v03520\
      \x3bv02806 v03548;v02819 v03536;v02861 v03561;v02903 v03582;v02785 v03520;v02861 v03561;\
      v02806 v03548;v02819 v03536;v02903 v03582;v03274 v03641;v03286 v03665;v03286 v03653;v032\
      86 v03665;v03286 v03653;v03323 v03686;v00534;v01457 v02800;v04127 v05686 v05686 v07911;v\
      00570;v01477 v02855;v04132 v05705 v05705 v07917;v01494 v02834;v04138 v05698 v05712 v0792\
      3;v00556;v01514 v02897;v04144 v05726 v05726 v07943;v00537;v01453 v02795;v01453 v02795;v0\
      4255 v06403 v06403 v10216;v00566;v01509 v02892;v01472 v02850;v04259 v06417 v06445 v10233\
      \x3bv01490 v02829;v04266 v06424 v06438 v10226;v00566;v01472 v02850;v01509 v02892"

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
      \x3bv00534/m6477;v01457/m6626 v02800/m6664;v04127/m6719 v05686/m6728 v05686/m6734 v07911\
      /m6739;v00570/m6475;v01477/m6626 v02855/m6664;v04132/m6719 v05705/m6728 v05705/m6734 v07\
      917/m6739;v01494/m6626 v02834/m6664;v04138/m6719 v05698/m6728 v05712/m6734 v07923/m6739;\
      v00556/m6477;v01514/m6626 v02897/m6664;v04144/m6719 v05726/m6728 v05726/m6734 v07943/m67\
      39;v00537/m6475;v01453/m6628 v02795/m6668;v01453/m6626 v02795/m6664;v04255/m6723 v06403/\
      m6730 v06403/m6736 v10216/m6742;v00566/m6475;v01509/m6628 v02892/m6668;v01472/m6626 v028\
      50/m6664;v04259/m6721 v06417/m6730 v06445/m6736 v10233/m6740;v01490/m6626 v02829/m6664;v\
      04266/m6721 v06424/m6730 v06438/m6736 v10226/m6740;v00566/m6477;v01472/m6628 v02850/m666\
      8;v01509/m6626 v02892/m6664"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows016From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v01775 v03464;v01791 v03372;v01807 v03480;v01819 v03422;v00544;v02086 v\
      03197;v00579;v02028 v03089;v00638;v02049 v03110;v02065 v03126;v02806 v03548;v02785 v0352\
      0;v02840 v03548;v02861 v03561;v02882 v03561;v02861 v03561;v03021 v03603;v02861 v03561;v0\
      2958 v03582;v03034 v03616;v03286 v03665;v03335 v03702;v03356 v03665;v03393 v03730;v0340\
      9 v03686;v03443 v03730;v00570;v01477 v02855;v04132 v05705 v05705 v07917;v00605;v01535 v0\
      2939;v04150 v05740 v05740 v07949;v01572 v02954;v04161 v05747 v05752 v07955;v00650;v0159\
      3 v03015;v04168 v05773 v05773 v07975;v00566;v01509 v02892;v01472 v02850;v04259 v06417 v0\
      6445 v10233;v00601;v01667 v03065;v01530 v02930;v04272 v06508 v06634 v10247;v01567 v02949\
      \x3bv04285 v06515 v06620 v10254;v00654;v01588 v03006;v01588 v03006"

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
      03730/m6698;v03409/m6650 v03686/m6706;v03443/m6650 v03730/m6700;v00570/m6475;v01477/m662\
      6 v02855/m6664;v04132/m6719 v05705/m6728 v05705/m6734 v07917/m6739;v00605/m6475;v01535/m\
      6626 v02939/m6665;v04150/m6719 v05740/m6729 v05740/m6735 v07949/m6739;v01572/m6626 v0295\
      4/m6664;v04161/m6719 v05747/m6728 v05752/m6735 v07955/m6739;v00650/m6477;v01593/m6626 v0\
      3015/m6665;v04168/m6719 v05773/m6729 v05773/m6735 v07975/m6739;v00566/m6475;v01509/m662\
      8 v02892/m6668;v01472/m6626 v02850/m6664;v04259/m6721 v06417/m6730 v06445/m6736 v10233/m\
      6740;v00601/m6475;v01667/m6628 v03065/m6668;v01530/m6626 v02930/m6665;v04272/m6721 v0650\
      8/m6730 v06634/m6736 v10247/m6741;v01567/m6626 v02949/m6665;v04285/m6721 v06515/m6730 v0\
      6620/m6736 v10254/m6740;v00654/m6475;v01588/m6628 v03006/m6669;v01588/m6626 v03006/m6665"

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
    07 v03665;v03372 v03718;v03372 v03665;v03422 v03746;v03422 v03686;v03492 v03746;v00570;v01477 \
    v02815;v04132 v05693 v05693 v07873;v00630;v01552 v02834;v04156 v05698 v05698 v07879;v01572 v02\
    855;v04161 v05705 v05712 v07885;v00670;v01614 v02918;v04174 v05733 v05733 v07905;v00566;v0150\
    9 v02871;v01472 v02810;v04259 v06410 v06431 v10221;v00627;v01685 v03044;v01548 v02825;v04279 v\
    06466 v06599 v10226;v01567 v02846;v04285 v06473 v06592 v10233;v00674;v01609 v02964;v01609 v029\
    09"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v01791/m6635 v03356/m6670;v01819/m6632 v03422/m6670;v01819/m6634 v03409/m66\
    70;v00541/m6476;v02218/m6644 v03197/m6679;v00611/m6476;v02107/m6644 v03147/m6678;v00659/m6476;\
    v02128/m6645 v03163/m6680;v02181/m6644 v03176/m6679;v02840/m6646 v03548/m6687;v02819/m6647 v03\
    536/m6686;v02945/m6646 v03548/m6689;v02958/m6647 v03582/m6687;v02979/m6647 v03582/m6689;v02882\
    /m6648 v03561/m6691;v03034/m6648 v03616/m6690;v02903/m6649 v03582/m6694;v02979/m6648 v03582/m6\
    693;v03076/m6648 v03632/m6696;v03307/m6650 v03665/m6699;v03372/m6650 v03718/m6698;v03372/m665\
    1 v03665/m6701;v03422/m6652 v03746/m6699;v03422/m6653 v03686/m6707;v03492/m6650 v03746/m6701;v\
    00570/m6476;v01477/m6627 v02815/m6664;v04132/m6720 v05693/m6728 v05693/m6734 v07873/m6739;v006\
    30/m6475;v01552/m6626 v02834/m6665;v04156/m6719 v05698/m6729 v05698/m6735 v07879/m6739;v01572/\
    m6627 v02855/m6665;v04161/m6720 v05705/m6729 v05712/m6735 v07885/m6739;v00670/m6477;v01614/m66\
    27 v02918/m6665;v04174/m6720 v05733/m6729 v05733/m6735 v07905/m6739;v00566/m6476;v01509/m6629 \
    v02871/m6668;v01472/m6627 v02810/m6665;v04259/m6722 v06410/m6730 v06431/m6736 v10221/m6740;v00\
    627/m6475;v01685/m6628 v03044/m6668;v01548/m6626 v02825/m6665;v04279/m6721 v06466/m6730 v06599\
    /m6736 v10226/m6741;v01567/m6627 v02846/m6665;v04285/m6722 v06473/m6730 v06592/m6736 v10233/m6\
    741;v00674/m6476;v01609/m6628 v02964/m6669;v01609/m6627 v02909/m6665"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows016From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v01775 v03464;v01791 v03372;v00544;v02086 v03197;v00638;v02049 v03110;v005\
    79;v02028 v03089;v02065 v03126;v02861 v03561;v02861 v03561;v02958 v03582;v03021 v03603;v03034 \
    v03616;v02806 v03548;v02861 v03561;v02785 v03520;v02840 v03548;v02882 v03561;v03286 v03665;v03\
    393 v03730;v03409 v03686;v03335 v03702;v03356 v03665;v03443 v03730;v00556;v01514 v02897;v0414\
    4 v05726 v05726 v07943;v00650;v01593 v03015;v04168 v05773 v05773 v07975;v01651 v02994;v04191 v\
    05766 v05790 v08015;v00591;v01672 v03070;v04198 v05809 v05809 v08061;v00566;v01472 v02850;v015\
    09 v02892;v04259 v06445 v06417 v10233;v00654;v01588 v03006;v01588 v03006;v04292 v06536 v06536 \
    v10271;v01646 v02989;v04301 v06571 v06529 v10264;v00601;v01530 v02930;v01667 v03065"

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
      2 v03730/m6706;v00556/m6477;v01514/m6626 v02897/m6664;v04144/m6719 v05726/m6728 v05726/m\
      6734 v07943/m6739;v00650/m6477;v01593/m6626 v03015/m6665;v04168/m6719 v05773/m6729 v0577\
      3/m6735 v07975/m6739;v01651/m6626 v02994/m6664;v04191/m6719 v05766/m6728 v05790/m6734 v0\
      8015/m6739;v00591/m6477;v01672/m6626 v03070/m6664;v04198/m6719 v05809/m6728 v05809/m673\
      4 v08061/m6739;v00566/m6477;v01472/m6628 v02850/m6668;v01509/m6626 v02892/m6664;v04259/m\
      6723 v06445/m6730 v06417/m6736 v10233/m6742;v00654/m6475;v01588/m6628 v03006/m6669;v0158\
      8/m6626 v03006/m6665;v04292/m6723 v06536/m6730 v06536/m6736 v10271/m6743;v01646/m6626 v0\
      2989/m6664;v04301/m6723 v06571/m6730 v06529/m6736 v10264/m6740;v00601/m6477;v01530/m662\
      8 v02930/m6669;v01667/m6626 v03065/m6664"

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
    03422 v03686;v03372 v03718;v03372 v03665;v03492 v03746;v00556;v01514 v02876;v04144 v05719 v057\
    19 v07930;v00670;v01614 v02973;v04174 v05759 v05759 v07962;v01651 v02973;v04191 v05759 v05785 \
    v07994;v00620;v01689 v03049;v04204 v05802 v05802 v08035;v00566;v01472 v02810;v01509 v02871;v04\
    259 v06431 v06410 v10221;v00674;v01609 v02909;v01609 v02964;v04297 v06522 v06494 v10240;v0164\
    6 v02968;v04301 v06557 v06487 v10240;v00627;v01548 v02825;v01685 v03044"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01791/m6639 v03356/m6672;v00541/m6478;v02218/m6645 v03197/m6681;v00659/m\
    6478;v02128/m6644 v03163/m6678;v00611/m6478;v02107/m6645 v03147/m6680;v02181/m6645 v03176/m668\
    1;v02882/m6646 v03561/m6683;v02903/m6647 v03582/m6686;v02979/m6646 v03582/m6685;v03034/m6646 v\
    03616/m6682;v03076/m6646 v03632/m6688;v02840/m6648 v03548/m6695;v02958/m6649 v03582/m6695;v028\
    19/m6649 v03536/m6694;v02945/m6648 v03548/m6697;v02979/m6649 v03582/m6697;v03307/m6652 v03665/\
    m6703;v03422/m6650 v03746/m6698;v03422/m6651 v03686/m6701;v03372/m6652 v03718/m6702;v03372/m66\
    53 v03665/m6705;v03492/m6652 v03746/m6706;v00556/m6478;v01514/m6627 v02876/m6664;v04144/m6720 \
    v05719/m6728 v05719/m6734 v07930/m6739;v00670/m6478;v01614/m6626 v02973/m6665;v04174/m6719 v05\
    759/m6729 v05759/m6735 v07962/m6739;v01651/m6627 v02973/m6664;v04191/m6720 v05759/m6728 v05785\
    /m6734 v07994/m6739;v00620/m6477;v01689/m6626 v03049/m6664;v04204/m6719 v05802/m6728 v05802/m6\
    734 v08035/m6739;v00566/m6478;v01472/m6629 v02810/m6669;v01509/m6627 v02871/m6664;v04259/m672\
    4 v06431/m6730 v06410/m6736 v10221/m6742;v00674/m6475;v01609/m6629 v02909/m6669;v01609/m6626 v\
    02964/m6665;v04297/m6724 v06522/m6730 v06494/m6736 v10240/m6744;v01646/m6627 v02968/m6664;v043\
    01/m6724 v06557/m6730 v06487/m6736 v10240/m6743;v00627/m6477;v01548/m6628 v02825/m6669;v01685/\
    m6626 v03044/m6664"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows016From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v00071;v00459;v00093;v00383;v00093;v00383;v00435;v00585;v00550;v00616;v0\
    0644;v00664;v00585;v00644;v00550;v00616;v00664;v00678;v00697;v00694;v00697;v00694;v00718;v0007\
    9;v00292;v00880;v00107;v00320;v00896;v00351;v00910;v00097;v00386;v00929;v00085;v00282;v00282;v\
    01111;v00104;v00376;v00314;v01126;v00341;v01147;v00104;v00314;v00376"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v00071/m6465;v00459/m6479;v00093/m6465;v00383/m6479;v00093/m6467;v00383/\
    m6480;v00435/m6479;v00585/m6481;v00550/m6481;v00616/m6481;v00644/m6481;v00664/m6481;v00585/m64\
    85;v00644/m6485;v00550/m6485;v00616/m6485;v00664/m6485;v00678/m6490;v00697/m6489;v00694/m6490;\
    v00697/m6494;v00694/m6495;v00718/m6490;v00079/m6467;v00292/m6471;v00880/m6506;v00107/m6465;v00\
    320/m6471;v00896/m6506;v00351/m6471;v00910/m6506;v00097/m6469;v00386/m6471;v00929/m6506;v00085\
    /m6465;v00282/m6473;v00282/m6471;v01111/m6511;v00104/m6465;v00376/m6473;v00314/m6471;v01126/m6\
    510;v00341/m6471;v01147/m6510;v00104/m6467;v00314/m6473;v00376/m6471"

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
    v03443;v02404 v03443;v02345 v03323;v00453;v01177 v02732;v03998 v05581 v05581 v07749;v00379;v01\
    135 v02601;v03973 v05504 v05504 v07717;v01198 v02656;v04004 v05546 v05588 v07755;v00370;v0121\
    1 v02745;v04011 v05602 v05602 v07775;v00456;v01168 v02718;v01168 v02718;v04904 v08227 v08227 v\
    10354;v00376;v01208 v02739;v01126 v02587;v04909 v08234 v08246 v10359;v01189 v02642;v04914 v082\
    39 v08253 v10366;v00376;v01126 v02587;v01208 v02739"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v00985/m6654 v02493/m6708;v00383/m6479;v00925/m6654 v02461/m6708;v\
      00383/m6480;v00925/m6656 v02461/m6710;v00969/m6655 v02477/m6709;v01657/m6657 v03055/m671\
      1;v01499/m6657 v02882/m6711;v01678/m6657 v03034/m6711;v01578/m6657 v03000/m6712;v01599/m\
      6658 v02903/m6712;v01657/m6659 v03055/m6714;v01578/m6659 v03000/m6713;v01499/m6659 v0288\
      2/m6714;v01678/m6659 v03034/m6714;v01599/m6660 v02903/m6713;v02388/m6661 v03508/m6715;v0\
      2324/m6661 v03443/m6715;v02404/m6661 v03443/m6716;v02324/m6662 v03443/m6717;v02404/m666\
      2 v03443/m6718;v02345/m6663 v03323/m6715;v00453/m6480;v01177/m6640 v02732/m6674;v03998/m\
      6725 v05581/m6731 v05581/m6737 v07749/m6745;v00379/m6479;v01135/m6640 v02601/m6674;v0397\
      3/m6725 v05504/m6731 v05504/m6737 v07717/m6745;v01198/m6640 v02656/m6674;v04004/m6725 v0\
      5546/m6731 v05588/m6737 v07755/m6745;v00370/m6480;v01211/m6641 v02745/m6675;v04011/m672\
      5 v05602/m6731 v05602/m6737 v07775/m6745;v00456/m6479;v01168/m6642 v02718/m6676;v01168/m\
      6640 v02718/m6674;v04904/m6726 v08227/m6732 v08227/m6738 v10354/m6747;v00376/m6479;v0120\
      8/m6643 v02739/m6677;v01126/m6640 v02587/m6674;v04909/m6727 v08234/m6733 v08246/m6738 v1\
      0359/m6746;v01189/m6640 v02642/m6674;v04914/m6726 v08239/m6732 v08253/m6738 v10366/m6746\
      \x3bv00376/m6480;v01126/m6642 v02587/m6676;v01208/m6641 v02739/m6675"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock028.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows024From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00078;v00289;v00106;v00317;v00348;v00550;v00530;v00550;v00560;v0\
      0560;v00644;v00595;v00560;v00664;v00623;v00697;v00683;v00697;v00706;v00718;v00706;v00107\
      \x3bv00320;v00896;v00087;v00295;v00883;v00354;v00914;v00102;v00389;v00932;v00104;v00376;\
      v00314;v01126;v00085;v00456;v00282;v01168;v00341;v01189;v00104;v00376;v00376"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00078/m6466;v00289/m6479;v00106/m6468;v00317/m6479;v00348/m6479;v0055\
    0/m6481;v00530/m6481;v00550/m6482;v00560/m6483;v00560/m6484;v00644/m6485;v00595/m6486;v00560/m\
    6486;v00664/m6487;v00623/m6486;v00697/m6489;v00683/m6491;v00697/m6493;v00706/m6496;v00718/m674\
    8;v00706/m6497;v00107/m6465;v00320/m6471;v00896/m6506;v00087/m6468;v00295/m6472;v00883/m6508;v\
    00354/m6472;v00914/m6508;v00102/m6470;v00389/m6472;v00932/m6508;v00104/m6465;v00376/m6473;v003\
    14/m6471;v01126/m6510;v00085/m6466;v00456/m6473;v00282/m6472;v01168/m6510;v00341/m6472;v01189/\
    m6510;v00104/m6468;v00376/m6474;v00376/m6472"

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
    09;v02292 v03286;v00379;v01135 v02601;v03973 v05504 v05504 v07717;v00285;v01114 v02559;v03967 \
    v05490 v05490 v07711;v01156 v02580;v03979 v05497 v05511 v07723;v00311;v01130 v02596;v03986 v05\
    525 v05525 v07743;v00376;v01208 v02739;v01126 v02587;v04909 v08234 v08246 v10359;v00282;v0116\
    8 v02718;v01111 v02553;v04904 v08227 v08296 v10373;v01147 v02566;v04914 v08239 v08301 v10380;v\
    00314;v01126 v02587;v01126 v02587"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v00876/m6654 v02420/m6708;v00317/m6479;v00892/m6654 v02449/m6708;v009\
    04/m6655 v02436/m6776;v01499/m6657 v02882/m6711;v01446/m6657 v02785/m6711;v01499/m6658 v02861/\
    m6711;v01462/m6657 v02840/m6711;v01462/m6658 v02806/m6711;v01578/m6659 v03000/m6713;v01520/m66\
    59 v02924/m6713;v01462/m6659 v02840/m6714;v01599/m6659 v02958/m6713;v01541/m6659 v02819/m6713;\
    v02324/m6661 v03443/m6715;v02276/m6661 v03335/m6715;v02324/m6764 v03393/m6715;v02292/m6661 v03\
    356/m6715;v02345/m6661 v03409/m6715;v02292/m6764 v03286/m6715;v00379/m6479;v01135/m6640 v02601\
    /m6674;v03973/m6725 v05504/m6731 v05504/m6737 v07717/m6745;v00285/m6479;v01114/m6641 v02559/m6\
    675;v03967/m6725 v05490/m6731 v05490/m6737 v07711/m6745;v01156/m6640 v02580/m6674;v03979/m672\
    5 v05497/m6731 v05511/m6737 v07723/m6745;v00311/m6480;v01130/m6641 v02596/m6675;v03986/m6725 v\
    05525/m6731 v05525/m6737 v07743/m6745;v00376/m6479;v01208/m6643 v02739/m6677;v01126/m6640 v025\
    87/m6674;v04909/m6727 v08234/m6733 v08246/m6738 v10359/m6746;v00282/m6479;v01168/m6643 v02718/\
    m6677;v01111/m6641 v02553/m6675;v04904/m6798 v08227/m6733 v08296/m6808 v10373/m6746;v01147/m66\
    40 v02566/m6674;v04914/m6727 v08239/m6733 v08301/m6738 v10380/m6746;v00314/m6479;v01126/m6643 \
    v02587/m6677;v01126/m6641 v02587/m6675"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows024From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00078;v00289;v00348;v00644;v00560;v00664;v00595;v00623;v00550;v0056\
    0;v00530;v00550;v00560;v00697;v00706;v00718;v00683;v00697;v00706;v00097;v00386;v00929;v00102;v\
    00389;v00932;v00438;v00975;v00076;v00462;v00989;v00104;v00314;v00376;v01126;v00104;v00376;v003\
    76;v01208;v00432;v01223;v00085;v00282;v00456"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00078/m6469;v00289/m6480;v00348/m6480;v00644/m6481;v00560/m648\
      3;v00664/m6482;v00595/m6483;v00623/m6483;v00550/m6485;v00560/m6486;v00530/m6485;v00550/m\
      6487;v00560/m6488;v00697/m6494;v00706/m6496;v00718/m6492;v00683/m6498;v00697/m6502;v0070\
      6/m6503;v00097/m6469;v00386/m6471;v00929/m6506;v00102/m6470;v00389/m6472;v00932/m6508;v0\
      0438/m6471;v00975/m6506;v00076/m6469;v00462/m6471;v00989/m6506;v00104/m6467;v00314/m6473\
      \x3bv00376/m6471;v01126/m6511;v00104/m6468;v00376/m6474;v00376/m6472;v01208/m6511;v00432\
      /m6471;v01223/m6511;v00085/m6470;v00282/m6474;v00456/m6471"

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
      \x3bv02292 v03286;v00370;v01211 v02745;v04011 v05602 v05602 v07775;v00311;v01130 v02596;\
      v03986 v05525 v05525 v07743;v01227 v02690;v04036 v05567 v05630 v07815;v00276;v01172 v027\
      27;v04050 v05665 v05665 v07861;v00376;v01126 v02587;v01208 v02739;v04909 v08246 v08234 v\
      10359;v00314;v01126 v02587;v01126 v02587;v04909 v08246 v08246 v10387;v01223 v02676;v0492\
      1 v08279 v08260 v10392;v00282;v01111 v02553;v01168 v02718"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v00876/m6656 v02420/m6710;v00904/m6753 v02436/m6778;v01578/m6657 v0\
    3000/m6712;v01462/m6657 v02840/m6711;v01599/m6657 v02958/m6712;v01520/m6657 v02924/m6712;v0154\
    1/m6657 v02819/m6712;v01499/m6659 v02882/m6714;v01462/m6659 v02840/m6714;v01446/m6659 v02785/m\
    6714;v01499/m6660 v02861/m6714;v01462/m6660 v02806/m6714;v02324/m6662 v03443/m6717;v02292/m666\
    1 v03356/m6715;v02345/m6662 v03409/m6717;v02276/m6662 v03335/m6717;v02324/m6765 v03393/m6717;v\
    02292/m6766 v03286/m6717;v00370/m6480;v01211/m6641 v02745/m6675;v04011/m6725 v05602/m6731 v056\
    02/m6737 v07775/m6745;v00311/m6480;v01130/m6641 v02596/m6675;v03986/m6725 v05525/m6731 v05525/\
    m6737 v07743/m6745;v01227/m6641 v02690/m6674;v04036/m6725 v05567/m6731 v05630/m6737 v07815/m67\
    45;v00276/m6480;v01172/m6641 v02727/m6675;v04050/m6725 v05665/m6731 v05665/m6737 v07861/m6745;\
    v00376/m6480;v01126/m6642 v02587/m6676;v01208/m6641 v02739/m6675;v04909/m6799 v08246/m6732 v08\
    234/m6808 v10359/m6747;v00314/m6479;v01126/m6643 v02587/m6677;v01126/m6641 v02587/m6675;v04909\
    /m6800 v08246/m6733 v08246/m6808 v10387/m6747;v01223/m6641 v02676/m6674;v04921/m6800 v08279/m6\
    733 v08260/m6808 v10392/m6747;v00282/m6480;v01111/m6643 v02553/m6677;v01168/m6641 v02718/m6675"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows024From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v00957 v02449;v01636 v02979;v01483 v02819;v01636 v02958;v01557 v02\
    945;v01557 v02840;v01636 v02979;v01557 v02945;v01483 v02819;v01636 v02958;v01557 v02840;v0237\
    2 v03492;v02308 v03372;v02372 v03422;v02308 v03372;v02372 v03422;v02308 v03307;v00429;v01232 v\
    02685;v04017 v05595 v05595 v07762;v00344;v01151 v02575;v03992 v05518 v05518 v07730;v01266 v026\
    69;v04043 v05560 v05623 v07794;v00335;v01193 v02651;v04056 v05651 v05651 v07835;v00432;v01223 \
    v02676;v01223 v02676;v04921 v08260 v08260 v10288;v00341;v01189 v02642;v01147 v02566;v04914 v08\
    253 v08301 v10293;v01263 v02663;v04931 v08284 v08320 v10300;v00341;v01147 v02566;v01189 v02642"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v00957/m6654 v02449/m6777;v01636/m6657 v02979/m6711;v01483/m6657 v\
    02819/m6711;v01636/m6658 v02958/m6711;v01557/m6657 v02945/m6711;v01557/m6658 v02840/m6712;v016\
    36/m6659 v02979/m6714;v01557/m6659 v02945/m6714;v01483/m6659 v02819/m6714;v01636/m6660 v02958/\
    m6714;v01557/m6660 v02840/m6713;v02372/m6661 v03492/m6715;v02308/m6661 v03372/m6715;v02372/m67\
    64 v03422/m6716;v02308/m6662 v03372/m6717;v02372/m6766 v03422/m6718;v02308/m6663 v03307/m6715;\
    v00429/m6480;v01232/m6640 v02685/m6675;v04017/m6725 v05595/m6731 v05595/m6737 v07762/m6745;v00\
    344/m6479;v01151/m6641 v02575/m6675;v03992/m6725 v05518/m6731 v05518/m6737 v07730/m6745;v01266\
    /m6641 v02669/m6675;v04043/m6725 v05560/m6731 v05623/m6737 v07794/m6745;v00335/m6480;v01193/m6\
    641 v02651/m6675;v04056/m6725 v05651/m6731 v05651/m6737 v07835/m6745;v00432/m6479;v01223/m664\
    2 v02676/m6677;v01223/m6640 v02676/m6675;v04921/m6726 v08260/m6732 v08260/m6738 v10288/m6747;v\
    00341/m6479;v01189/m6643 v02642/m6677;v01147/m6641 v02566/m6675;v04914/m6798 v08253/m6733 v083\
    01/m6808 v10293/m6746;v01263/m6641 v02663/m6675;v04931/m6798 v08284/m6733 v08320/m6808 v10300/\
    m6746;v00341/m6480;v01147/m6643 v02566/m6677;v01189/m6641 v02642/m6675"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775 v03464;v01759 v03307;v01791 v03372;v01807 v03480;v01819 v0\
    3422;v03021 v03603;v02861 v03561;v02861 v03561;v03034 v03616;v02958 v03582;v03335 v03702;v0328\
    6 v03665;v03356 v03665;v03393 v03730;v03443 v03730;v03409 v03686;v00605;v01535 v02939;v04150 v\
    05740 v05740 v07949;v00570;v01477 v02855;v04132 v05705 v05705 v07917;v01572 v02954;v04161 v057\
    47 v05752 v07955;v00650;v01593 v03015;v04168 v05773 v05773 v07975;v00598;v02038 v03095;v01526 \
    v02927;v05213 v08337 v08656 v10621;v00563;v02096 v03203;v01468 v02841;v05220 v08350 v08684 v10\
    628;v01563 v02946;v05234 v08357 v08691 v10635;v00647;v02055 v03113;v01584 v03003"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6754 v03464/m6779;v01759/m6754 v03307/m6779;v01791/m6755 \
    v03372/m6780;v01807/m6754 v03480/m6779;v01819/m6755 v03422/m6782;v03021/m6762 v03603/m6787;v02\
    861/m6762 v03561/m6783;v02861/m6763 v03561/m6787;v03034/m6763 v03616/m6787;v02958/m6762 v03582\
    /m6785;v03335/m6767 v03702/m6789;v03286/m6767 v03665/m6789;v03356/m6767 v03665/m6790;v03393/m6\
    767 v03730/m6789;v03443/m6767 v03730/m6790;v03409/m6767 v03686/m6794;v00605/m6481;v01535/m674\
    9 v02939/m6771;v04150/m6796 v05740/m6802 v05740/m6806 v07949/m6810;v00570/m6481;v01477/m6749 v\
    02855/m6772;v04132/m6796 v05705/m6803 v05705/m6807 v07917/m6810;v01572/m6749 v02954/m6772;v041\
    61/m6796 v05747/m6803 v05752/m6806 v07955/m6810;v00650/m6483;v01593/m6749 v03015/m6771;v04168/\
    m6796 v05773/m6802 v05773/m6806 v07975/m6810;v00598/m6481;v02038/m6751 v03095/m6773;v01526/m67\
    49 v02927/m6771;v05213/m6801 v08337/m6804 v08656/m6809 v10621/m6811;v00563/m6481;v02096/m6751 \
    v03203/m6773;v01468/m6749 v02841/m6772;v05220/m6801 v08350/m6804 v08684/m6809 v10628/m6811;v01\
    563/m6749 v02946/m6772;v05234/m6801 v08357/m6804 v08691/m6809 v10635/m6811;v00647/m6483;v02055\
    /m6752 v03113/m6775;v01584/m6749 v03003/m6771"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows024From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03286;v01759 v03307;v01759 v03286;v02861 v\
    03561;v02785 v03520;v02806 v03548;v02903 v03582;v02819 v03536;v03286 v03665;v03274 v03641;v032\
    86 v03653;v03286 v03665;v03323 v03686;v03286 v03653;v00570;v01477 v02855;v04132 v05705 v05705 \
    v07917;v00534;v01457 v02800;v04127 v05686 v05686 v07911;v01494 v02834;v04138 v05698 v05712 v07\
    923;v00556;v01514 v02897;v04144 v05726 v05726 v07943;v00563;v02096 v03203;v01468 v02841;v0522\
    0 v08350 v08684 v10628;v00531;v02208 v03265;v01449 v02786;v05262 v08392 v08838 v10656;v01486 v\
    02820;v05276 v08398 v08845 v10663;v00553;v02092 v03200;v01505 v02883"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751/m6754 v03274/m6779;v01759/m6757 v03286/m6780;v01759/m676\
    0 v03307/m6781;v01759/m6761 v03286/m6782;v02861/m6762 v03561/m6783;v02785/m6762 v03520/m6783;v\
    02806/m6762 v03548/m6787;v02903/m6762 v03582/m6783;v02819/m6762 v03536/m6783;v03286/m6767 v036\
    65/m6789;v03274/m6767 v03641/m6789;v03286/m6768 v03653/m6789;v03286/m6769 v03665/m6793;v03323/\
    m6767 v03686/m6789;v03286/m6770 v03653/m6793;v00570/m6481;v01477/m6749 v02855/m6772;v04132/m67\
    96 v05705/m6803 v05705/m6807 v07917/m6810;v00534/m6483;v01457/m6749 v02800/m6772;v04127/m6796 \
    v05686/m6803 v05686/m6807 v07911/m6810;v01494/m6749 v02834/m6772;v04138/m6796 v05698/m6803 v05\
    712/m6807 v07923/m6810;v00556/m6483;v01514/m6749 v02897/m6772;v04144/m6796 v05726/m6803 v05726\
    /m6807 v07943/m6810;v00563/m6481;v02096/m6751 v03203/m6773;v01468/m6749 v02841/m6772;v05220/m6\
    801 v08350/m6804 v08684/m6809 v10628/m6811;v00531/m6484;v02208/m6752 v03265/m6775;v01449/m675\
    0 v02786/m6772;v05262/m6801 v08392/m6804 v08838/m6809 v10656/m6811;v01486/m6750 v02820/m6772;v\
    05276/m6801 v08398/m6804 v08845/m6809 v10663/m6811;v00553/m6483;v02092/m6752 v03200/m6775;v015\
    05/m6749 v02883/m6772"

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
      2 v03665;v03422 v03746;v03492 v03746;v03422 v03686;v00630;v01552 v02834;v04156 v05698 v0\
      5698 v07879;v00570;v01477 v02815;v04132 v05693 v05693 v07873;v01572 v02855;v04161 v0570\
      5 v05712 v07885;v00670;v01614 v02918;v04174 v05733 v05733 v07905;v00624;v02117 v03153;v0\
      1544 v02822;v05227 v08344 v08677 v10439;v00561;v02228 v03203;v01465 v02807;v05269 v0835\
      0 v08810 v10446;v01560 v02843;v05311 v08357 v08817 v10453;v00667;v02134 v03166;v01602 v0\
      2906"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6759 v03356/m6779;v01819/m6756 v03422/m6779;v01819/m675\
    8 v03409/m6779;v03034/m6762 v03616/m6783;v02882/m6762 v03561/m6784;v02903/m6763 v03582/m6787;v\
    03076/m6762 v03632/m6788;v02979/m6762 v03582/m6786;v03372/m6767 v03718/m6789;v03307/m6767 v036\
    65/m6791;v03372/m6768 v03665/m6792;v03422/m6769 v03746/m6791;v03492/m6767 v03746/m6792;v03422/\
    m6770 v03686/m6795;v00630/m6481;v01552/m6749 v02834/m6771;v04156/m6796 v05698/m6802 v05698/m68\
    06 v07879/m6810;v00570/m6482;v01477/m6750 v02815/m6772;v04132/m6797 v05693/m6803 v05693/m6807 \
    v07873/m6810;v01572/m6750 v02855/m6771;v04161/m6797 v05705/m6802 v05712/m6806 v07885/m6810;v00\
    670/m6483;v01614/m6750 v02918/m6771;v04174/m6797 v05733/m6802 v05733/m6806 v07905/m6810;v00624\
    /m6482;v02117/m6751 v03153/m6773;v01544/m6750 v02822/m6771;v05227/m6801 v08344/m6804 v08677/m6\
    809 v10439/m6811;v00561/m6482;v02228/m6751 v03203/m6774;v01465/m6750 v02807/m6772;v05269/m680\
    1 v08350/m6805 v08810/m6809 v10446/m6811;v01560/m6750 v02843/m6771;v05311/m6801 v08357/m6805 v\
    08817/m6809 v10453/m6811;v00667/m6483;v02134/m6752 v03166/m6775;v01602/m6750 v02906/m6771"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows032From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775 v03464;v01791 v03372;v02861 v03561;v02806 v03548;v0278\
    5 v03520;v02882 v03561;v02840 v03548;v03393 v03730;v03286 v03665;v03409 v03686;v03335 v03702;v\
    03443 v03730;v03356 v03665;v00650;v01593 v03015;v04168 v05773 v05773 v07975;v00556;v01514 v028\
    97;v04144 v05726 v05726 v07943;v01651 v02994;v04191 v05766 v05790 v08015;v00591;v01672 v03070;\
    v04198 v05809 v05809 v08061;v00647;v02055 v03113;v01584 v03003;v05241 v08364 v08663 v10642;v00\
    553;v02092 v03200;v01505 v02883;v05283 v08404 v08733 v10670;v01642 v02980;v05346 v08424 v0874\
    0 v10691;v00588;v02034 v03092;v01663 v03056"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6760 v03464/m6781;v01791/m6820 v03372/m6782;v02861/m67\
    63 v03561/m6787;v02806/m6762 v03548/m6787;v02785/m6763 v03520/m6787;v02882/m6763 v03561/m6788;\
    v02840/m6763 v03548/m6788;v03393/m6767 v03730/m6789;v03286/m6769 v03665/m6793;v03409/m6768 v03\
    686/m6790;v03335/m6769 v03702/m6793;v03443/m6769 v03730/m6794;v03356/m6769 v03665/m6853;v00650\
    /m6483;v01593/m6749 v03015/m6771;v04168/m6796 v05773/m6802 v05773/m6806 v07975/m6810;v00556/m6\
    483;v01514/m6749 v02897/m6772;v04144/m6796 v05726/m6803 v05726/m6807 v07943/m6810;v01651/m674\
    9 v02994/m6772;v04191/m6796 v05766/m6803 v05790/m6807 v08015/m6810;v00591/m6483;v01672/m6749 v\
    03070/m6772;v04198/m6796 v05809/m6803 v05809/m6807 v08061/m6810;v00647/m6483;v02055/m6752 v031\
    13/m6775;v01584/m6749 v03003/m6771;v05241/m6801 v08364/m6804 v08663/m6809 v10642/m6811;v00553/\
    m6483;v02092/m6752 v03200/m6775;v01505/m6749 v02883/m6772;v05283/m6801 v08404/m6804 v08733/m68\
    09 v10670/m6811;v01642/m6749 v02980/m6772;v05346/m6801 v08424/m6804 v08740/m6809 v10691/m6811;\
    v00588/m6483;v02034/m6752 v03092/m6775;v01663/m6749 v03056/m6772"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v02958 v03582;v02840 v03548;v02819 v03536;\
      v02979 v03582;v02945 v03548;v03422 v03746;v03307 v03665;v03422 v03686;v03372 v03718;v034\
      92 v03746;v03372 v03665;v00670;v01614 v02973;v04174 v05759 v05759 v07962;v00556;v01514 v\
      02876;v04144 v05719 v05719 v07930;v01651 v02973;v04191 v05759 v05785 v07994;v00620;v0168\
      9 v03049;v04204 v05802 v05802 v08035;v00665;v02138 v03166;v01605 v02961;v05255 v08378 v0\
      8698 v10495;v00551;v02224 v03200;v01502 v02862;v05297 v08404 v08852 v10502;v01639 v02959\
      \x3bv05360 v08424 v08873 v10509;v00617;v02113 v03150;v01681 v03035"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6821 v03356/m6781;v02958/m6763 v03582/m6850;v028\
      40/m6762 v03548/m6850;v02819/m6763 v03536/m6787;v02979/m6763 v03582/m6851;v02945/m6762 v\
      03548/m6851;v03422/m6767 v03746/m6789;v03307/m6769 v03665/m6852;v03422/m6768 v03686/m679\
      2;v03372/m6769 v03718/m6793;v03492/m6769 v03746/m6794;v03372/m6770 v03665/m6854;v00670/m\
      6484;v01614/m6749 v02973/m6771;v04174/m6796 v05759/m6802 v05759/m6806 v07962/m6810;v0055\
      6/m6484;v01514/m6750 v02876/m6772;v04144/m6797 v05719/m6803 v05719/m6807 v07930/m6810;v0\
      1651/m6750 v02973/m6772;v04191/m6797 v05759/m6803 v05785/m6807 v07994/m6810;v00620/m6483\
      \x3bv01689/m6749 v03049/m6772;v04204/m6796 v05802/m6803 v05802/m6807 v08035/m6810;v00665\
      /m6484;v02138/m6751 v03166/m6845;v01605/m6749 v02961/m6771;v05255/m6801 v08378/m6804 v08\
      698/m6809 v10495/m6811;v00551/m6484;v02224/m6752 v03200/m6845;v01502/m6750 v02862/m6772;\
      v05297/m6801 v08404/m6805 v08852/m6809 v10502/m6811;v01639/m6750 v02959/m6772;v05360/m68\
      01 v08424/m6805 v08873/m6809 v10509/m6811;v00617/m6484;v02113/m6752 v03150/m6775;v01681/\
      m6750 v03035/m6772"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows032From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775 v03464;v01807 v03480;v01759 v03307;v01791 v03372\
      \x3bv01819 v03422;v03335 v03702;v03393 v03730;v03443 v03730;v03286 v03665;v03356 v03665;\
      v03409 v03686;v00582;v02043 v03104;v04560 v06655 v06655 v08067;v00641;v02060 v03121;v045\
      66 v06662 v06662 v08073;v02080 v03141;v04571 v06668 v06675 v08078;v00547;v02101 v03212;v\
      04578 v06703 v06703 v08101;v00598;v01526 v02927;v02038 v03095;v05213 v08656 v08337 v1062\
      1;v00647;v01584 v03003;v02055 v03113;v05241 v08663 v08364 v10642;v02075 v03132;v05248 v0\
      8670 v08371 v10649;v00563;v01468 v02841;v02096 v03203"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6822 v03464/m6855;v01807/m6822 v03480/m6855;v01759/m\
    6822 v03307/m6855;v01791/m6823 v03372/m6856;v01819/m6823 v03422/m6858;v03335/m6831 v03702/m685\
    9;v03393/m6831 v03730/m6859;v03443/m6831 v03730/m6860;v03286/m6831 v03665/m6859;v03356/m6831 v\
    03665/m6860;v03409/m6831 v03686/m6863;v00582/m6485;v02043/m6812 v03104/m6839;v04560/m6874 v066\
    55/m6880 v06655/m6885 v08067/m6891;v00641/m6485;v02060/m6812 v03121/m6839;v04566/m6874 v06662/\
    m6880 v06662/m6885 v08073/m6891;v02080/m6812 v03141/m6839;v04571/m6874 v06668/m6880 v06675/m68\
    85 v08078/m6891;v00547/m6485;v02101/m6812 v03212/m6839;v04578/m6874 v06703/m6880 v06703/m6885 \
    v08101/m6891;v00598/m6485;v01526/m6816 v02927/m6846;v02038/m6812 v03095/m6839;v05213/m6877 v08\
    656/m6883 v08337/m6888 v10621/m6896;v00647/m6486;v01584/m6816 v03003/m6846;v02055/m6813 v03113\
    /m6840;v05241/m6877 v08663/m6883 v08364/m6888 v10642/m6896;v02075/m6812 v03132/m6839;v05248/m6\
    877 v08670/m6883 v08371/m6888 v10649/m6896;v00563/m6485;v01468/m6816 v02841/m6847;v02096/m681\
    2 v03203/m6839"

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
    393 v03730;v03335 v03702;v03443 v03730;v03286 v03665;v03409 v03686;v03356 v03665;v00641;v0206\
    0 v03121;v04566 v06662 v06662 v08073;v00582;v02043 v03104;v04560 v06655 v06655 v08067;v02080 v\
    03141;v04571 v06668 v06675 v08078;v00547;v02101 v03212;v04578 v06703 v06703 v08101;v00647;v015\
    84 v03003;v02055 v03113;v05241 v08663 v08364 v10642;v00588;v01663 v03056;v02034 v03092;v05367 \
    v08712 v08438 v10705;v02071 v03129;v05374 v08719 v08445 v10712;v00553;v01505 v02883;v02092 v03\
    200"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01775/m6824 v03464/m6857;v01759/m6824 v03307/m6857;v0\
      1819/m6826 v03422/m6856;v01791/m6825 v03372/m6858;v03393/m6831 v03730/m6859;v03335/m683\
      2 v03702/m6861;v03443/m6832 v03730/m6863;v03286/m6832 v03665/m6861;v03409/m6833 v03686/m\
      6860;v03356/m6832 v03665/m6862;v00641/m6485;v02060/m6812 v03121/m6839;v04566/m6874 v0666\
      2/m6880 v06662/m6885 v08073/m6891;v00582/m6486;v02043/m6813 v03104/m6840;v04560/m6875 v0\
      6655/m6881 v06655/m6886 v08067/m6892;v02080/m6813 v03141/m6840;v04571/m6875 v06668/m688\
      1 v06675/m6886 v08078/m6892;v00547/m6486;v02101/m6813 v03212/m6840;v04578/m6875 v06703/m\
      6881 v06703/m6886 v08101/m6892;v00647/m6486;v01584/m6816 v03003/m6846;v02055/m6813 v0311\
      3/m6840;v05241/m6877 v08663/m6883 v08364/m6888 v10642/m6896;v00588/m6486;v01663/m6816 v0\
      3056/m6847;v02034/m6813 v03092/m6840;v05367/m6877 v08712/m6883 v08438/m6888 v10705/m6896\
      \x3bv02071/m6813 v03129/m6840;v05374/m6877 v08719/m6883 v08445/m6888 v10712/m6896;v00553\
      /m6486;v01505/m6816 v02883/m6847;v02092/m6813 v03200/m6840"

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

end EN.Certificate.ReplayGluingRows.Block028.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block028 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block028



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block028.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block028.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row057From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row058From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row059From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row060From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row061From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row062From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row063From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row064From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row065From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row066From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row067From000,
  EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row068From000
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
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row000From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row001From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row002From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row003From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row004From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row005From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row006From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows000From000.Row007From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row008From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row009From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row010From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row011From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row012From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row013From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row014From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows008From000.Row015From000OK

theorem cellsSlice1 : ∀ k : Fin (indexSliceWidth 69 (1 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (1 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row016From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row017From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row018From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row019From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row020From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row021From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row022From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows016From000.Row023From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row024From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row025From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row026From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row027From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row028From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row029From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row030From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows024From000.Row031From000OK

theorem cellsSlice2 : ∀ k : Fin (indexSliceWidth 69 (2 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (2 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row032From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row033From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row034From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row035From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row036From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row037From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row038From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows032From000.Row039From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row040From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row041From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row042From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row043From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row044From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row045From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row046From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows040From000.Row047From000OK

theorem cellsSlice3 : ∀ k : Fin (indexSliceWidth 69 (3 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (3 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row048From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row049From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row050From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row051From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row052From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row053From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row054From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows048From000.Row055From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row056From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row057From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row058From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row059From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row060From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row061From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row062From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows056From000.Row063From000OK

theorem cellsSlice4 : ∀ k : Fin (indexSliceWidth 69 (4 : Fin ((69 + 15) / 16))),
    cellsAtRow (indexFromSlice (4 : Fin ((69 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row064From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row065From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row066From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row067From000OK
  · exact EN.Certificate.ReplayGluingRows.Block028.Rows064From000.Row068From000OK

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
    EN.Certificate.ReplaySquareRows.Block028.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block028.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block028.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block028.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block028
end
end
