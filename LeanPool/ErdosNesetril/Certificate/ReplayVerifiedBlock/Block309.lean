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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P004
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P024
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block306Matrix

/-! Check gluing witnesses and assemble the verified table for block 309. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock309.B0000 -/
section
/- ENReplay.Batches.GluingBlock309.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows000From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00031;v00057;v00040;v00130;v00063;v00153;v00153;v00034;v00177;v00058;v00206;v00206;v0029\
      5;v00354;v00320;v00389;v00031;v00057;v00032;v00236;v00060;v00201;v00259;v00412;v00349;v0\
      0349;v00436;v00486;v00503;v00503;v00519;v00598;v00624;v00563;v00647;v00665;v00031;v00057"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00031/m0;v00057/m1;v00040/m0;v00130/m2;v00063/m1;v00153/m4;v00153/m5;v00034/m0;v00177/m8;v000\
    58/m1;v00206/m8;v00206/m9;v00295/m10;v00354/m10;v00320/m11;v00389/m10;v00031/m0;v00057/m1;v000\
    32/m0;v00236/m12;v00060/m0;v00201/m12;v00259/m13;v00412/m14;v00349/m14;v00349/m15;v00436/m14;v\
    00486/m19;v00503/m17;v00503/m21;v00519/m22;v00598/m23;v00624/m24;v00563/m23;v00647/m25;v00665/\
    m26;v00031/m0;v00057/m1"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 000 from column 000. -/
def Row000From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 38) : Prop := Row000From000Test j = true

theorem Row000From000Tail : ∀ j : Fin 38, Row000From000Claim j := by
  exact RowCheck000325.sound (fun j : Fin 38 => Row000From000Test j) (by checked_rfl)

theorem Row000From000Check : ∀ j : Fin 38, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 38) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v00028;v00063;v00153;v00038;v00127;v00151;v00058;v00206;v00029;v00241;v00266;v00354;v00414;v0\
    0351;v00438;v00057;v00028;v00060;v00201;v00032;v00170;v00193;v00349;v00290;v00318;v00384;v0050\
    3;v00482;v00521;v00496;v00624;v00596;v00561;v00667;v00645;v00057;v00028"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00028/m1;v00063/m1;v00153/m4;v00038/m1;v00127/m6;v00151/m7;v00058/m1;v00206/m8;v00029/m\
      1;v00241/m8;v00266/m8;v00354/m10;v00414/m11;v00351/m11;v00438/m11;v00057/m1;v00028/m1;v0\
      0060/m0;v00201/m12;v00032/m1;v00170/m13;v00193/m13;v00349/m14;v00290/m14;v00318/m14;v003\
      84/m14;v00503/m17;v00482/m20;v00521/m20;v00496/m22;v00624/m24;v00596/m24;v00561/m24;v006\
      67/m25;v00645/m26;v00057/m1;v00028/m1"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 001 from column 000. -/
def Row001From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 38) : Prop := Row001From000Test j = true

theorem Row001From000Tail : ∀ j : Fin 37, Row001From000Claim (indexAfter (n := 38) 1 j) := by
  exact RowCheck000325.sound (fun j : Fin 37 => Row001From000Test (indexAfter (n := 38) 1 j))
    (by checked_rfl)

theorem Row001From000Check : ∀ j : Fin 38, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 38) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows000From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00045;v00135;v00067;v00159;v00159;v00042;v00179;v00064;v00213;v00209;v00302;v00361;v00326;v\
    00396;v00040;v00063;v00041;v00246;v00065;v00211;v00264;v00419;v00359;v00359;v00443;v00488;v005\
    10;v00504;v00520;v00607;v00631;v00572;v00652;v00671;v00040;v00063"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00045/m0;v00135/m2;v00067/m1;v00159/m4;v00159/m5;v00042/m0;v00179/m9;v00064/m1;v00213/m8;v0\
    0209/m9;v00302/m10;v00361/m10;v00326/m11;v00396/m10;v00040/m0;v00063/m1;v00041/m0;v00246/m12;v\
    00065/m0;v00211/m12;v00264/m13;v00419/m14;v00359/m14;v00359/m15;v00443/m14;v00488/m19;v00510/m\
    17;v00504/m21;v00520/m22;v00607/m23;v00631/m24;v00572/m23;v00652/m25;v00671/m26;v00040/m0;v000\
    63/m1"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 002 from column 000. -/
def Row002From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 38) : Prop := Row002From000Test j = true

theorem Row002From000Tail : ∀ j : Fin 36, Row002From000Claim (indexAfter (n := 38) 2 j) := by
  exact RowCheck000325.sound (fun j : Fin 36 => Row002From000Test (indexAfter (n := 38) 2 j))
    (by checked_rfl)

theorem Row002From000Check : ∀ j : Fin 38, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 38) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v00735 v00954;v00159;v00747 v00966;v00747 v00921;v00132;v00763 v01290;v00155;v00784 v01327;\
    v00800 v01348;v00890 v01538;v00923 v01575;v00902 v01480;v00939 v01596;v00130;v00153;v00131;v00\
    819 v01384;v00156;v00782 v01325;v00856 v01404;v00954 v01632;v00921 v01573;v00921 v01495;v0098\
    2 v01652;v01290 v01707;v01306 v01723;v01348 v01735;v01369 v01747;v01538 v01788;v01554 v01804;v\
    01480 v01772;v01596 v01816;v01617 v01828;v00130;v00153"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00735/m27 v00954/m59;v00159/m4;v00747/m30 v00966/m61;v00747/m32 v00921/m60;v00132/m2;\
      v00763/m43 v01290/m63;v00155/m4;v00784/m43 v01327/m63;v00800/m43 v01348/m63;v00890/m45 v\
      01538/m65;v00923/m45 v01575/m65;v00902/m47 v01480/m65;v00939/m45 v01596/m65;v00130/m2;v0\
      0153/m4;v00131/m3;v00819/m49 v01384/m67;v00156/m2;v00782/m49 v01325/m67;v00856/m49 v0140\
      4/m67;v00954/m51 v01632/m69;v00921/m51 v01573/m69;v00921/m52 v01495/m69;v00982/m51 v0165\
      2/m69;v01290/m55 v01707/m71;v01306/m56 v01723/m73;v01348/m55 v01735/m1647;v01369/m55 v01\
      747/m1649;v01538/m57 v01788/m76;v01554/m58 v01804/m78;v01480/m57 v01772/m76;v01596/m57 v\
      01816/m10276;v01617/m57 v01828/m10278;v00130/m2;v00153/m4"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 003 from column 000. -/
def Row003From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 38) : Prop := Row003From000Test j = true

theorem Row003From000Tail : ∀ j : Fin 35, Row003From000Claim (indexAfter (n := 38) 3 j) := by
  exact RowCheck000325.sound (fun j : Fin 35 => Row003From000Test (indexAfter (n := 38) 3 j))
    (by checked_rfl)

theorem Row003From000Check : ∀ j : Fin 38, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 38) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows000From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00044;v00134;v00158;v00064;v00213;v00039;v00248;v00268;v00361;v00420;v00360;v00444;v\
      00063;v00038;v00065;v00211;v00041;v00175;v00198;v00359;v00300;v00325;v00394;v00510;v0048\
      4;v00523;v00497;v00631;v00606;v00571;v00672;v00651;v00063;v00038"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00044/m1;v00134/m6;v00158/m7;v00064/m1;v00213/m8;v00039/m1;v00248/m8;v00268/m9;v0036\
      1/m10;v00420/m11;v00360/m11;v00444/m11;v00063/m1;v00038/m1;v00065/m0;v00211/m12;v00041/m\
      1;v00175/m13;v00198/m13;v00359/m14;v00300/m14;v00325/m14;v00394/m14;v00510/m17;v00484/m2\
      0;v00523/m20;v00497/m22;v00631/m24;v00606/m24;v00571/m24;v00672/m25;v00651/m26;v00063/m1\
      \x3bv00038/m1"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 004 from column 000. -/
def Row004From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 38) : Prop := Row004From000Test j = true

theorem Row004From000Tail : ∀ j : Fin 34, Row004From000Claim (indexAfter (n := 38) 4 j) := by
  exact RowCheck000325.sound (fun j : Fin 34 => Row004From000Test (indexAfter (n := 38) 4 j))
    (by checked_rfl)

theorem Row004From000Check : ∀ j : Fin 38, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 38) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v00734 v00953;v00746 v00920;v00155;v00784 v01327;v00128;v00821 v01385;v00858 v01406;v0092\
    3 v01575;v00955 v01633;v00922 v01496;v00983 v01654;v00153;v00127;v00156;v00782 v01325;v00131;v\
    00761 v01288;v00798 v01346;v00921 v01573;v00888 v01536;v00901 v01478;v00937 v01594;v01306 v017\
    23;v01289 v01706;v01368 v01748;v01347 v01734;v01554 v01804;v01537 v01787;v01479 v01771;v01616 \
    v01829;v01595 v01815;v00153;v00127"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00734/m36 v00953/m61;v00746/m38 v00920/m62;v00155/m4;v00784/m43 v01327/m63;v00128/m6;v00\
    821/m43 v01385/m64;v00858/m43 v01406/m63;v00923/m45 v01575/m65;v00955/m47 v01633/m66;v00922/m4\
    7 v01496/m66;v00983/m47 v01654/m65;v00153/m4;v00127/m6;v00156/m2;v00782/m49 v01325/m67;v00131/\
    m6;v00761/m50 v01288/m67;v00798/m50 v01346/m67;v00921/m51 v01573/m69;v00888/m53 v01536/m69;v00\
    901/m53 v01478/m69;v00937/m53 v01594/m69;v01306/m56 v01723/m73;v01289/m56 v01706/m2031;v01368/\
    m56 v01748/m1647;v01347/m56 v01734/m1650;v01554/m58 v01804/m78;v01537/m58 v01787/m10275;v01479\
    /m58 v01771/m10275;v01616/m58 v01829/m10276;v01595/m58 v01815/m10279;v00153/m4;v00127/m6"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 005 from column 000. -/
def Row005From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 38) : Prop := Row005From000Test j = true

theorem Row005From000Tail : ∀ j : Fin 33, Row005From000Claim (indexAfter (n := 38) 5 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row005From000Test (indexAfter (n := 38) 5 j))
    (by checked_rfl)

theorem Row005From000Check : ∀ j : Fin 38, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 38) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows000From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00746 v00901;v00155;v00784 v01306;v00152;v00837 v01326;v00858 v01368;v00923 v01554;v009\
    67 v01574;v00922 v01479;v00983 v01616;v00153;v00151;v00154;v00835 v01325;v00154;v00781 v01305;\
    v00855 v01367;v00966 v01573;v00920 v01553;v00920 v01478;v00981 v01615;v01327 v01723;v01326 v01\
    722;v01406 v01748;v01405 v01746;v01575 v01804;v01574 v01803;v01496 v01771;v01654 v01829;v0165\
    3 v01827;v00153;v00151"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00746/m39 v00901/m61;v00155/m5;v00784/m44 v01306/m64;v00152/m7;v00837/m43 v01326/m64;v0\
    0858/m44 v01368/m64;v00923/m46 v01554/m66;v00967/m47 v01574/m66;v00922/m48 v01479/m66;v00983/m\
    48 v01616/m66;v00153/m5;v00151/m7;v00154/m5;v00835/m50 v01325/m68;v00154/m7;v00781/m50 v01305/\
    m67;v00855/m50 v01367/m68;v00966/m53 v01573/m70;v00920/m53 v01553/m69;v00920/m54 v01478/m70;v0\
    0981/m53 v01615/m70;v01327/m55 v01723/m74;v01326/m56 v01722/m75;v01406/m55 v01748/m1648;v01405\
    /m56 v01746/m1650;v01575/m57 v01804/m79;v01574/m58 v01803/m80;v01496/m58 v01771/m80;v01654/m5\
    7 v01829/m10277;v01653/m58 v01827/m10279;v00153/m5;v00151/m7"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 006 from column 000. -/
def Row006From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 38) : Prop := Row006From000Test j = true

theorem Row006From000Tail : ∀ j : Fin 32, Row006From000Claim (indexAfter (n := 38) 6 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row006From000Test (indexAfter (n := 38) 6 j))
    (by checked_rfl)

theorem Row006From000Check : ∀ j : Fin 38, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 38) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v00036;v00179;v00059;v00209;v00213;v00298;v00357;v00322;v00392;v00034;v00058;v0003\
      5;v00237;v00061;v00202;v00261;v00413;v00350;v00350;v00437;v00488;v00504;v00510;v00520;v0\
      0600;v00625;v00565;v00649;v00666;v00034;v00058"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00036/m0;v00179/m8;v00059/m1;v00209/m8;v00213/m9;v00298/m10;v00357/m10;v00322/m11;v003\
    92/m10;v00034/m0;v00058/m1;v00035/m0;v00237/m12;v00061/m1;v00202/m12;v00261/m13;v00413/m14;v00\
    350/m14;v00350/m15;v00437/m14;v00488/m16;v00504/m17;v00510/m21;v00520/m18;v00600/m23;v00625/m2\
    4;v00565/m23;v00649/m25;v00666/m26;v00034/m0;v00058/m1"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 007 from column 000. -/
def Row007From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 38) : Prop := Row007From000Test j = true

theorem Row007From000Tail : ∀ j : Fin 31, Row007From000Claim (indexAfter (n := 38) 7 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row007From000Test (indexAfter (n := 38) 7 j))
    (by checked_rfl)

theorem Row007From000Check : ∀ j : Fin 38, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 38) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows008From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00763 v01846;v00209;v00800 v01862;v00784 v01883;v01119 v02047;v01160 v02084;v01139 v0\
    2063;v01139 v02105;v00177;v00206;v00178;v01015 v02525;v00207;v01049 v02536;v01070 v02549;v0184\
    6 v02637;v01883 v02658;v01883 v02582;v01899 v02692;v01290 v02637;v01348 v02713;v01306 v02582;v\
    01369 v02672;v02047 v03029;v02126 v03047;v02105 v02874;v02063 v02874;v02147 v02971;v00177;v002\
    06"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00763/m122 v01846/m155;v00209/m8;v00800/m122 v01862/m155;v00784/m123 v01883/m156;v011\
    19/m126 v02047/m159;v01160/m126 v02084/m159;v01139/m126 v02063/m160;v01139/m127 v02105/m159;v0\
    0177/m8;v00206/m8;v00178/m8;v01015/m130 v02525/m166;v00207/m8;v01049/m131 v02536/m167;v01070/m\
    130 v02549/m1671;v01846/m134 v02637/m175;v01883/m134 v02658/m175;v01883/m135 v02582/m175;v0189\
    9/m134 v02692/m175;v01290/m143 v02637/m180;v01348/m143 v02713/m180;v01306/m144 v02582/m180;v01\
    369/m143 v02672/m179;v02047/m147 v03029/m184;v02126/m147 v03047/m184;v02105/m147 v02874/m184;v\
    02063/m148 v02874/m185;v02147/m147 v02971/m185;v00177/m8;v00206/m8"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 008 from column 000. -/
def Row008From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 38) : Prop := Row008From000Test j = true

theorem Row008From000Tail : ∀ j : Fin 30, Row008From000Claim (indexAfter (n := 38) 8 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row008From000Test (indexAfter (n := 38) 8 j))
    (by checked_rfl)

theorem Row008From000Check : ∀ j : Fin 38, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 38) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v00030;v00244;v00268;v00357;v00416;v00353;v00440;v00058;v00029;v00061;v00202;v00033;v\
    00172;v00195;v00350;v00291;v00319;v00385;v00504;v00485;v00523;v00500;v00625;v00597;v00562;v006\
    69;v00646;v00058;v00029"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00030/m1;v00244/m8;v00268/m8;v00357/m10;v00416/m11;v00353/m11;v00440/m11;v00058\
      /m1;v00029/m1;v00061/m1;v00202/m12;v00033/m1;v00172/m13;v00195/m13;v00350/m14;v00291/m14\
      \x3bv00319/m14;v00385/m14;v00504/m17;v00485/m20;v00523/m236;v00500/m22;v00625/m24;v00597\
      /m24;v00562/m24;v00669/m25;v00646/m26;v00058/m1;v00029/m1"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 009 from column 000. -/
def Row009From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 38) : Prop := Row009From000Test j = true

theorem Row009From000Tail : ∀ j : Fin 29, Row009From000Claim (indexAfter (n := 38) 9 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row009From000Test (indexAfter (n := 38) 9 j))
    (by checked_rfl)

theorem Row009From000Check : ∀ j : Fin 38, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 38) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows008From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00874 v01915;v00858 v01936;v01160 v02084;v01257 v02163;v01202 v02083;v01236 v02179;\
    v00206;v00241;v00207;v01049 v02536;v00242;v01010 v02520;v01031 v02532;v01883 v02658;v01973 v02\
    734;v01989 v02603;v02010 v02748;v01348 v02713;v01427 v02782;v01368 v02617;v01443 v02709;v0212\
    6 v03047;v02258 v03068;v02237 v02895;v02146 v02916;v02274 v03013;v00206;v00241"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00874/m122 v01915/m155;v00858/m123 v01936/m156;v01160/m126 v02084/m159;v01257/m126 \
    v02163/m160;v01202/m126 v02083/m160;v01236/m127 v02179/m160;v00206/m8;v00241/m8;v00207/m8;v010\
    49/m131 v02536/m167;v00242/m8;v01010/m131 v02520/m170;v01031/m131 v02532/m170;v01883/m134 v026\
    58/m175;v01973/m134 v02734/m175;v01989/m134 v02603/m175;v02010/m134 v02748/m176;v01348/m143 v0\
    2713/m180;v01427/m143 v02782/m179;v01368/m144 v02617/m179;v01443/m144 v02709/m179;v02126/m147 \
    v03047/m184;v02258/m147 v03068/m184;v02237/m147 v02895/m184;v02146/m148 v02916/m185;v02274/m14\
    8 v03013/m185;v00206/m8;v00241/m8"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 010 from column 000. -/
def Row010From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 38) : Prop := Row010From000Test j = true

theorem Row010From000Tail : ∀ j : Fin 28, Row010From000Claim (indexAfter (n := 38) 10 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row010From000Test (indexAfter (n := 38) 10 j))
    (by checked_rfl)

theorem Row010From000Check : ∀ j : Fin 38, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 38) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v00837 v01989;v01160 v02126;v01271 v02200;v01236 v02146;v01202 v02237;v00206;v\
      00266;v00208;v01036 v02536;v00267;v01065 v02545;v01104 v02547;v01862 v02713;v01936 v0276\
      8;v01936 v02617;v01952 v02764;v01327 v02658;v01406 v02768;v01326 v02603;v01405 v02688;v0\
      2084 v03047;v02200 v03084;v02179 v02916;v02083 v02895;v02199 v02992;v00206;v00266"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00837/m122 v01989/m155;v01160/m127 v02126/m159;v01271/m126 v02200/m159;v01236/m12\
    6 v02146/m160;v01202/m127 v02237/m159;v00206/m9;v00266/m8;v00208/m9;v01036/m130 v02536/m171;v0\
    0267/m8;v01065/m131 v02545/m168;v01104/m131 v02547/m172;v01862/m134 v02713/m175;v01936/m134 v0\
    2768/m175;v01936/m135 v02617/m176;v01952/m134 v02764/m176;v01327/m143 v02658/m180;v01406/m143 \
    v02768/m180;v01326/m144 v02603/m180;v01405/m144 v02688/m179;v02084/m147 v03047/m185;v02200/m14\
    7 v03084/m184;v02179/m148 v02916/m184;v02083/m148 v02895/m185;v02199/m148 v02992/m185;v00206/m\
    9;v00266/m8"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 011 from column 000. -/
def Row011From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 38) : Prop := Row011From000Test j = true

theorem Row011From000Tail : ∀ j : Fin 27, Row011From000Claim (indexAfter (n := 38) 11 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row011From000Test (indexAfter (n := 38) 11 j))
    (by checked_rfl)

theorem Row011From000Check : ∀ j : Fin 38, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 38) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock309.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows008From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01460 v02290;v01497 v02322;v01481 v02306;v01518 v02343;v00295;v00354;v00296;v0196\
    7 v02733;v00355;v01877 v02657;v01930 v02767;v02434 v02941;v02447 v02955;v02447 v02836;v02491 v\
    02996;v02564 v03107;v02584 v03144;v02584 v03160;v02619 v03194;v02804 v03353;v02838 v03390;v028\
    17 v03304;v02880 v03406;v02922 v03440;v00295;v00354"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01460/m128 v02290/m161;v01497/m128 v02322/m161;v01481/m129 v02306/m164;v01518/m12\
    9 v02343/m162;v00295/m10;v00354/m10;v00296/m10;v01967/m132 v02733/m173;v00355/m10;v01877/m132 \
    v02657/m173;v01930/m132 v02767/m173;v02434/m136 v02941/m177;v02447/m138 v02955/m178;v02447/m13\
    9 v02836/m177;v02491/m136 v02996/m177;v02564/m145 v03107/m181;v02584/m145 v03144/m181;v02584/m\
    146 v03160/m183;v02619/m145 v03194/m181;v02804/m149 v03353/m186;v02838/m149 v03390/m186;v02817\
    /m150 v03304/m186;v02880/m149 v03406/m188;v02922/m149 v03440/m186;v00295/m10;v00354/m10"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 38) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 26, Row012From000Claim (indexAfter (n := 38) 12 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row012From000Test (indexAfter (n := 38) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 38, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 38) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v01634 v02370;v01576 v02321;v01655 v02386;v00354;v00414;v00355;v01877 v02657;v004\
    15;v01841 v02636;v01857 v02712;v02447 v02955;v02433 v02940;v02459 v02857;v02474 v03016;v02584 \
    v03144;v02639 v03231;v02674 v03189;v02715 v03243;v02838 v03390;v02943 v03477;v02858 v03320;v02\
    977 v03435;v03019 v03489;v00354;v00414"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01634/m128 v02370/m165;v01576/m129 v02321/m165;v01655/m129 v02386/m164;v00354/m1\
    0;v00414/m11;v00355/m10;v01877/m132 v02657/m173;v00415/m11;v01841/m133 v02636/m173;v01857/m13\
    3 v02712/m173;v02447/m138 v02955/m178;v02433/m140 v02940/m178;v02459/m140 v02857/m177;v02474/m\
    140 v03016/m178;v02584/m145 v03144/m181;v02639/m145 v03231/m182;v02674/m145 v03189/m183;v02715\
    /m145 v03243/m2062;v02838/m149 v03390/m186;v02943/m149 v03477/m187;v02858/m150 v03320/m187;v02\
    977/m149 v03435/m188;v03019/m149 v03489/m10280;v00354/m10;v00414/m11"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 38) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 25, Row013From000Claim (indexAfter (n := 38) 13 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row013From000Test (indexAfter (n := 38) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 38, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 38) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows008From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01555 v02305;v01618 v02358;v00320;v00351;v00321;v01984 v02602;v00352;v01876 v02\
    581;v01929 v02615;v02458 v02856;v02446 v02835;v02446 v02816;v02489 v02919;v02605 v03123;v0266\
    0 v03143;v02694 v03173;v02770 v03193;v02859 v03369;v02956 v03389;v02837 v03303;v02976 v03419;v\
    02997 v03439;v00320;v00351"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01555/m128 v02305/m165;v01618/m128 v02358/m773;v00320/m11;v00351/m11;v0032\
      1/m11;v01984/m133 v02602/m173;v00352/m11;v01876/m133 v02581/m173;v01929/m133 v02615/m174\
      \x3bv02458/m141 v02856/m178;v02446/m141 v02835/m178;v02446/m142 v02816/m178;v02489/m141 \
      v02919/m178;v02605/m145 v03123/m182;v02660/m145 v03143/m182;v02694/m146 v03173/m183;v027\
      70/m145 v03193/m182;v02859/m149 v03369/m187;v02956/m150 v03389/m187;v02837/m150 v03303/m\
      187;v02976/m150 v03419/m188;v02997/m150 v03439/m187;v00320/m11;v00351/m11"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 38) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 24, Row014From000Claim (indexAfter (n := 38) 14 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row014From000Test (indexAfter (n := 38) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 38, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 38) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v01692 v02418;v00389;v00438;v00390;v02004 v02746;v00439;v01894 v02691;v01947 v0\
    2762;v02475 v03017;v02490 v02995;v02490 v02920;v02511 v03086;v02605 v03215;v02694 v03259;v0266\
    0 v03210;v02770 v03255;v02901 v03461;v02998 v03505;v02921 v03332;v03053 v03456;v03087 v03501;v\
    00389;v00438"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01692/m128 v02418/m161;v00389/m10;v00438/m11;v00390/m10;v02004/m132 v02746/m17\
    4;v00439/m11;v01894/m133 v02691/m173;v01947/m133 v02762/m174;v02475/m136 v03017/m177;v02490/m1\
    40 v02995/m178;v02490/m1670 v02920/m177;v02511/m141 v03086/m178;v02605/m146 v03215/m181;v02694\
    /m145 v03259/m182;v02660/m146 v03210/m183;v02770/m146 v03255/m2062;v02901/m149 v03461/m186;v02\
    998/m149 v03505/m187;v02921/m150 v03332/m10280;v03053/m149 v03456/m188;v03087/m150 v03501/m102\
    80;v00389/m10;v00438/m11"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 38) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 23, Row015From000Claim (indexAfter (n := 38) 15 j) := by
  exact RowCheck000325.sound (fun j : Fin 23 => Row015From000Test (indexAfter (n := 38) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 38, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 38) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows016From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00031;v00057;v00032;v00236;v00060;v00201;v00259;v00412;v00349;v00349;v00436;v\
    00486;v00503;v00503;v00519;v00598;v00624;v00563;v00647;v00665;v00031;v00057"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00031/m0;v00057/m1;v00032/m0;v00236/m12;v00060/m0;v00201/m12;v00259/m13;v0041\
    2/m14;v00349/m14;v00349/m15;v00436/m14;v00486/m19;v00503/m17;v00503/m21;v00519/m22;v00598/m23;\
    v00624/m24;v00563/m23;v00647/m25;v00665/m26;v00031/m0;v00057/m1"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 38) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 22, Row016From000Claim (indexAfter (n := 38) 16 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row016From000Test (indexAfter (n := 38) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 38, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 38) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v00028;v00060;v00201;v00032;v00170;v00193;v00349;v00290;v00318;v00384;v00503;\
    v00482;v00521;v00496;v00624;v00596;v00561;v00667;v00645;v00057;v00028"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00028/m1;v00060/m0;v00201/m12;v00032/m1;v00170/m13;v00193/m13;v00349/m14;v00\
    290/m14;v00318/m14;v00384/m14;v00503/m17;v00482/m20;v00521/m20;v00496/m22;v00624/m24;v00596/m2\
    4;v00561/m24;v00667/m25;v00645/m26;v00057/m1;v00028/m1"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 38) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 21, Row017From000Claim (indexAfter (n := 38) 17 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row017From000Test (indexAfter (n := 38) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 38, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 38) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows016From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00033;v00242;v00061;v00207;v00267;v00415;v00355;v00352;v00439;v00487;v\
      00505;v00507;v00522;v00599;v00626;v00564;v00648;v00668;v00032;v00060"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00033/m0;v00242/m12;v00061/m0;v00207/m12;v00267/m12;v00415/m15;v00355/m14;v\
    00352/m15;v00439/m15;v00487/m16;v00505/m16;v00507/m21;v00522/m18;v00599/m23;v00626/m23;v00564/\
    m23;v00648/m25;v00668/m26;v00032/m0;v00060/m0"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 38) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 20, Row018From000Claim (indexAfter (n := 38) 18 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row018From000Test (indexAfter (n := 38) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 38, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 38) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v00869 v01913;v00207;v00795 v01860;v00852 v01933;v01254 v02161;v01157 v0208\
    1;v01199 v02081;v01229 v02177;v01422 v02778;v01343 v02704;v01439 v02704;v01363 v02613;v02251 v\
    03066;v02119 v03045;v02230 v02893;v02268 v03008;v02136 v02911;v00236;v00201"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00869/m253 v01913/m281;v00207/m12;v00795/m253 v01860/m281;v00852/m254 v019\
    33/m282;v01254/m255 v02161/m283;v01157/m255 v02081/m283;v01199/m255 v02081/m284;v01229/m256 v0\
    2177/m283;v01422/m259 v02778/m291;v01343/m259 v02704/m291;v01439/m260 v02704/m290;v01363/m260 \
    v02613/m291;v02251/m263 v03066/m295;v02119/m263 v03045/m295;v02230/m263 v02893/m295;v02268/m26\
    4 v03008/m296;v02136/m264 v02911/m296;v00236/m12;v00201/m12"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 38) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 19, Row019From000Claim (indexAfter (n := 38) 19 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row019From000Test (indexAfter (n := 38) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 38, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 38) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows016From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00035;v00178;v00208;v00355;v00296;v00321;v00390;v00505;v00487;v00522;v005\
    07;v00626;v00599;v00564;v00668;v00648;v00060;v00032"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00035/m1;v00178/m12;v00208/m13;v00355/m14;v00296/m14;v00321/m15;v00390/m1\
    4;v00505/m16;v00487/m17;v00522/m236;v00507/m22;v00626/m23;v00599/m24;v00564/m24;v00668/m25;v00\
    648/m26;v00060/m0;v00032/m1"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 38) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 18, Row020From000Claim (indexAfter (n := 38) 20 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row020From000Test (indexAfter (n := 38) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 38, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 38) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v00758 v01844;v00778 v01880;v01157 v02081;v01116 v02044;v01136 v0206\
      1;v01132 v02102;v01343 v02704;v01285 v02628;v01364 v02668;v01302 v02573;v02119 v03045;v0\
      2040 v03027;v02098 v02872;v02140 v02966;v02057 v02869;v00201;v00170"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v00758/m253 v01844/m281;v00778/m254 v01880/m282;v01157/m255 v02081/m\
      283;v01116/m256 v02044/m283;v01136/m255 v02061/m283;v01132/m256 v02102/m283;v01343/m259 \
      v02704/m291;v01285/m259 v02628/m291;v01364/m259 v02668/m291;v01302/m260 v02573/m291;v021\
      19/m263 v03045/m295;v02040/m263 v03027/m296;v02098/m263 v02872/m295;v02140/m263 v02966/m\
      296;v02057/m264 v02869/m296;v00201/m12;v00170/m13"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 38) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 17, Row021From000Claim (indexAfter (n := 38) 21 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row021From000Test (indexAfter (n := 38) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 38, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 38) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows016From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v00832 v01987;v01268 v02197;v01153 v02123;v01233 v02144;v01195 v02234;v0\
    1401 v02759;v01322 v02649;v01400 v02683;v01321 v02594;v02193 v03082;v02077 v03042;v02173 v0291\
    4;v02189 v02987;v02073 v02890;v00259;v00193"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v00832/m253 v01987/m281;v01268/m256 v02197/m283;v01153/m256 v02123/m283;\
    v01233/m255 v02144/m284;v01195/m256 v02234/m283;v01401/m259 v02759/m291;v01322/m259 v02649/m29\
    1;v01400/m260 v02683/m290;v01321/m260 v02594/m291;v02193/m263 v03082/m296;v02077/m263 v03042/m\
    296;v02173/m264 v02914/m295;v02189/m264 v02987/m296;v02073/m264 v02890/m296;v00259/m13;v00193/\
    m13"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 38) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 16, Row022From000Claim (indexAfter (n := 38) 22 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row022From000Test (indexAfter (n := 38) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 38, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 38) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v01632 v02369;v01495 v02320;v01573 v02320;v01652 v02384;v02637 v03230;v\
    02582 v03142;v02713 v03242;v02672 v03187;v02941 v03476;v02836 v03388;v02856 v03319;v03017 v034\
    88;v02975 v03433;v00412;v00349"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01632/m257 v02369/m285;v01495/m257 v02320/m285;v01573/m258 v02320\
      /m288;v01652/m258 v02384/m286;v02637/m261 v03230/m292;v02582/m261 v03142/m292;v02713/m26\
      1 v03242/m294;v02672/m262 v03187/m294;v02941/m265 v03476/m297;v02836/m265 v03388/m297;v0\
      2856/m266 v03319/m297;v03017/m265 v03488/m299;v02975/m265 v03433/m299;v00412/m14;v00349/\
      m14"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 38) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 15, Row023From000Claim (indexAfter (n := 38) 23 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row023From000Test (indexAfter (n := 38) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 38, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 38) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock309.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows024From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01458 v02288;v01478 v02304;v01515 v02340;v02582 v03142;v02562 v03105;\
    v02617 v03192;v02578 v03158;v02836 v03388;v02802 v03351;v02816 v03302;v02920 v03438;v02878 v03\
    404;v00349;v00290"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01458/m257 v02288/m285;v01478/m258 v02304/m286;v01515/m258 v02340/m28\
    6;v02582/m261 v03142/m292;v02562/m262 v03105/m292;v02617/m262 v03192/m292;v02578/m262 v03158/m\
    294;v02836/m265 v03388/m297;v02802/m265 v03351/m297;v02816/m266 v03302/m297;v02920/m265 v03438\
    /m297;v02878/m265 v03404/m299;v00349/m14;v00290/m14"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 38) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 14, Row024From000Claim (indexAfter (n := 38) 24 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row024From000Test (indexAfter (n := 38) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 38, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 38) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01553 v02304;v01615 v02357;v02658 v03142;v02603 v03122;v02768 v\
      03192;v02688 v03171;v02955 v03388;v02857 v03368;v02835 v03302;v02995 v03438;v02974 v0341\
      7;v00349;v00318"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01553/m257 v02304/m289;v01615/m257 v02357/m287;v02658/m261 v03142/m2\
    93;v02603/m261 v03122/m292;v02768/m261 v03192/m293;v02688/m262 v03171/m294;v02955/m266 v03388/\
    m298;v02857/m265 v03368/m297;v02835/m266 v03302/m298;v02995/m266 v03438/m298;v02974/m266 v0341\
    7/m299;v00349/m15;v00318/m14"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 38) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 13, Row025From000Claim (indexAfter (n := 38) 25 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row025From000Test (indexAfter (n := 38) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 38, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 38) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows024From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01690 v02416;v02692 v03258;v02599 v03213;v02764 v03254;v02654 v0320\
    8;v02996 v03504;v02899 v03459;v02919 v03331;v03086 v03500;v03051 v03454;v00436;v00384"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01690/m257 v02416/m285;v02692/m261 v03258/m292;v02599/m262 v03213/m\
    292;v02764/m262 v03254/m294;v02654/m262 v03208/m294;v02996/m265 v03504/m297;v02899/m265 v03459\
    /m297;v02919/m266 v03331/m299;v03086/m266 v03500/m299;v03051/m265 v03454/m299;v00436/m14;v0038\
    4/m14"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 38) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 12, Row026From000Claim (indexAfter (n := 38) 26 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row026From000Test (indexAfter (n := 38) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 38, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 38) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01707 v03230;v01735 v03242;v01723 v03142;v01747 v03187;v03107 v036\
    11;v03160 v03624;v03215 v03573;v03123 v03573;v03172 v03590;v00486;v00503"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01707/m357 v03230/m398;v01735/m359 v03242/m400;v01723/m361 v03142/\
    m399;v01747/m1741 v03187/m401;v03107/m365 v03611/m404;v03160/m366 v03624/m403;v03215/m365 v035\
    73/m402;v03123/m367 v03573/m404;v03172/m368 v03590/m405;v00486/m19;v00503/m17"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 38) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 11, Row027From000Claim (indexAfter (n := 38) 27 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row027From000Test (indexAfter (n := 38) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 38, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 38) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows024From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01703 v03226;v01748 v03192;v01719 v03137;v03160 v03624;v03102 v03\
    610;v03210 v03572;v03173 v03594;v03119 v03569;v00503;v00482"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01703/m359 v03226/m400;v01748/m360 v03192/m399;v01719/m1741 v0313\
    7/m401;v03160/m366 v03624/m403;v03102/m366 v03610/m405;v03210/m366 v03572/m403;v03173/m366 v03\
    594/m404;v03119/m368 v03569/m405;v00503/m17;v00482/m20"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 38) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 10, Row028From000Claim (indexAfter (n := 38) 28 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row028From000Test (indexAfter (n := 38) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 38, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 38) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01722 v03122;v01746 v03171;v03144 v03624;v03189 v03637;v03259 v0\
    3594;v03143 v03572;v03188 v03589;v00503;v00521"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01722/m363 v03122/m398;v01746/m364 v03171/m401;v03144/m365 v0362\
    4/m406;v03189/m366 v03637/m405;v03259/m367 v03594/m402;v03143/m367 v03572/m406;v03188/m368 v03\
    589/m407;v00503/m21;v00521/m20"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 38) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 9, Row029From000Claim (indexAfter (n := 38) 29 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row029From000Test (indexAfter (n := 38) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 38, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 38) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows024From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01718 v03118;v03194 v03636;v03139 v03621;v03255 v03593;v03193 v\
    03593;v03138 v03568;v00519;v00496"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01718/m364 v03118/m400;v03194/m365 v03636/m407;v03139/m366 v036\
    21/m407;v03255/m368 v03593/m403;v03193/m367 v03593/m406;v03138/m368 v03568/m407;v00519/m22;v00\
    496/m22"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 38) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 8, Row030From000Claim (indexAfter (n := 38) 30 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row030From000Test (indexAfter (n := 38) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 38, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 38) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03534 v03715;v03546 v03727;v03559 v03682;v03580 v03742;v03601 \
    v03754;v00598;v00624"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03534/m369 v03715/m408;v03546/m371 v03727/m410;v03559/m10281 v\
    03682/m409;v03580/m370 v03742/m10282;v03601/m370 v03754/m10283;v00598/m23;v00624/m24"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 38) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 7, Row031From000Claim (indexAfter (n := 38) 31 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row031From000Test (indexAfter (n := 38) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 38, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 38) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows032From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03533 v03714;v03558 v03681;v03600 v03755;v03579 v03741;v\
      00624;v00596"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03533/m371 v03714/m410;v03558/m10284 v03681/m411;v03600/m372 \
    v03755/m10282;v03579/m372 v03741/m10283;v00624/m24;v00596/m24"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 38) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 6, Row032From000Claim (indexAfter (n := 38) 32 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row032From000Test (indexAfter (n := 38) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 38, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 38) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03545 v03662;v03599 v03698;v03598 v03697;v00563;v00561"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03545/m10284 v03662/m410;v03599/m373 v03698/m10285;v03598/m3\
    74 v03697/m10286;v00563/m23;v00561/m24"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 38) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 5, Row033From000Claim (indexAfter (n := 38) 33 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row033From000Test (indexAfter (n := 38) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 38, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 38) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block309.Rows032From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03630 v03738;v03639 v03751;v00647;v00667"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03630/m369 v03738/m471;v03639/m10284 v03751/m472;v0064\
      7/m25;v00667/m25"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 034 from column 000. -/
def Row034From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 38) : Prop := Row034From000Test j = true

theorem Row034From000Tail : ∀ j : Fin 4, Row034From000Claim (indexAfter (n := 38) 34 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row034From000Test (indexAfter (n := 38) 34 j))
    (by checked_rfl)

theorem Row034From000Check : ∀ j : Fin 38, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 38) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03629 v03737;v00665;v00645"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03629/m371 v03737/m472;v00665/m26;v00645/m26"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 035 from column 000. -/
def Row035From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 38) : Prop := Row035From000Test j = true

theorem Row035From000Tail : ∀ j : Fin 3, Row035From000Claim (indexAfter (n := 38) 35 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row035From000Test (indexAfter (n := 38) 35 j))
    (by checked_rfl)

theorem Row035From000Check : ∀ j : Fin 38, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 38) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block309 -/
section
/- EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Batch036From000 -/
section
noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block309.Rows032From000

open EN.Certificate.ReplayGluingRows.Block309



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00031;v00057"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00031/m0;v00057/m1"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 38) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 2, Row036From000Claim (indexAfter (n := 38) 36 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row036From000Test (indexAfter (n := 38) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 38, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 38) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00028"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00028/m1"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 38) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 1, Row037From000Claim (indexAfter (n := 38) 37 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row037From000Test (indexAfter (n := 38) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 38, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 38) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block309.Rows032From000
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block309 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block309



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block309.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block309.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row037From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block309.Rows032From000.Row037From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block309.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block309.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block309.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block309.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block309
end
end
end
