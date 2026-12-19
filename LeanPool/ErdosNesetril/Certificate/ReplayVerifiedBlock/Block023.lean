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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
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
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P006
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P008
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block022Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock023.B0003

/-! Check gluing witnesses and assemble the verified table for block 023. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock023.B0000 -/
section
/- ENReplay.Batches.GluingBlock023.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows000From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v00904;v00969;v00017;v00162\
      \x3bv00997;v00048;v00184;v01018;v00181;v01039;v01052;v00273;v01162;v00332;v01183;v00308;\
      v01120;v00367;v01204;v01217;v01272;v01309;v01293;v01330"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v00904/m59;v00969/m59;v00017/m0;v00162/m9;v00997/m3771;v00048/m1;v00184/m8;v01\
      018/m3771;v00181/m9;v01039/m3771;v01052/m3771;v00273/m10;v01162/m3773;v00332/m10;v01183/\
      m3773;v00308/m10;v01120/m3773;v00367/m10;v01204/m3773;v01217/m3773;v01272/m151;v01309/m1\
      51;v01293/m151;v01330/m151"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 000 from column 000. -/
def Row000From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 58) : Prop := Row000From000Test j = true

theorem Row000From000Tail : ∀ j : Fin 58, Row000From000Claim j := by
  exact RowCheck000325.sound (fun j : Fin 58 => Row000From000Test j) (by checked_rfl)

theorem Row000From000Check : ∀ j : Fin 58, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 58) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v00012;v00056;v00137;v00027;v00113;v00137;v00048;v00180;v00013;v00215;v00250;v00328;v00398;v0\
    0328;v00422;v00048;v00180;v00017;v00161;v00180;v00328;v00269;v00304;v00363;v00489;v00470;v0051\
    3;v00489;v00610;v00575;v00540;v00658;v00634;v00904;v00969;v00048;v00184;v01018;v00013;v00219;v\
    01073;v00251;v01052;v01094;v00332;v01183;v00402;v01238;v00338;v01141;v00426;v01217;v01259;v013\
    09;v01372;v01309;v01388"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m1;v00\
    215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v00017/m1;v0\
    0161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v00470/m20;v00513/m\
    21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v00904/m61;v00969/m61;v00\
    048/m1;v00184/m8;v01018/m3771;v00013/m1;v00219/m8;v01073/m3771;v00251/m9;v01052/m3772;v01094/m\
    3771;v00332/m10;v01183/m3773;v00402/m10;v01238/m3773;v00338/m11;v01141/m3773;v00426/m10;v01217\
    /m3774;v01259/m3773;v01309/m151;v01372/m151;v01309/m152;v01388/m151"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 001 from column 000. -/
def Row001From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 58) : Prop := Row001From000Test j = true

theorem Row001From000Tail : ∀ j : Fin 57, Row001From000Claim (indexAfter (n := 58) 1 j) := by
  exact RowCheck000325.sound (fun j : Fin 57 => Row001From000Test (indexAfter (n := 58) 1 j))
    (by checked_rfl)

theorem Row001From000Check : ∀ j : Fin 58, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 58) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows000From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v00919;v00980;v00031;v00168;v01012;v00057;v00203;v01033;\
    v00191;v01046;v01067;v00292;v01177;v00351;v01198;v00320;v01135;v00386;v01211;v01232;v01287;v01\
    324;v01304;v01345"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/m8;v0\
    0190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;v00200/m12;\
    v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;v00490/m21;v00514\
    /m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v00919/m59;v00980/m59;v00031/m0;v0\
    0168/m9;v01012/m3771;v00057/m1;v00203/m8;v01033/m3771;v00191/m9;v01046/m3772;v01067/m3771;v002\
    92/m10;v01177/m3773;v00351/m10;v01198/m3773;v00320/m10;v01135/m3773;v00386/m10;v01211/m3774;v0\
    1232/m3773;v01287/m151;v01324/m151;v01304/m151;v01345/m151"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 002 from column 000. -/
def Row002From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 58) : Prop := Row002From000Test j = true

theorem Row002From000Tail : ∀ j : Fin 56, Row002From000Claim (indexAfter (n := 58) 2 j) := by
  exact RowCheck000325.sound (fun j : Fin 56 => Row002From000Test (indexAfter (n := 58) 2 j))
    (by checked_rfl)

theorem Row002From000Check : ∀ j : Fin 58, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 58) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v00726 v00941;v00150;v00737 v00957;v00737 v00904;v00119;v00749 v01272;v00141;v00765 v0\
      1309;v00786 v01330;v00876 v01520;v00904 v01557;v00892 v01462;v00925 v01578;v00114;v0080\
      2 v01372;v00141;v00765 v01309;v00839 v01388;v00941 v01620;v00904 v01557;v00904 v01483;v0\
      0969 v01636;v01272 v01694;v01293 v01710;v01330 v01726;v01351 v01738;v01520 v01775;v0154\
      1 v01791;v01462 v01759;v01578 v01807;v01599 v01819;v03843 v04138 v04161 v04652;v03864 v0\
      4191 v04191 v04678;v00119;v00753 v01282;v03897 v04209 v05409 v06256;v00141;v00771 v01319\
      \x3bv03903 v04222 v05421 v06263;v00790 v01340;v03910 v04229 v05442 v06284;v03916 v04238 \
      v05428 v06277;v00880 v01530;v03998 v04272 v05581 v06508;v00910 v01567;v04004 v04285 v055\
      88 v06515;v00896 v01472;v03973 v04259 v05504 v06417;v00929 v01588;v04011 v04292 v05602 v\
      06536;v04017 v04301 v05595 v06529;v04068 v04318 v05539 v06710;v04079 v04330 v05553 v0671\
      6;v04074 v04324 v05497 v06668;v04086 v04336 v05574 v06729"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00726/m27 v00941/m59;v00150/m2;v00737/m27 v00957/m59;v00737/m29 v00904/m60;v00119/m2;\
      v00749/m43 v01272/m63;v00141/m4;v00765/m43 v01309/m63;v00786/m43 v01330/m63;v00876/m45 v\
      01520/m65;v00904/m45 v01557/m65;v00892/m45 v01462/m65;v00925/m45 v01578/m65;v00114/m3;v0\
      0802/m49 v01372/m67;v00141/m2;v00765/m49 v01309/m67;v00839/m49 v01388/m67;v00941/m51 v01\
      620/m69;v00904/m51 v01557/m69;v00904/m52 v01483/m69;v00969/m51 v01636/m69;v01272/m55 v01\
      694/m71;v01293/m55 v01710/m71;v01330/m55 v01726/m71;v01351/m55 v01738/m71;v01520/m57 v01\
      775/m76;v01541/m57 v01791/m76;v01462/m57 v01759/m76;v01578/m57 v01807/m76;v01599/m57 v01\
      819/m76;v03843/m489 v04138/m3019 v04161/m3640 v04652/m3798;v03864/m489 v04191/m3638 v041\
      91/m3640 v04678/m3645;v00119/m2;v00753/m43 v01282/m63;v03897/m3775 v04209/m3783 v05409/m\
      3794 v06256/m3800;v00141/m4;v00771/m43 v01319/m63;v03903/m3775 v04222/m3783 v05421/m379\
      4 v06263/m3800;v00790/m43 v01340/m63;v03910/m3775 v04229/m3783 v05442/m3794 v06284/m3800\
      \x3bv03916/m3775 v04238/m3783 v05428/m3794 v06277/m3800;v00880/m45 v01530/m65;v03998/m37\
      77 v04272/m3786 v05581/m3796 v06508/m3801;v00910/m45 v01567/m65;v04004/m3777 v04285/m378\
      6 v05588/m3796 v06515/m3801;v00896/m45 v01472/m65;v03973/m3777 v04259/m3786 v05504/m379\
      6 v06417/m3801;v00929/m45 v01588/m65;v04011/m3777 v04292/m3786 v05602/m3796 v06536/m3801\
      \x3bv04017/m3777 v04301/m3786 v05595/m3796 v06529/m3801;v04068/m3779 v04318/m3789 v05539\
      /m3797 v06710/m3802;v04079/m3779 v04330/m3789 v05553/m3797 v06716/m3802;v04074/m3779 v04\
      324/m3790 v05497/m3797 v06668/m3803;v04086/m3779 v04336/m3789 v05574/m3797 v06729/m3802"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 003 from column 000. -/
def Row003From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 58) : Prop := Row003From000Test j = true

theorem Row003From000Tail : ∀ j : Fin 55, Row003From000Claim (indexAfter (n := 58) 3 j) := by
  exact RowCheck000325.sound (fun j : Fin 55 => Row003From000Test (indexAfter (n := 58) 3 j))
    (by checked_rfl)

theorem Row003From000Check : ∀ j : Fin 58, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 58) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows000From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v00919;v00980;v00057;v00203;v01033;v00028;v00238;v0\
      1088;v00257;v01062;v01101;v00351;v01198;v00414;v01253;v00354;v01156;v00438;v01227;v01266\
      \x3bv01324;v01383;v01324;v01403"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v00919/m61;v00980/m61;v00057/\
      m1;v00203/m8;v01033/m3771;v00028/m1;v00238/m8;v01088/m3771;v00257/m9;v01062/m3772;v01101\
      /m3772;v00351/m10;v01198/m3773;v00414/m10;v01253/m3773;v00354/m11;v01156/m3773;v00438/m1\
      0;v01227/m3774;v01266/m3774;v01324/m151;v01383/m151;v01324/m152;v01403/m151"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 004 from column 000. -/
def Row004From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 58) : Prop := Row004From000Test j = true

theorem Row004From000Tail : ∀ j : Fin 54, Row004From000Claim (indexAfter (n := 58) 4 j) := by
  exact RowCheck000325.sound (fun j : Fin 54 => Row004From000Test (indexAfter (n := 58) 4 j))
    (by checked_rfl)

theorem Row004From000Check : ∀ j : Fin 58, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 58) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v00726 v00941;v00737 v00904;v00141;v00765 v01309;v00114;v00802 v01372;v00839 v01388;v0090\
    4 v01557;v00941 v01620;v00904 v01483;v00969 v01636;v00141;v00765 v01309;v00119;v00749 v01272;v\
    00786 v01330;v00904 v01557;v00876 v01520;v00892 v01462;v00925 v01578;v01293 v01710;v01272 v016\
    94;v01351 v01738;v01330 v01726;v01541 v01791;v01520 v01775;v01462 v01759;v01599 v01819;v01578 \
    v01807;v03843 v04138 v04161 v04652;v03864 v04191 v04191 v04678;v00141;v00771 v01319;v03903 v04\
    222 v05421 v06263;v00114;v00808 v01379;v03922 v04245 v05449 v06298;v00845 v01398;v03935 v0423\
    8 v05459 v06319;v03942 v04251 v05454 v06312;v00910 v01567;v04004 v04285 v05588 v06515;v00947 v\
    01627;v04023 v04308 v05616 v06550;v00914 v01490;v03979 v04266 v05511 v06424;v00975 v01646;v040\
    36 v04301 v05630 v06571;v04043 v04314 v05623 v06564;v04079 v04330 v05553 v06716;v04098 v04349 \
    v05616 v06741;v04079 v04330 v05511 v06675;v04109 v04354 v05637 v06754"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m6;v00\
    802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m65;v00904/m4\
    7 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;v00749/m49 v01272\
    /m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;v00892/m51 v01462/m69;v\
    00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;v01351/m56 v01738/m73;v01330/\
    m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;v01462/m58 v01759/m78;v01599/m58 v0\
    1819/m78;v01578/m58 v01807/m78;v03843/m491 v04138/m3020 v04161/m3641 v04652/m3799;v03864/m491 \
    v04191/m3639 v04191/m3641 v04678/m3646;v00141/m4;v00771/m43 v01319/m63;v03903/m3775 v04222/m37\
    83 v05421/m3794 v06263/m3800;v00114/m6;v00808/m43 v01379/m63;v03922/m3775 v04245/m3783 v05449/\
    m3795 v06298/m3800;v00845/m43 v01398/m63;v03935/m3775 v04238/m3785 v05459/m3795 v06319/m3800;v\
    03942/m3775 v04251/m3783 v05454/m3795 v06312/m3800;v00910/m45 v01567/m65;v04004/m3777 v04285/m\
    3786 v05588/m3796 v06515/m3801;v00947/m45 v01627/m65;v04023/m3777 v04308/m3786 v05616/m3796 v0\
    6550/m3801;v00914/m47 v01490/m65;v03979/m3777 v04266/m3786 v05511/m3796 v06424/m3801;v00975/m4\
    5 v01646/m65;v04036/m3777 v04301/m3788 v05630/m3796 v06571/m3801;v04043/m3777 v04314/m3786 v05\
    623/m3796 v06564/m3801;v04079/m3779 v04330/m3789 v05553/m3797 v06716/m3802;v04098/m3779 v04349\
    /m3789 v05616/m3797 v06741/m3802;v04079/m3781 v04330/m3792 v05511/m3797 v06675/m3803;v04109/m3\
    779 v04354/m3789 v05637/m3797 v06754/m3802"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 005 from column 000. -/
def Row005From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 58) : Prop := Row005From000Test j = true

theorem Row005From000Tail : ∀ j : Fin 53, Row005From000Claim (indexAfter (n := 58) 5 j) := by
  exact RowCheck000325.sound (fun j : Fin 53 => Row005From000Test (indexAfter (n := 58) 5 j))
    (by checked_rfl)

theorem Row005From000Check : ∀ j : Fin 58, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 58) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows000From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541\
      \x3bv00957 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;\
      v00839 v01351;v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v013\
      09 v01710;v01388 v01738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v\
      01819;v01636 v01819;v03843 v04132 v04156 v04647;v03864 v04174 v04174 v04664;v00141;v0077\
      1 v01300;v03903 v04216 v05416 v06214;v00138;v00827 v01319;v03929 v04222 v05421 v06221;v0\
      0845 v01361;v03935 v04234 v05435 v06242;v03942 v04238 v05428 v06235;v00910 v01548;v0400\
      4 v04279 v05546 v06466;v00961 v01567;v04030 v04285 v05553 v06473;v00914 v01472;v03979 v0\
      4259 v05497 v06410;v00975 v01609;v04036 v04297 v05567 v06494;v04043 v04301 v05560 v06487\
      \x3bv04079 v04324 v05546 v06668;v04104 v04330 v05588 v06675;v04079 v04324 v05504 v06662;\
      v04109 v04342 v05609 v06696"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m64;v0\
    0839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m66;v00969/m\
    46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67;v00839/m50 v0135\
    1/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/m70;v00969/m53 v01599/m70;\
    v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/m74;v01388/m56 v01738/m75;v01557\
    /m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/m79;v01636/m57 v01819/m79;v01636/m58 v\
    01819/m80;v03843/m619 v04132/m3019 v04156/m497 v04647/m3029;v03864/m619 v04174/m3019 v04174/m4\
    97 v04664/m3029;v00141/m5;v00771/m44 v01300/m63;v03903/m3776 v04216/m3783 v05416/m3795 v06214/\
    m3800;v00138/m7;v00827/m43 v01319/m64;v03929/m3775 v04222/m3784 v05421/m3795 v06221/m3800;v008\
    45/m44 v01361/m64;v03935/m3776 v04234/m3784 v05435/m3795 v06242/m3800;v03942/m3776 v04238/m378\
    4 v05428/m3795 v06235/m3800;v00910/m46 v01548/m65;v04004/m3778 v04279/m3786 v05546/m3796 v0646\
    6/m3801;v00961/m45 v01567/m66;v04030/m3777 v04285/m3787 v05553/m3796 v06473/m3801;v00914/m48 v\
    01472/m66;v03979/m3778 v04259/m3787 v05497/m3796 v06410/m3801;v00975/m46 v01609/m66;v04036/m37\
    78 v04297/m3787 v05567/m3796 v06494/m3801;v04043/m3778 v04301/m3787 v05560/m3796 v06487/m3801;\
    v04079/m3780 v04324/m3789 v05546/m3797 v06668/m3802;v04104/m3779 v04330/m3791 v05588/m3797 v06\
    675/m3802;v04079/m3782 v04324/m3793 v05504/m3797 v06662/m3802;v04109/m3780 v04342/m3791 v05609\
    /m3797 v06696/m3802"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 006 from column 000. -/
def Row006From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 58) : Prop := Row006From000Test j = true

theorem Row006From000Tail : ∀ j : Fin 52, Row006From000Claim (indexAfter (n := 58) 6 j) := by
  exact RowCheck000325.sound (fun j : Fin 52 => Row006From000Test (indexAfter (n := 58) 6 j))
    (by checked_rfl)

theorem Row006From000Check : ∀ j : Fin 58, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 58) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v00021;v00167;v00049;v00190;v00200;v00279;v00338;v00308;v00373;v00018;v00216;v0005\
      2;v00181;v00251;v00399;v00329;v00329;v00423;v00474;v00490;v00502;v00514;v00579;v00611;v0\
      0544;v00638;v00659;v00907;v00972;v00021;v00170;v01003;v00049;v00193;v01024;v00201;v01043\
      \x3bv01058;v00282;v01168;v00341;v01189;v00314;v01126;v00376;v01208;v01223;v01278;v01315;\
      v01296;v01336"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11;v003\
    73/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m14;v00329/m15;v\
    00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m24;v00544/m23;v00638/\
    m23;v00659/m26;v00907/m59;v00972/m59;v00021/m0;v00170/m8;v01003/m3771;v00049/m1;v00193/m8;v010\
    24/m3771;v00201/m9;v01043/m3771;v01058/m3771;v00282/m10;v01168/m3773;v00341/m10;v01189/m3773;v\
    00314/m10;v01126/m3773;v00376/m10;v01208/m3773;v01223/m3773;v01278/m151;v01315/m151;v01296/m15\
    2;v01336/m151"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 007 from column 000. -/
def Row007From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 58) : Prop := Row007From000Test j = true

theorem Row007From000Tail : ∀ j : Fin 51, Row007From000Claim (indexAfter (n := 58) 7 j) := by
  exact RowCheck000325.sound (fun j : Fin 51 => Row007From000Test (indexAfter (n := 58) 7 j))
    (by checked_rfl)

theorem Row007From000Check : ∀ j : Fin 58, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 58) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows008From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v011\
      20 v02049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v\
      02620;v01864 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v0256\
      5;v01351 v02662;v02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v0\
      4757 v05497 v05546 v06668;v04776 v05567 v05567 v06735;v00167;v00750 v01835;v04694 v0517\
      1 v07011 v08538;v00190;v00787 v01851;v04713 v05178 v07031 v08544;v00768 v01870;v04701 v0\
      5087 v07017 v08556;v04720 v05150 v07024 v08563;v01111 v02034;v04904 v05367 v08227 v08712\
      \x3bv01147 v02071;v04914 v05374 v08239 v08719;v01126 v02055;v04909 v05241 v08234 v08663;\
      v01126 v02092;v04909 v05283 v08246 v08733;v04921 v05346 v08260 v08740;v04990 v06207 v074\
      07 v09088;v05001 v06221 v07432 v09099;v04994 v06214 v07420 v09094;v04994 v06228 v07413 v\
      09111"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156;v011\
    07/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 v02086/m159;v0\
    0162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m130 v02539/m169;v018\
    32/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;v01885/m134 v02675/m175;v0\
    1272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v02565/m180;v01351/m143 v02662/m180;\
    v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m147 v02861/m184;v02049/m147 v02861/m18\
    5;v02128/m147 v02958/m185;v04757/m622 v05497/m3078 v05546/m629 v06668/m3088;v04776/m622 v05567\
    /m3078 v05567/m629 v06735/m3088;v00167/m8;v00750/m122 v01835/m155;v04694/m3805 v05171/m3817 v0\
    7011/m3828 v08538/m3841;v00190/m8;v00787/m122 v01851/m155;v04713/m3805 v05178/m3817 v07031/m38\
    28 v08544/m3841;v00768/m123 v01870/m156;v04701/m3805 v05087/m3817 v07017/m3829 v08556/m3842;v0\
    4720/m3805 v05150/m3817 v07024/m3829 v08563/m3842;v01111/m126 v02034/m159;v04904/m3808 v05367/\
    m3821 v08227/m3832 v08712/m3844;v01147/m126 v02071/m159;v04914/m3808 v05374/m3821 v08239/m383\
    2 v08719/m3844;v01126/m126 v02055/m159;v04909/m3808 v05241/m3821 v08234/m3832 v08663/m3844;v01\
    126/m127 v02092/m159;v04909/m3810 v05283/m3821 v08246/m3832 v08733/m3844;v04921/m3808 v05346/m\
    3821 v08260/m3832 v08740/m3844;v04990/m3815 v06207/m3825 v07407/m3836 v09088/m3847;v05001/m381\
    4 v06221/m3825 v07432/m3836 v09099/m3847;v04994/m3814 v06214/m3825 v07420/m3836 v09094/m3847;v\
    04994/m3815 v06228/m3825 v07413/m3837 v09111/m3848"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 008 from column 000. -/
def Row008From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 58) : Prop := Row008From000Test j = true

theorem Row008From000Tail : ∀ j : Fin 50, Row008From000Claim (indexAfter (n := 58) 8 j) := by
  exact RowCheck000325.sound (fun j : Fin 50 => Row008From000Test (indexAfter (n := 58) 8 j))
    (by checked_rfl)

theorem Row008From000Check : ∀ j : Fin 58, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 58) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v00014;v00225;v00256;v00338;v00402;v00332;v00426;v00052;v00181;v00018;v00162;v00184;v\
    00329;v00270;v00305;v00364;v00490;v00471;v00514;v00495;v00611;v00576;v00541;v00659;v00635;v009\
    05;v00970;v00049;v00193;v01024;v00014;v00228;v01079;v00259;v01058;v01098;v00341;v01189;v00408;\
    v01244;v00341;v01147;v00432;v01223;v01263;v01315;v01375;v01312;v01394"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052\
      /m0;v00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m\
      14;v00490/m17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m\
      24;v00635/m24;v00905/m61;v00970/m61;v00049/m1;v00193/m8;v01024/m3771;v00014/m1;v00228/m8\
      \x3bv01079/m3771;v00259/m8;v01058/m3772;v01098/m3771;v00341/m10;v01189/m3773;v00408/m10;\
      v01244/m3773;v00341/m11;v01147/m3773;v00432/m10;v01223/m3774;v01263/m3773;v01315/m151;v0\
      1375/m152;v01312/m152;v01394/m151"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 009 from column 000. -/
def Row009From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 58) : Prop := Row009From000Test j = true

theorem Row009From000Tail : ∀ j : Fin 49, Row009From000Claim (indexAfter (n := 58) 9 j) := by
  exact RowCheck000325.sound (fun j : Fin 49 => Row009From000Test (indexAfter (n := 58) 9 j))
    (by checked_rfl)

theorem Row009From000Check : ∀ j : Fin 58, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 58) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows008From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v0\
      2165;v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717\
      \x3bv01975 v02586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;\
      v02107 v03034;v02239 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v04795 v05511 v055\
      88 v06675;v04828 v05630 v05630 v06760;v00190;v00787 v01851;v04713 v05178 v07031 v08544;v\
      00225;v00861 v01904;v04739 v05192 v07091 v08570;v00842 v01923;v04720 v05094 v07064 v0858\
      2;v04746 v05157 v07084 v08589;v01147 v02071;v04914 v05374 v08239 v08719;v01244 v02155;v0\
      4926 v05388 v08274 v08761;v01189 v02075;v04914 v05248 v08239 v08670;v01223 v02171;v0492\
      1 v05290 v08279 v08775;v04931 v05353 v08284 v08782;v05001 v06221 v07432 v09099;v05044 v0\
      6298 v07469 v09125;v05019 v06263 v07432 v09099;v05030 v06305 v07462 v09135"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/m126 \
    v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v02526/m167;\
    v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/m175;v01954/m134 \
    v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m143 v02696/m180;v01409/m14\
    3 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v02107/m147 v03034/m184;v02239/m\
    147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903/m185;v02260/m147 v03000/m185;v04795\
    /m622 v05511/m3078 v05588/m629 v06675/m3088;v04828/m622 v05630/m3078 v05630/m629 v06760/m3088;\
    v00190/m8;v00787/m122 v01851/m155;v04713/m3805 v05178/m3817 v07031/m3828 v08544/m3841;v00225/m\
    8;v00861/m122 v01904/m155;v04739/m3805 v05192/m3817 v07091/m3828 v08570/m3841;v00842/m123 v019\
    23/m156;v04720/m3806 v05094/m3817 v07064/m3829 v08582/m3842;v04746/m3805 v05157/m3817 v07084/m\
    3829 v08589/m3842;v01147/m126 v02071/m159;v04914/m3808 v05374/m3821 v08239/m3832 v08719/m3844;\
    v01244/m126 v02155/m159;v04926/m3808 v05388/m3821 v08274/m3832 v08761/m3844;v01189/m126 v02075\
    /m160;v04914/m3809 v05248/m3821 v08239/m3833 v08670/m3844;v01223/m127 v02171/m159;v04921/m381\
    2 v05290/m3821 v08279/m3832 v08775/m3844;v04931/m3809 v05353/m3821 v08284/m3833 v08782/m3844;v\
    05001/m3814 v06221/m3825 v07432/m3836 v09099/m3847;v05044/m3814 v06298/m3825 v07469/m3836 v091\
    25/m3847;v05019/m3814 v06263/m3825 v07432/m3838 v09099/m3849;v05030/m3815 v06305/m3825 v07462/\
    m3837 v09135/m3848"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 010 from column 000. -/
def Row010From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 58) : Prop := Row010From000Test j = true

theorem Row010From000Tail : ∀ j : Fin 48, Row010From000Claim (indexAfter (n := 58) 10 j) := by
  exact RowCheck000325.sound (fun j : Fin 48 => Row010From000Test (indexAfter (n := 58) 10 j))
    (by checked_rfl)

theorem Row010From000Check : ∀ j : Fin 58, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 58) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v00823 v01975;v01141 v02107;v01259 v02181;v01217 v02128;v01183 v02218;v00184;v0101\
    8 v02526;v00251;v01052 v02539;v01094 v02539;v01848 v02696;v01917 v02751;v01917 v02607;v01938 v\
    02751;v01309 v02641;v01388 v02751;v01309 v02586;v01388 v02675;v02065 v03034;v02181 v03076;v021\
    65 v02903;v02065 v02882;v02181 v02979;v04802 v05532 v05609 v06696;v04840 v05672 v05672 v06799;\
    v00200;v00766 v01867;v04706 v05185 v07017 v08556;v00256;v00840 v01920;v04732 v05199 v07064 v08\
    582;v00824 v01978;v04706 v05101 v07044 v08630;v04732 v05164 v07057 v08636;v01147 v02113;v0491\
    4 v05381 v08253 v08747;v01263 v02187;v04931 v05395 v08284 v08789;v01223 v02138;v04921 v05255 v\
    08260 v08698;v01189 v02224;v04914 v05297 v08301 v08852;v04931 v05360 v08320 v08873;v05001 v062\
    49 v07413 v09111;v05051 v06326 v07462 v09135;v05030 v06291 v07425 v09118;v05019 v06354 v07445 \
    v09167"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v04802/m622 v05532/m3078 v05\
    609/m629 v06696/m3088;v04840/m622 v05672/m3078 v05672/m629 v06799/m3088;v00200/m9;v00766/m122 \
    v01867/m155;v04706/m3805 v05185/m3817 v07017/m3828 v08556/m3841;v00256/m8;v00840/m122 v01920/m\
    155;v04732/m3805 v05199/m3817 v07064/m3828 v08582/m3841;v00824/m122 v01978/m155;v04706/m3806 v\
    05101/m3817 v07044/m3828 v08630/m3841;v04732/m3806 v05164/m3817 v07057/m3828 v08636/m3841;v011\
    47/m127 v02113/m159;v04914/m3810 v05381/m3821 v08253/m3832 v08747/m3844;v01263/m126 v02187/m15\
    9;v04931/m3808 v05395/m3821 v08284/m3832 v08789/m3844;v01223/m126 v02138/m160;v04921/m3809 v05\
    255/m3821 v08260/m3833 v08698/m3844;v01189/m127 v02224/m159;v04914/m3811 v05297/m3821 v08301/m\
    3832 v08852/m3844;v04931/m3812 v05360/m3821 v08320/m3832 v08873/m3844;v05001/m3815 v06249/m382\
    5 v07413/m3836 v09111/m3847;v05051/m3815 v06326/m3825 v07462/m3836 v09135/m3847;v05030/m3814 v\
    06291/m3825 v07425/m3838 v09118/m3849;v05019/m3815 v06354/m3825 v07445/m3836 v09167/m3847"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 011 from column 000. -/
def Row011From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 58) : Prop := Row011From000Test j = true

theorem Row011From000Tail : ∀ j : Fin 47, Row011From000Claim (indexAfter (n := 58) 11 j) := by
  exact RowCheck000325.sound (fun j : Fin 47 => Row011From000Test (indexAfter (n := 58) 11 j))
    (by checked_rfl)

theorem Row011From000Check : ∀ j : Fin 58, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 58) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock023.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows008From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v04858 v05698 v05747 v06868;v04880 v05766 v05766 v06935;v00279;v01108 \
    v02031;v05066 v05821 v08227 v08712;v00338;v01144 v02068;v05080 v05834 v08239 v08719;v01142 v02\
    110;v05087 v05841 v08253 v08747;v05094 v05850 v08267 v08754;v01449 v02279;v05262 v05905 v0839\
    2 v08970;v01486 v02311;v05276 v05918 v08398 v08976;v01468 v02298;v05220 v05888 v08350 v08921;v\
    01505 v02330;v05283 v05925 v08404 v08988;v05290 v05934 v08411 v08995;v05490 v06655 v08337 v092\
    17;v05511 v06675 v08357 v09230;v05497 v06668 v08344 v09224;v05518 v06682 v08371 v09258"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v04858/m3073 v05698/m3079 v05747/m3085 v06868/m308\
    9;v04880/m3072 v05766/m3079 v05766/m3084 v06935/m3089;v00279/m10;v01108/m125 v02031/m157;v0506\
    6/m3807 v05821/m3818 v08227/m3830 v08712/m3843;v00338/m10;v01144/m124 v02068/m157;v05080/m380\
    7 v05834/m3818 v08239/m3830 v08719/m3843;v01142/m125 v02110/m157;v05087/m3807 v05841/m3818 v08\
    253/m3830 v08747/m3843;v05094/m3807 v05850/m3818 v08267/m3830 v08754/m3843;v01449/m128 v02279/\
    m161;v05262/m3813 v05905/m3822 v08392/m3834 v08970/m3845;v01486/m128 v02311/m161;v05276/m3813 \
    v05918/m3822 v08398/m3834 v08976/m3845;v01468/m129 v02298/m162;v05220/m3813 v05888/m3822 v0835\
    0/m3835 v08921/m3846;v01505/m129 v02330/m162;v05283/m3813 v05925/m3822 v08404/m3835 v08988/m38\
    46;v05290/m3813 v05934/m3822 v08411/m3835 v08995/m3846;v05490/m3816 v06655/m3826 v08337/m3839 \
    v09217/m3850;v05511/m3816 v06675/m3826 v08357/m3839 v09230/m3850;v05497/m3816 v06668/m3826 v08\
    344/m3839 v09224/m3850;v05518/m3816 v06682/m3826 v08371/m3839 v09258/m3850"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 58) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 46, Row012From000Claim (indexAfter (n := 58) 12 j) := by
  exact RowCheck000325.sound (fun j : Fin 46 => Row012From000Test (indexAfter (n := 58) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 58, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 58) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v01620 v02361;v01557 v02308;v01636 v02372;v00329;v01864 v02641;v00399;v01832 v026\
    20;v01848 v02696;v02436 v02945;v02420 v02924;v02449 v02840;v02461 v03000;v02565 v03126;v02620 \
    v03218;v02662 v03176;v02696 v03234;v02819 v03372;v02924 v03464;v02840 v03307;v02958 v03422;v03\
    000 v03480;v04868 v05712 v05752 v06875;v04890 v05790 v05790 v06960;v00338;v01144 v02068;v0508\
    0 v05834 v08239 v08719;v00402;v01241 v02152;v05143 v05864 v08274 v08761;v01260 v02184;v05150 v\
    05850 v08284 v08789;v05157 v05870 v08291 v08796;v01486 v02311;v05276 v05918 v08398 v08976;v016\
    23 v02364;v05339 v05948 v08418 v09002;v01563 v02315;v05234 v05895 v08357 v08928;v01642 v02378;\
    v05346 v05934 v08424 v09014;v05353 v05954 v08431 v09021;v05511 v06675 v08357 v09230;v05616 v06\
    741 v08418 v09272;v05553 v06716 v08357 v09230;v05623 v06747 v08431 v09291"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v00329/m1\
    0;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m173;v02436/m1\
    38 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v03000/m178;v02565/\
    m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696/m145 v03234/m181;v0281\
    9/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m186;v02958/m149 v03422/m188;v03\
    000/m149 v03480/m186;v04868/m3073 v05712/m3079 v05752/m3085 v06875/m3089;v04890/m3073 v05790/m\
    3079 v05790/m3084 v06960/m3089;v00338/m10;v01144/m124 v02068/m157;v05080/m3807 v05834/m3818 v0\
    8239/m3830 v08719/m3843;v00402/m11;v01241/m124 v02152/m157;v05143/m3807 v05864/m3818 v08274/m3\
    830 v08761/m3843;v01260/m125 v02184/m157;v05150/m3807 v05850/m3820 v08284/m3830 v08789/m3843;v\
    05157/m3807 v05870/m3818 v08291/m3830 v08796/m3843;v01486/m128 v02311/m161;v05276/m3813 v05918\
    /m3822 v08398/m3834 v08976/m3845;v01623/m128 v02364/m161;v05339/m3813 v05948/m3822 v08418/m383\
    4 v09002/m3845;v01563/m129 v02315/m164;v05234/m3813 v05895/m3822 v08357/m3835 v08928/m3846;v01\
    642/m129 v02378/m162;v05346/m3813 v05934/m3824 v08424/m3835 v09014/m3846;v05353/m3813 v05954/m\
    3822 v08431/m3835 v09021/m3846;v05511/m3816 v06675/m3826 v08357/m3839 v09230/m3850;v05616/m381\
    6 v06741/m3826 v08418/m3839 v09272/m3850;v05553/m3816 v06716/m3826 v08357/m3840 v09230/m3851;v\
    05623/m3816 v06747/m3826 v08431/m3839 v09291/m3850"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 58) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 45, Row013From000Claim (indexAfter (n := 58) 13 j) := by
  exact RowCheck000325.sound (fun j : Fin 45 => Row013From000Test (indexAfter (n := 58) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 58, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 58) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows008From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v01917 v02\
    607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v03126;v0267\
    5 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409;v02979 v03422;v\
    04858 v05693 v05698 v06817;v04880 v05733 v05733 v06849;v00308;v01123 v02052;v05073 v05828 v082\
    34 v08663;v00332;v01186 v02068;v05115 v05834 v08239 v08670;v01220 v02131;v05122 v05846 v08260 \
    v08698;v05129 v05850 v08267 v08705;v01465 v02295;v05269 v05912 v08350 v08921;v01560 v02311;v05\
    311 v05918 v08357 v08928;v01544 v02298;v05227 v05888 v08344 v08915;v01602 v02348;v05318 v0593\
    0 v08378 v08956;v05325 v05934 v08385 v08963;v05504 v06662 v08350 v09184;v05588 v06675 v08398 v\
    09191;v05546 v06668 v08350 v09184;v05595 v06689 v08411 v09210"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v025\
      86/m173;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m1\
      78;v02436/m140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v\
      03110/m181;v02641/m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v0284\
      0/m149 v03356/m186;v02945/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m1\
      87;v02979/m150 v03422/m187;v04858/m3804 v05693/m3080 v05698/m3085 v06817/m3089;v04880/m3\
      074 v05733/m3080 v05733/m3085 v06849/m3089;v00308/m11;v01123/m124 v02052/m157;v05073/m38\
      07 v05828/m3818 v08234/m3830 v08663/m3843;v00332/m11;v01186/m124 v02068/m158;v05115/m380\
      7 v05834/m3819 v08239/m3831 v08670/m3843;v01220/m124 v02131/m158;v05122/m3807 v05846/m38\
      19 v08260/m3831 v08698/m3843;v05129/m3807 v05850/m3819 v08267/m3831 v08705/m3843;v01465/\
      m128 v02295/m161;v05269/m3813 v05912/m3822 v08350/m3834 v08921/m3845;v01560/m128 v02311/\
      m163;v05311/m3813 v05918/m3823 v08357/m3834 v08928/m3845;v01544/m128 v02298/m773;v05227/\
      m3813 v05888/m3823 v08344/m3834 v08915/m3845;v01602/m128 v02348/m163;v05318/m3813 v05930\
      /m3823 v08378/m3834 v08956/m3845;v05325/m3813 v05934/m3823 v08385/m3834 v08963/m3845;v05\
      504/m3816 v06662/m3826 v08350/m3839 v09184/m3850;v05588/m3816 v06675/m3827 v08398/m3839 \
      v09191/m3850;v05546/m3816 v06668/m3827 v08350/m3840 v09184/m3851;v05595/m3816 v06689/m38\
      27 v08411/m3839 v09210/m3850"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 58) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 44, Row014From000Claim (indexAfter (n := 58) 14 j) := by
  exact RowCheck000325.sound (fun j : Fin 44 => Row014From000Test (indexAfter (n := 58) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 58, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 58) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v01678 v02404;v00364;v01991 v02738;v00423;v01885 v02675;v01938 v02751;v024\
      61 v03000;v02477 v02979;v02477 v02903;v02505 v03076;v02586 v03197;v02675 v03246;v02641 v\
      03197;v02751 v03246;v02882 v03443;v02979 v03492;v02903 v03323;v03034 v03443;v03076 v0349\
      2;v04880 v05733 v05766 v06896;v04900 v05816 v05816 v06999;v00373;v01121 v02089;v05101 v0\
      5857 v08246 v08733;v00426;v01218 v02168;v05164 v05874 v08279 v08775;v01184 v02221;v0518\
      5 v05857 v08301 v08852;v05199 v05874 v08308 v08859;v01502 v02327;v05297 v05941 v08404 v0\
      8988;v01639 v02375;v05360 v05958 v08424 v09014;v01605 v02352;v05255 v05901 v08378 v08956\
      \x3bv01681 v02407;v05381 v05941 v08452 v09062;v05395 v05958 v08458 v09068;v05525 v06703 \
      v08364 v09244;v05630 v06760 v08424 v09284;v05567 v06735 v08378 v09251;v05651 v06786 v084\
      45 v09331"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v01885/m1\
    32 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m178;v02477/\
    m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 v03246/m181;v0264\
    1/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v02979/m149 v03492/m186;v02\
    903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m188;v04880/m3073 v05733/m307\
    9 v05766/m3085 v06896/m3089;v04900/m3073 v05816/m3080 v05816/m3085 v06999/m3089;v00373/m10;v01\
    121/m125 v02089/m157;v05101/m3807 v05857/m3818 v08246/m3830 v08733/m3843;v00426/m11;v01218/m12\
    5 v02168/m157;v05164/m3807 v05874/m3818 v08279/m3830 v08775/m3843;v01184/m125 v02221/m157;v051\
    85/m3807 v05857/m3820 v08301/m3830 v08852/m3843;v05199/m3807 v05874/m3820 v08308/m3830 v08859/\
    m3843;v01502/m128 v02327/m161;v05297/m3813 v05941/m3822 v08404/m3834 v08988/m3845;v01639/m128 \
    v02375/m161;v05360/m3813 v05958/m3822 v08424/m3834 v09014/m3845;v01605/m129 v02352/m164;v05255\
    /m3813 v05901/m3822 v08378/m3835 v08956/m3846;v01681/m128 v02407/m161;v05381/m3813 v05941/m382\
    4 v08452/m3834 v09062/m3845;v05395/m3813 v05958/m3824 v08458/m3834 v09068/m3845;v05525/m3816 v\
    06703/m3826 v08364/m3839 v09244/m3850;v05630/m3816 v06760/m3826 v08424/m3839 v09284/m3850;v055\
    67/m3816 v06735/m3826 v08378/m3840 v09251/m3851;v05651/m3816 v06786/m3826 v08445/m3839 v09331/\
    m3850"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 58) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 43, Row015From000Claim (indexAfter (n := 58) 15 j) := by
  exact RowCheck000325.sound (fun j : Fin 43 => Row015From000Test (indexAfter (n := 58) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 58, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 58) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows016From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v00905;v00970;v00018;v00165;v00998;v00052;v001\
    85;v01019;v00185;v01040;v01053;v00274;v01163;v00333;v01184;v00309;v01121;v00368;v01205;v01218;\
    v01273;v01310;v01294;v01331"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m14;v00\
    332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m23;v00541/m2\
    3;v00635/m23;v00659/m23;v00905/m59;v00970/m59;v00018/m0;v00165/m8;v00998/m3771;v00052/m0;v0018\
    5/m8;v01019/m3771;v00185/m9;v01040/m3771;v01053/m3771;v00274/m10;v01163/m3773;v00333/m10;v0118\
    4/m3773;v00309/m10;v01121/m3773;v00368/m10;v01205/m3773;v01218/m3773;v01273/m151;v01310/m151;v\
    01294/m151;v01331/m151"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 58) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 42, Row016From000Claim (indexAfter (n := 58) 16 j) := by
  exact RowCheck000325.sound (fun j : Fin 42 => Row016From000Test (indexAfter (n := 58) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 58, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 58) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v00860 v01901;v00190;v00786 v01848;v00839 v01917;v01238 v02149;v01141 v0\
      2065;v01183 v02065;v01217 v02165;v01409 v02772;v01330 v02696;v01430 v02696;v01351 v02607\
      \x3bv02239 v03055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v04795 v05511 \
      v05588 v06675;v04828 v05630 v05630 v06760;v00216;v00998 v02514;v04986 v05478 v09492 v096\
      00;v00181;v01040 v02530;v04961 v05471 v09496 v09607;v01019 v02527;v04961 v05442 v09496 v\
      09567;v04979 v05459 v09504 v09593;v01957 v02727;v05206 v05665 v09574 v09732;v01867 v0265\
      1;v05185 v05651 v09541 v09713;v01978 v02596;v05101 v05525 v09520 v09645;v01994 v02745;v0\
      5136 v05602 v09581 v09699;v05164 v05630 v09553 v09685;v07037 v07594 v09758 v10307;v0701\
      7 v07570 v09765 v10314;v07044 v07601 v09747 v10281;v07050 v07607 v09785 v10347"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v01917\
    /m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v01217/m256 v021\
    65/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m290;v01351/m260 v0\
    2607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v02882/m295;v02260/m263 \
    v03000/m296;v02128/m264 v02903/m296;v04795/m1391 v05511/m3132 v05588/m1397 v06675/m3142;v04828\
    /m1391 v05630/m3132 v05630/m1397 v06760/m3142;v00216/m12;v00998/m245 v02514/m272;v04986/m3854 \
    v05478/m3866 v09492/m3876 v09600/m3893;v00181/m12;v01040/m245 v02530/m271;v04961/m3854 v05471/\
    m3866 v09496/m3877 v09607/m3893;v01019/m245 v02527/m272;v04961/m3853 v05442/m3867 v09496/m388\
    1 v09567/m3894;v04979/m3853 v05459/m3866 v09504/m3878 v09593/m3894;v01957/m249 v02727/m278;v05\
    206/m3857 v05665/m3869 v09574/m3885 v09732/m3897;v01867/m249 v02651/m278;v05185/m3857 v05651/m\
    3869 v09541/m3885 v09713/m3897;v01978/m249 v02596/m278;v05101/m3857 v05525/m3869 v09520/m3885 \
    v09645/m3897;v01994/m249 v02745/m278;v05136/m3857 v05602/m3869 v09581/m3885 v09699/m3898;v0516\
    4/m3857 v05630/m3869 v09553/m3886 v09685/m3897;v07037/m3860 v07594/m3871 v09758/m3889 v10307/m\
    3903;v07017/m3860 v07570/m3871 v09765/m3890 v10314/m3903;v07044/m3860 v07601/m3871 v09747/m388\
    9 v10281/m3903;v07050/m3860 v07607/m3871 v09785/m3889 v10347/m3903"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 58) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 41, Row017From000Claim (indexAfter (n := 58) 17 j) := by
  exact RowCheck000325.sound (fun j : Fin 41 => Row017From000Test (indexAfter (n := 58) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 58, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 58) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows016From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v00907;v00972;v00052;v00185;v01019;v00018;v0022\
      0;v01074;v00254;v01055;v01095;v00333;v01184;v00403;v01239;v00339;v01142;v00427;v01220;v0\
      1260;v01310;v01373;v01310;v01389"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373\
      /m14;v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v0065\
      9/m25;v00638/m24;v00907/m61;v00972/m61;v00052/m0;v00185/m8;v01019/m3771;v00018/m1;v00220\
      /m8;v01074/m3771;v00254/m8;v01055/m3772;v01095/m3771;v00333/m10;v01184/m3773;v00403/m10;\
      v01239/m3773;v00339/m11;v01142/m3773;v00427/m10;v01220/m3774;v01260/m3773;v01310/m151;v0\
      1373/m151;v01310/m152;v01389/m151"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 58) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 40, Row018From000Claim (indexAfter (n := 58) 18 j) := by
  exact RowCheck000325.sound (fun j : Fin 40 => Row018From000Test (indexAfter (n := 58) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 58, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 58) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v00749 v01832;v00765 v01864;v01141 v02065;v01107 v02028;v01120 v02049;v0112\
    0 v02086;v01330 v02696;v01272 v02620;v01351 v02662;v01293 v02565;v02107 v03034;v02028 v03021;v\
    02086 v02861;v02128 v02958;v02049 v02861;v04757 v05497 v05546 v06668;v04776 v05567 v05567 v067\
    35;v00181;v01040 v02530;v04961 v05471 v09496 v09607;v00162;v01000 v02521;v04936 v05466 v09492 \
    v09600;v01055 v02546;v04950 v05428 v09504 v09560;v04954 v05454 v09501 v09586;v01867 v02651;v05\
    185 v05651 v09541 v09713;v01835 v02630;v05171 v05644 v09534 v09706;v01870 v02575;v05087 v0551\
    8 v09513 v09638;v01888 v02685;v05122 v05595 v09553 v09692;v05150 v05623 v09548 v09678;v07017 v\
    07570 v09765 v10314;v07011 v07564 v09758 v10307;v07017 v07570 v09747 v10281;v07024 v07581 v097\
    74 v10333"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v04757/m1391 v05497/m3132 v05546/m1397 v06668/m3142;v04776/m13\
      91 v05567/m3132 v05567/m1397 v06735/m3142;v00181/m12;v01040/m245 v02530/m271;v04961/m385\
      4 v05471/m3866 v09496/m3877 v09607/m3893;v00162/m12;v01000/m246 v02521/m821;v04936/m385\
      4 v05466/m3866 v09492/m3877 v09600/m3894;v01055/m246 v02546/m273;v04950/m3854 v05428/m38\
      67 v09504/m3877 v09560/m3894;v04954/m3854 v05454/m3866 v09501/m3878 v09586/m3894;v01867/\
      m249 v02651/m278;v05185/m3857 v05651/m3869 v09541/m3885 v09713/m3897;v01835/m249 v02630/\
      m278;v05171/m3857 v05644/m3869 v09534/m3885 v09706/m3897;v01870/m814 v02575/m278;v05087/\
      m3857 v05518/m3869 v09513/m3885 v09638/m3897;v01888/m249 v02685/m278;v05122/m3857 v05595\
      /m3869 v09553/m3885 v09692/m3898;v05150/m3857 v05623/m3869 v09548/m3885 v09678/m3897;v07\
      017/m3860 v07570/m3871 v09765/m3890 v10314/m3903;v07011/m3860 v07564/m3871 v09758/m3890 \
      v10307/m3904;v07017/m3861 v07570/m3872 v09747/m3890 v10281/m3904;v07024/m3860 v07581/m38\
      71 v09774/m3890 v10333/m3904"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 58) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 39, Row019From000Claim (indexAfter (n := 58) 19 j) := by
  exact RowCheck000325.sound (fun j : Fin 39 => Row019From000Test (indexAfter (n := 58) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 58, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 58) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows016From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218;v013\
    88 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;v02165 v02903;\
    v02181 v02979;v02065 v02882;v04802 v05532 v05609 v06696;v04840 v05672 v05672 v06799;v00251;v01\
    053 v02540;v04979 v05485 v09504 v09560;v00184;v01021 v02530;v04943 v05471 v09496 v09567;v0109\
    5 v02542;v04954 v05435 v09501 v09548;v04975 v05459 v09504 v09553;v01920 v02761;v05199 v05672 v\
    09593 v09725;v01851 v02706;v05178 v05658 v09567 v09720;v01923 v02614;v05094 v05532 v09527 v096\
    52;v01941 v02766;v05129 v05609 v09586 v09678;v05157 v05637 v09560 v09692;v07064 v07616 v09774 \
    v10333;v07031 v07588 v09785 v10347;v07064 v07616 v09754 v10300;v07084 v07616 v09796 v10406"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m2\
      83;v01217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v\
      02641/m291;v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v0206\
      5/m263 v03034/m296;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m2\
      96;v04802/m1391 v05532/m3132 v05609/m1397 v06696/m3142;v04840/m1391 v05672/m3132 v05672/\
      m1397 v06799/m3142;v00251/m12;v01053/m245 v02540/m822;v04979/m3854 v05485/m3866 v09504/m\
      3876 v09560/m3893;v00184/m13;v01021/m246 v02530/m275;v04943/m3854 v05471/m3867 v09496/m3\
      882 v09567/m3893;v01095/m245 v02542/m274;v04954/m3853 v05435/m3867 v09501/m3880 v09548/m\
      3893;v04975/m3854 v05459/m3867 v09504/m3879 v09553/m3893;v01920/m249 v02761/m278;v05199/\
      m3857 v05672/m3869 v09593/m3885 v09725/m3898;v01851/m249 v02706/m278;v05178/m3857 v05658\
      /m3869 v09567/m3885 v09720/m3897;v01923/m814 v02614/m278;v05094/m3857 v05532/m3869 v0952\
      7/m3886 v09652/m3897;v01941/m249 v02766/m824;v05129/m3857 v05609/m3869 v09586/m3886 v096\
      78/m3898;v05157/m3857 v05637/m3869 v09560/m3886 v09692/m3897;v07064/m3860 v07616/m3871 v\
      09774/m3889 v10333/m3903;v07031/m3860 v07588/m3871 v09785/m3890 v10347/m3904;v07064/m386\
      1 v07616/m3872 v09754/m3891 v10300/m3903;v07084/m3860 v07616/m3873 v09796/m3891 v10406/m\
      3903"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 58) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 38, Row020From000Claim (indexAfter (n := 58) 20 j) := by
  exact RowCheck000325.sound (fun j : Fin 38 => Row020From000Test (indexAfter (n := 58) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 58, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 58) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v01620 v02361;v01483 v02308;v01557 v02308;v01636 v02372;v02620 v0321\
      8;v02565 v03126;v02696 v03234;v02662 v03176;v02924 v03464;v02819 v03372;v02840 v03307;v0\
      3000 v03480;v02958 v03422;v04868 v05712 v05752 v06875;v04890 v05790 v05790 v06960;v00399\
      \x3bv01833 v02626;v06051 v06382 v09534 v09706;v00329;v01865 v02647;v06037 v06368 v09541 \
      v09713;v01849 v02702;v05987 v06284 v09567 v09720;v06012 v06319 v09560 v09725;v02421 v029\
      30;v06189 v06634 v09666 v10247;v02437 v02949;v06175 v06620 v09673 v10254;v02450 v02850;v\
      06094 v06445 v09631 v10233;v02462 v03006;v06125 v06536 v09699 v10271;v06150 v06571 v0969\
      2 v10264;v07246 v07781 v09904 v10530;v07226 v07755 v09911 v10537;v07252 v07788 v09862 v1\
      0481;v07257 v07801 v09939 v10572"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v04868/m3127 v05712/\
      m3133 v05752/m3139 v06875/m3143;v04890/m3127 v05790/m3133 v05790/m3138 v06960/m3143;v003\
      99/m14;v01833/m247 v02626/m276;v06051/m3855 v06382/m3868 v09534/m3883 v09706/m3895;v0032\
      9/m14;v01865/m247 v02647/m276;v06037/m3855 v06368/m3868 v09541/m3883 v09713/m3895;v01849\
      /m247 v02702/m276;v05987/m3855 v06284/m3868 v09567/m3883 v09720/m3895;v06012/m3855 v0631\
      9/m3868 v09560/m3883 v09725/m3895;v02421/m250 v02930/m279;v06189/m3858 v06634/m3870 v096\
      66/m3887 v10247/m3899;v02437/m250 v02949/m279;v06175/m3858 v06620/m3870 v09673/m3887 v10\
      254/m3899;v02450/m250 v02850/m280;v06094/m3858 v06445/m3870 v09631/m3888 v10233/m3900;v0\
      2462/m250 v03006/m279;v06125/m3858 v06536/m3870 v09699/m3887 v10271/m3899;v06150/m3858 v\
      06571/m3870 v09692/m3887 v10264/m3902;v07246/m3862 v07781/m3874 v09904/m3892 v10530/m390\
      5;v07226/m3862 v07755/m3874 v09911/m3892 v10537/m3905;v07252/m3862 v07788/m3874 v09862/m\
      3892 v10481/m3905;v07257/m3862 v07801/m3874 v09939/m3892 v10572/m3905"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 58) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 37, Row021From000Claim (indexAfter (n := 58) 21 j) := by
  exact RowCheck000325.sound (fun j : Fin 37 => Row021From000Test (indexAfter (n := 58) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 58, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 58) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows016From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v04858 v05698 v05747 v06868;v04880 v05766 v05766 v06935;v00329;v01865 v02647;v06037 v06368 v\
    09541 v09713;v00270;v01955 v02723;v06024 v06361 v09574 v09732;v01918 v02757;v05980 v06277 v095\
    93 v09725;v06005 v06312 v09586 v09739;v02437 v02949;v06175 v06620 v09673 v10254;v02423 v02934;\
    v06162 v06613 v09666 v10247;v02440 v02829;v06087 v06438 v09624 v10226;v02480 v02989;v06118 v06\
    529 v09685 v10264;v06143 v06564 v09678 v10259;v07226 v07755 v09911 v10537;v07215 v07749 v0994\
    6 v10579;v07226 v07755 v09869 v10488;v07233 v07768 v09974 v10614"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v04858/m3127 v05698/m3133 v05747/m3139 v06868/m3143;v04880/m3126 v\
    05766/m3133 v05766/m3138 v06935/m3143;v00329/m14;v01865/m247 v02647/m276;v06037/m3855 v06368/m\
    3868 v09541/m3883 v09713/m3895;v00270/m14;v01955/m247 v02723/m276;v06024/m3855 v06361/m3868 v0\
    9574/m3883 v09732/m3895;v01918/m247 v02757/m276;v05980/m3855 v06277/m3868 v09593/m3883 v09725/\
    m3896;v06005/m3855 v06312/m3868 v09586/m3883 v09739/m3895;v02437/m250 v02949/m279;v06175/m385\
    8 v06620/m3870 v09673/m3887 v10254/m3899;v02423/m252 v02934/m280;v06162/m3858 v06613/m3870 v09\
    666/m3888 v10247/m3900;v02440/m816 v02829/m280;v06087/m3858 v06438/m3870 v09624/m3888 v10226/m\
    3900;v02480/m252 v02989/m280;v06118/m3858 v06529/m3870 v09685/m3888 v10264/m3900;v06143/m3858 \
    v06564/m3870 v09678/m3888 v10259/m3900;v07226/m3862 v07755/m3874 v09911/m3892 v10537/m3905;v07\
    215/m3862 v07749/m3874 v09946/m3892 v10579/m3905;v07226/m3864 v07755/m3875 v09869/m3892 v10488\
    /m3905;v07233/m3862 v07768/m3874 v09974/m3892 v10614/m3905"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 58) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 36, Row022From000Claim (indexAfter (n := 58) 22 j) := by
  exact RowCheck000325.sound (fun j : Fin 36 => Row022From000Test (indexAfter (n := 58) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 58, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 58) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v02641 v03126;v02586 v03110;v02751 v03176;v\
    02675 v03163;v02945 v03372;v02840 v03356;v02819 v03286;v02979 v03422;v02958 v03409;v04858 v056\
    93 v05698 v06817;v04880 v05733 v05733 v06849;v00329;v01865 v02571;v06037 v06347 v09513 v09638;\
    v00305;v01976 v02592;v06031 v06340 v09520 v09645;v01918 v02610;v05980 v06270 v09527 v09652;v06\
    005 v06305 v09527 v09659;v02437 v02825;v06175 v06599 v09624 v10226;v02452 v02846;v06169 v0659\
    2 v09631 v10233;v02440 v02810;v06087 v06431 v09619 v10221;v02480 v02909;v06118 v06522 v09659 v\
    10240;v06143 v06557 v09652 v10240;v07226 v07723 v09813 v10425;v07221 v07717 v09820 v10432;v072\
    26 v07723 v09806 v10418;v07233 v07736 v09848 v10467"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v04858/m3852 v05693/m3134 v05698/m3139 v06817/m3143;v04880/m3128 v\
      05733/m3134 v05733/m3139 v06849/m3143;v00329/m15;v01865/m248 v02571/m276;v06037/m3856 v0\
      6347/m3868 v09513/m3883 v09638/m3895;v00305/m14;v01976/m247 v02592/m276;v06031/m3855 v06\
      340/m3868 v09520/m3883 v09645/m3895;v01918/m248 v02610/m277;v05980/m3856 v06270/m3868 v0\
      9527/m3884 v09652/m3895;v06005/m3856 v06305/m3868 v09527/m3883 v09659/m3895;v02437/m251 \
      v02825/m279;v06175/m3859 v06599/m3870 v09624/m3887 v10226/m3899;v02452/m252 v02846/m279;\
      v06169/m3858 v06592/m3870 v09631/m3887 v10233/m3899;v02440/m817 v02810/m279;v06087/m385\
      9 v06431/m3870 v09619/m3887 v10221/m3899;v02480/m815 v02909/m279;v06118/m3859 v06522/m38\
      70 v09659/m3887 v10240/m3901;v06143/m3859 v06557/m3870 v09652/m3887 v10240/m3899;v07226/\
      m3863 v07723/m3874 v09813/m3892 v10425/m3905;v07221/m3862 v07717/m3874 v09820/m3892 v104\
      32/m3905;v07226/m3865 v07723/m3875 v09806/m3892 v10418/m3905;v07233/m3863 v07736/m3874 v\
      09848/m3892 v10467/m3905"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 58) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 35, Row023From000Claim (indexAfter (n := 58) 23 j) := by
  exact RowCheck000325.sound (fun j : Fin 35 => Row023From000Test (indexAfter (n := 58) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 58, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 58) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock023.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows024From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v03197;\
    v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v04880 v05733 v05766 v06\
    896;v04900 v05816 v05816 v06999;v00423;v01886 v02681;v06057 v06389 v09553 v09692;v00364;v0199\
    2 v02741;v06044 v06375 v09581 v09699;v01939 v02754;v05993 v06291 v09586 v09678;v06018 v06326 v\
    09593 v09685;v02478 v02985;v06195 v06641 v09685 v10264;v02464 v03010;v06182 v06627 v09699 v102\
    71;v02484 v02913;v06100 v06452 v09659 v10240;v02506 v03080;v06131 v06543 v09739 v10259;v06156 \
    v06578 v09725 v10264;v07269 v07815 v09925 v10558;v07240 v07775 v09960 v10600;v07269 v07815 v09\
    883 v10509;v07286 v07854 v10023 v10698"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v03197/m29\
    2;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m265 v03443/m\
    297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v04880/m3127 v0573\
    3/m3133 v05766/m3139 v06896/m3143;v04900/m3127 v05816/m3134 v05816/m3139 v06999/m3143;v00423/m\
    14;v01886/m247 v02681/m276;v06057/m3855 v06389/m3868 v09553/m3883 v09692/m3896;v00364/m14;v019\
    92/m247 v02741/m277;v06044/m3855 v06375/m3868 v09581/m3883 v09699/m3896;v01939/m247 v02754/m27\
    7;v05993/m3855 v06291/m3868 v09586/m3884 v09678/m3896;v06018/m3855 v06326/m3868 v09593/m3884 v\
    09685/m3896;v02478/m250 v02985/m279;v06195/m3858 v06641/m3870 v09685/m3887 v10264/m3899;v02464\
    /m252 v03010/m280;v06182/m3858 v06627/m3870 v09699/m3888 v10271/m3900;v02484/m818 v02913/m280;\
    v06100/m3858 v06452/m3870 v09659/m3888 v10240/m3902;v02506/m250 v03080/m279;v06131/m3858 v0654\
    3/m3870 v09739/m3887 v10259/m3944;v06156/m3858 v06578/m3870 v09725/m3888 v10264/m3943;v07269/m\
    3862 v07815/m3874 v09925/m3892 v10558/m3905;v07240/m3862 v07775/m3874 v09960/m3892 v10600/m390\
    5;v07269/m3864 v07815/m3875 v09883/m3892 v10509/m3905;v07286/m3862 v07854/m3874 v10023/m3892 v\
    10698/m3905"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 58) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 34, Row024From000Claim (indexAfter (n := 58) 24 j) := by
  exact RowCheck000325.sound (fun j : Fin 34 => Row024From000Test (indexAfter (n := 58) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 58, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 58) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01726 v03234;v01710 v03126;v01738 v03176;v03089 v\
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v07226 v07723 v07755 v0807\
      8;v07269 v07815 v07815 v08127;v00474;v01273 v02621;v07037 v08313 v09758 v10030;v00490;v0\
      1331 v02697;v07050 v08325 v09785 v10037;v01310 v02642;v07017 v08253 v09765 v09995;v0706\
      4 v08284 v09774 v10016;v02553 v03092;v08296 v08438 v10373 v10705;v02566 v03129;v08301 v0\
      8445 v10380 v10712;v02587 v03113;v08246 v08364 v10359 v10642;v02587 v03200;v08246 v0840\
      4 v10387 v10670;v08279 v08424 v10392 v10691;v09744 v10276 v10929 v11196;v09747 v10281 v1\
      0939 v11209;v09747 v10281 v10933 v11203;v09747 v10293 v10939 v11216"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v07226/m3193 v07723/m3203 v07755/m3213 v0\
    8078/m3221;v07269/m3193 v07815/m3203 v07815/m3213 v08127/m3221;v00474/m16;v01273/m349 v02621/m\
    392;v07037/m3906 v08313/m3918 v09758/m3928 v10030/m3945;v00490/m17;v01331/m349 v02697/m392;v07\
    050/m3906 v08325/m3918 v09785/m3928 v10037/m3945;v01310/m349 v02642/m392;v07017/m3906 v08253/m\
    3918 v09765/m3929 v09995/m3945;v07064/m3906 v08284/m3918 v09774/m3928 v10016/m3945;v02553/m35\
    4 v03092/m395;v08296/m3910 v08438/m3920 v10373/m3931 v10705/m3948;v02566/m353 v03129/m395;v083\
    01/m3909 v08445/m3920 v10380/m3931 v10712/m3948;v02587/m353 v03113/m395;v08246/m3909 v08364/m3\
    920 v10359/m3931 v10642/m3948;v02587/m354 v03200/m395;v08246/m3910 v08404/m3920 v10387/m3931 v\
    10670/m3948;v08279/m3910 v08424/m3920 v10392/m3931 v10691/m3948;v09744/m3912 v10276/m3924 v109\
    29/m3934 v11196/m3951;v09747/m3912 v10281/m3923 v10939/m3934 v11209/m3951;v09747/m3913 v10281/\
    m3924 v10933/m3934 v11203/m3951;v09747/m3914 v10293/m3923 v10939/m3937 v11216/m3951"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 58) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 33, Row025From000Claim (indexAfter (n := 58) 25 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row025From000Test (indexAfter (n := 58) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 58, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 58) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows024From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v07226 v07723 v07755 v08078;v07269 v07815 v07815 v\
    08127;v00490;v01331 v02697;v07050 v08325 v09785 v10037;v00471;v01410 v02773;v07071 v08332 v097\
    92 v10044;v01389 v02752;v07024 v08267 v09774 v10002;v07084 v08291 v09796 v10023;v02566 v03129;\
    v08301 v08445 v10380 v10712;v02621 v03221;v08313 v08465 v10399 v10719;v02642 v03132;v08253 v08\
    371 v10366 v10649;v02676 v03249;v08260 v08411 v10392 v10677;v08284 v08431 v10406 v10698;v0974\
    7 v10281 v10939 v11209;v09758 v10307 v10956 v11230;v09765 v10314 v10939 v11209;v09770 v10326 v\
    10967 v11236"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v07226/m3194 v07723/m3204 v07755/m3214 v08078/m3222;v07269/m319\
    4 v07815/m3204 v07815/m3214 v08127/m3222;v00490/m17;v01331/m349 v02697/m392;v07050/m3906 v0832\
    5/m3918 v09785/m3928 v10037/m3945;v00471/m17;v01410/m349 v02773/m392;v07071/m3906 v08332/m391\
    8 v09792/m3926 v10044/m3945;v01389/m349 v02752/m392;v07024/m3906 v08267/m3918 v09774/m3929 v10\
    002/m3945;v07084/m3906 v08291/m3918 v09796/m3927 v10023/m3945;v02566/m353 v03129/m395;v08301/m\
    3909 v08445/m3920 v10380/m3931 v10712/m3948;v02621/m353 v03221/m395;v08313/m3909 v08465/m3920 \
    v10399/m3931 v10719/m3948;v02642/m353 v03132/m866;v08253/m3909 v08371/m3920 v10366/m3931 v1064\
    9/m3948;v02676/m353 v03249/m395;v08260/m3910 v08411/m3920 v10392/m3932 v10677/m3948;v08284/m39\
    09 v08431/m3920 v10406/m3931 v10698/m3948;v09747/m3912 v10281/m3923 v10939/m3934 v11209/m3951;\
    v09758/m3912 v10307/m3923 v10956/m3934 v11230/m3951;v09765/m3912 v10314/m3924 v10939/m3935 v11\
    209/m3952;v09770/m3912 v10326/m3923 v10967/m3934 v11236/m3951"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 58) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 32, Row026From000Claim (indexAfter (n := 58) 26 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row026From000Test (indexAfter (n := 58) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 58, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 58) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v01738 v03163;v03126 v03616;v03176 v03632;v03246 v035\
    82;v03126 v03561;v03176 v03582;v07233 v07736 v07768 v08094;v07286 v07854 v07854 v08127;v00502;\
    v01294 v02566;v07044 v08301 v09747 v09890;v00514;v01352 v02608;v07057 v08308 v09754 v09897;v01\
    310 v02587;v07017 v08246 v09747 v09876;v07064 v08279 v09754 v09883;v02566 v03150;v08301 v0845\
    2 v10293 v10516;v02663 v03179;v08320 v08458 v10300 v10523;v02676 v03166;v08260 v08378 v10288 v\
    10495;v02642 v03200;v08253 v08404 v10293 v10502;v08284 v08424 v10300 v10509;v09747 v10293 v109\
    33 v11135;v09781 v10340 v10949 v11149;v09770 v10326 v10946 v11142;v09765 v10387 v10939 v11156"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v0\
      3616/m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176\
      /m368 v03582/m407;v07233/m3193 v07736/m3203 v07768/m3213 v08094/m3221;v07286/m3193 v0785\
      4/m3203 v07854/m3213 v08127/m3941;v00502/m19;v01294/m349 v02566/m392;v07044/m3906 v08301\
      /m3918 v09747/m3928 v09890/m3945;v00514/m17;v01352/m350 v02608/m392;v07057/m3907 v08308/\
      m3918 v09754/m3926 v09897/m3945;v01310/m350 v02587/m392;v07017/m3907 v08246/m3918 v09747\
      /m3929 v09876/m3945;v07064/m3907 v08279/m3918 v09754/m3927 v09883/m3945;v02566/m354 v031\
      50/m395;v08301/m3910 v08452/m3920 v10293/m3931 v10516/m3948;v02663/m354 v03179/m396;v083\
      20/m3910 v08458/m3921 v10300/m3931 v10523/m3948;v02676/m354 v03166/m396;v08260/m3909 v08\
      378/m3920 v10288/m3931 v10495/m3948;v02642/m354 v03200/m396;v08253/m3910 v08404/m3921 v1\
      0293/m3932 v10502/m3948;v08284/m3910 v08424/m3921 v10300/m3932 v10509/m3948;v09747/m391\
      5 v10293/m3924 v10933/m3937 v11135/m3951;v09781/m3912 v10340/m3923 v10949/m3936 v11149/m\
      3951;v09770/m3913 v10326/m3924 v10946/m3935 v11142/m3951;v09765/m3914 v10387/m3924 v1093\
      9/m3938 v11156/m3951"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 58) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 31, Row027From000Claim (indexAfter (n := 58) 27 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row027From000Test (indexAfter (n := 58) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 58, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 58) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows024From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v0317\
      6 v03582;v03126 v03561;v07233 v07736 v07768 v08094;v07286 v07854 v07854 v08127;v00514;v0\
      1352 v02663;v07057 v08320 v09781 v09932;v00495;v01431 v02697;v07078 v08325 v09785 v09939\
      \x3bv01389 v02676;v07024 v08260 v09770 v09918;v07084 v08284 v09774 v09925;v02608 v03179;\
      v08308 v08458 v10340 v10565;v02697 v03237;v08325 v08472 v10347 v10572;v02752 v03182;v082\
      67 v08385 v10319 v10544;v02752 v03249;v08267 v08411 v10326 v10551;v08291 v08431 v10333 v\
      10558;v09754 v10300 v10949 v11176;v09785 v10347 v10962 v11183;v09774 v10333 v10949 v1117\
      6;v09774 v10392 v10967 v11189"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v03616\
    /m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v07233/m3194 v07\
    736/m3204 v07768/m3214 v08094/m3222;v07286/m3194 v07854/m3204 v07854/m3214 v08127/m3942;v00514\
    /m18;v01352/m349 v02663/m392;v07057/m3906 v08320/m3918 v09781/m3927 v09932/m3945;v00495/m20;v0\
    1431/m349 v02697/m391;v07078/m3906 v08325/m3917 v09785/m3927 v09939/m3945;v01389/m350 v02676/m\
    391;v07024/m3907 v08260/m3918 v09770/m3927 v09918/m3945;v07084/m3907 v08284/m3917 v09774/m392\
    7 v09925/m3945;v02608/m354 v03179/m395;v08308/m3910 v08458/m3920 v10340/m3932 v10565/m3948;v02\
    697/m353 v03237/m395;v08325/m3909 v08472/m3920 v10347/m3932 v10572/m3948;v02752/m353 v03182/m8\
    66;v08267/m3909 v08385/m3920 v10319/m3932 v10544/m3948;v02752/m354 v03249/m396;v08267/m3910 v0\
    8411/m3921 v10326/m3932 v10551/m3948;v08291/m3910 v08431/m3921 v10333/m3932 v10558/m3948;v0975\
    4/m3913 v10300/m3924 v10949/m3934 v11176/m3951;v09785/m3912 v10347/m3923 v10962/m3934 v11183/m\
    3951;v09774/m3913 v10333/m3924 v10949/m3935 v11176/m3952;v09774/m3914 v10392/m3923 v10967/m393\
    6 v11189/m3951"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 58) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 30, Row028From000Claim (indexAfter (n := 58) 28 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row028From000Test (indexAfter (n := 58) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 58, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 58) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03536 v03718;v03548 v03665;v03561 v03730;v03582 v0\
    3746;v07336 v07923 v07955 v08168;v07379 v08015 v08015 v08217;v00579;v02029 v03022;v08616 v0888\
    7 v09981 v10178;v00611;v02108 v03037;v08623 v08894 v09988 v10185;v02066 v03035;v08556 v08747 v\
    09995 v10192;v08582 v08789 v10002 v10197;v02786 v03338;v08838 v09048 v10656 v10891;v02820 v033\
    75;v08845 v09055 v10663 v10898;v02841 v03359;v08684 v08942 v10628 v10877;v02883 v03446;v08733 \
    v08988 v10670 v10905;v08775 v09014 v10677 v10910;v09855 v10474 v10995 v11421;v09869 v10488 v11\
    008 v11434;v09862 v10481 v11002 v11428;v09890 v10516 v11033 v11441"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 v0366\
    5/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v07336/m3195 v07923/m3205 v07955/m3215 \
    v08168/m3223;v07379/m3195 v08015/m3205 v08015/m3215 v08217/m3223;v00579/m23;v02029/m351 v03022\
    /m394;v08616/m3908 v08887/m3919 v09981/m3930 v10178/m3946;v00611/m24;v02108/m351 v03037/m393;v\
    08623/m3908 v08894/m3919 v09988/m3930 v10185/m3946;v02066/m351 v03035/m394;v08556/m3908 v08747\
    /m3919 v09995/m3930 v10192/m3946;v08582/m3908 v08789/m3919 v10002/m3930 v10197/m3946;v02786/m3\
    55 v03338/m397;v08838/m3911 v09048/m3922 v10656/m3933 v10891/m3949;v02820/m355 v03375/m397;v08\
    845/m3911 v09055/m3922 v10663/m3933 v10898/m3949;v02841/m355 v03359/m397;v08684/m3911 v08942/m\
    3922 v10628/m3933 v10877/m3949;v02883/m355 v03446/m397;v08733/m3911 v08988/m3922 v10670/m3933 \
    v10905/m3949;v08775/m3911 v09014/m3922 v10677/m3933 v10910/m3949;v09855/m3916 v10474/m3925 v10\
    995/m3939 v11421/m3953;v09869/m3916 v10488/m3925 v11008/m3939 v11434/m3953;v09862/m3916 v10481\
    /m3925 v11002/m3939 v11428/m3953;v09890/m3916 v10516/m3925 v11033/m3939 v11441/m3953"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 58) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 29, Row029From000Claim (indexAfter (n := 58) 29 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row029From000Test (indexAfter (n := 58) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 58, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 58) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows024From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v07336 v\
    07923 v07955 v08168;v07379 v08015 v08015 v08217;v00611;v02108 v03037;v08623 v08894 v09988 v101\
    85;v00576;v02240 v03058;v08643 v08901 v10009 v10204;v02182 v03077;v08563 v08754 v10016 v10197;\
    v08589 v08796 v10023 v10211;v02820 v03375;v08845 v09055 v10663 v10898;v02925 v03467;v08866 v09\
    075 v10684 v10917;v02946 v03378;v08691 v08949 v10635 v10884;v02980 v03495;v08740 v08995 v1069\
    1 v10910;v08782 v09021 v10698 v10924;v09869 v10488 v11008 v11434;v09946 v10579 v11047 v11455;v\
    09911 v10537 v11008 v11434;v09967 v10607 v11058 v11461"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m372 v037\
    46/m411;v03561/m372 v03730/m411;v07336/m3196 v07923/m3206 v07955/m3216 v08168/m3224;v07379/m31\
    96 v08015/m3206 v08015/m3216 v08217/m3224;v00611/m24;v02108/m351 v03037/m393;v08623/m3908 v088\
    94/m3919 v09988/m3930 v10185/m3946;v00576/m24;v02240/m351 v03058/m393;v08643/m3908 v08901/m391\
    9 v10009/m3930 v10204/m3946;v02182/m351 v03077/m394;v08563/m3908 v08754/m3919 v10016/m3930 v10\
    197/m3947;v08589/m3908 v08796/m3919 v10023/m3930 v10211/m3946;v02820/m355 v03375/m397;v08845/m\
    3911 v09055/m3922 v10663/m3933 v10898/m3949;v02925/m355 v03467/m397;v08866/m3911 v09075/m3922 \
    v10684/m3933 v10917/m3949;v02946/m355 v03378/m868;v08691/m3911 v08949/m3922 v10635/m3933 v1088\
    4/m3949;v02980/m355 v03495/m397;v08740/m3911 v08995/m3922 v10691/m3933 v10910/m3950;v08782/m39\
    11 v09021/m3922 v10698/m3933 v10924/m3949;v09869/m3916 v10488/m3925 v11008/m3939 v11434/m3953;\
    v09946/m3916 v10579/m3925 v11047/m3939 v11455/m3953;v09911/m3916 v10537/m3925 v11008/m3940 v11\
    434/m3954;v09967/m3916 v10607/m3925 v11058/m3939 v11461/m3953"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 58) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 28, Row030From000Claim (indexAfter (n := 58) 30 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row030From000Test (indexAfter (n := 58) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 58, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 58) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v07302 v07873 v07879 \
    v08141;v07320 v07905 v07905 v08153;v00544;v02087 v02864;v08602 v08824 v09827 v10084;v00541;v02\
    219 v02885;v08609 v08831 v09834 v10091;v02166 v02906;v08550 v08726 v09841 v10098;v08576 v0876\
    8 v09848 v10105;v02807 v03289;v08810 v09034 v10446 v10766;v02843 v03310;v08817 v09041 v10453 v\
    10773;v02822 v03292;v08677 v08935 v10439 v10759;v02906 v03326;v08726 v08982 v10460 v10780;v087\
    68 v09008 v10467 v10787;v09806 v10418 v10976 v11281;v09820 v10432 v10983 v11288;v09813 v10425 \
    v10976 v11281;v09841 v10460 v10989 v11294"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m374 v03\
    686/m410;v07302/m3195 v07873/m3205 v07879/m3215 v08141/m3223;v07320/m3195 v07905/m3205 v07905/\
    m3215 v08153/m3223;v00544/m23;v02087/m351 v02864/m393;v08602/m3908 v08824/m3919 v09827/m3930 v\
    10084/m3946;v00541/m24;v02219/m351 v02885/m393;v08609/m3908 v08831/m3919 v09834/m3930 v10091/m\
    3946;v02166/m351 v02906/m393;v08550/m3908 v08726/m3919 v09841/m3930 v10098/m3946;v08576/m3908 \
    v08768/m3919 v09848/m3930 v10105/m3946;v02807/m355 v03289/m397;v08810/m3911 v09034/m3922 v1044\
    6/m3933 v10766/m3949;v02843/m356 v03310/m397;v08817/m3911 v09041/m3922 v10453/m3933 v10773/m39\
    49;v02822/m356 v03292/m868;v08677/m3911 v08935/m3922 v10439/m3933 v10759/m3949;v02906/m356 v03\
    326/m397;v08726/m3911 v08982/m3922 v10460/m3933 v10780/m3949;v08768/m3911 v09008/m3922 v10467/\
    m3933 v10787/m3949;v09806/m3916 v10418/m3925 v10976/m3939 v11281/m3953;v09820/m3916 v10432/m39\
    25 v10983/m3939 v11288/m3953;v09813/m3916 v10425/m3925 v10976/m3940 v11281/m3954;v09841/m3916 \
    v10460/m3925 v10989/m3939 v11294/m3953"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 58) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 27, Row031From000Claim (indexAfter (n := 58) 31 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row031From000Test (indexAfter (n := 58) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 58, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 58) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows032From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v07343 v07936 v07968 v08184;v\
      07396 v08054 v08054 v08217;v00638;v02050 v02862;v08630 v08852 v09876 v10124;v00659;v0212\
      9 v02904;v08636 v08859 v09883 v10131;v02066 v02883;v08556 v08733 v09890 v10124;v08582 v0\
      8775 v09897 v10131;v02862 v03396;v08852 v09062 v10502 v10811;v02959 v03425;v08873 v0906\
      8 v10509 v10818;v02961 v03412;v08698 v08956 v10495 v10806;v03035 v03446;v08747 v08988 v1\
      0516 v10811;v08789 v09014 v10523 v10818;v09876 v10502 v11015 v11360;v09953 v10593 v1102\
      6 v11374;v09918 v10551 v11021 v11367;v09995 v10670 v11033 v11381"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v07343/m3195 v\
    07936/m3205 v07968/m3215 v08184/m3223;v07396/m3195 v08054/m3205 v08054/m3215 v08217/m3981;v006\
    38/m23;v02050/m351 v02862/m394;v08630/m3908 v08852/m3919 v09876/m3930 v10124/m3946;v00659/m24;\
    v02129/m352 v02904/m394;v08636/m3967 v08859/m3919 v09883/m3930 v10131/m3946;v02066/m352 v02883\
    /m394;v08556/m3967 v08733/m3919 v09890/m3930 v10124/m3947;v08582/m3967 v08775/m3919 v09897/m39\
    30 v10131/m3947;v02862/m355 v03396/m397;v08852/m3911 v09062/m3922 v10502/m3933 v10811/m3949;v0\
    2959/m355 v03425/m470;v08873/m3911 v09068/m3974 v10509/m3933 v10818/m3949;v02961/m356 v03412/m\
    470;v08698/m3911 v08956/m3922 v10495/m3933 v10806/m3949;v03035/m355 v03446/m470;v08747/m3911 v\
    08988/m3974 v10516/m3933 v10811/m3950;v08789/m3911 v09014/m3974 v10523/m3933 v10818/m3950;v098\
    76/m3916 v10502/m3925 v11015/m3939 v11360/m3953;v09953/m3916 v10593/m3925 v11026/m3975 v11374/\
    m3953;v09918/m3916 v10551/m3925 v11021/m3940 v11367/m3953;v09995/m3916 v10670/m3925 v11033/m39\
    75 v11381/m3953"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 58) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 26, Row032From000Claim (indexAfter (n := 58) 32 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row032From000Test (indexAfter (n := 58) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 58, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 58) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v07343 v07936 v07968 v08184;v07396 v08054 v0805\
    4 v08217;v00659;v02129 v02959;v08636 v08873 v09953 v10164;v00635;v02261 v03001;v08650 v08880 v\
    09960 v10171;v02182 v02980;v08563 v08740 v09967 v10150;v08589 v08782 v09974 v10157;v02904 v034\
    25;v08859 v09068 v10593 v10858;v03001 v03483;v08880 v09082 v10600 v10865;v02982 v03428;v08705 \
    v08963 v10586 v10837;v03077 v03495;v08754 v08995 v10607 v10844;v08796 v09021 v10614 v10851;v09\
    883 v10509 v11026 v11401;v09960 v10600 v11053 v11408;v09925 v10558 v11026 v11401;v10016 v1069\
    1 v11058 v11414"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v07343/m3196 v07936/m3206 v07968\
      /m3216 v08184/m3224;v07396/m3196 v08054/m3206 v08054/m3216 v08217/m3982;v00659/m26;v0212\
      9/m351 v02959/m394;v08636/m3908 v08873/m3919 v09953/m3930 v10164/m3947;v00635/m24;v02261\
      /m351 v03001/m394;v08650/m3908 v08880/m3919 v09960/m3930 v10171/m3947;v02182/m352 v02980\
      /m394;v08563/m3967 v08740/m3919 v09967/m3930 v10150/m3947;v08589/m3967 v08782/m3919 v099\
      74/m3930 v10157/m3947;v02904/m355 v03425/m397;v08859/m3911 v09068/m3922 v10593/m3933 v10\
      858/m3950;v03001/m355 v03483/m397;v08880/m3911 v09082/m3922 v10600/m3933 v10865/m3950;v0\
      2982/m356 v03428/m868;v08705/m3911 v08963/m3922 v10586/m3933 v10837/m3950;v03077/m355 v0\
      3495/m470;v08754/m3911 v08995/m3974 v10607/m3933 v10844/m3950;v08796/m3911 v09021/m3974 \
      v10614/m3933 v10851/m3950;v09883/m3916 v10509/m3925 v11026/m3939 v11401/m3953;v09960/m39\
      16 v10600/m3925 v11053/m3939 v11408/m3953;v09925/m3916 v10558/m3925 v11026/m3940 v11401/\
      m3954;v10016/m3916 v10691/m3925 v11058/m3975 v11414/m3953"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 58) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 25, Row033From000Claim (indexAfter (n := 58) 33 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row033From000Test (indexAfter (n := 58) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 58, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 58) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows032From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16204 v16377 v16378 v16642 v16378 v16642 v17721 v17896 v163\
    85 v17722 v16650 v17897 v16650 v17897 v17903 v21611;v16208 v16383 v16383 v16647 v16388 v16654 \
    v17725 v17901 v16388 v17725 v16654 v17901 v16660 v17907 v17907 v21614;v00907;v04759 v05501 v05\
    550 v06673;v16724 v16935 v18217 v18634 v16942 v17238 v19100 v19607 v18225 v19108 v22328 v2295\
    7 v18643 v19616 v22966 v23330;v00905;v04797 v05515 v05592 v06680;v16725 v16936 v18219 v18636 v\
    16943 v17239 v19101 v19608 v18232 v19109 v22329 v22958 v18651 v19617 v22967 v23331;v04804 v055\
    36 v05613 v06701;v16726 v16938 v18223 v18641 v16945 v17242 v19104 v19612 v18236 v19112 v22331 \
    v22961 v18656 v19621 v22970 v23335;v16727 v16939 v18222 v18640 v16946 v17243 v19103 v19611 v18\
    235 v19111 v22330 v22960 v18655 v19620 v22969 v23334;v04860 v05702 v05750 v06873;v16753 v1698\
    0 v18254 v18680 v16987 v17261 v19155 v19673 v18262 v19163 v22367 v23023 v18689 v19682 v23032 v\
    23381;v04871 v05716 v05757 v06880;v16754 v16981 v18256 v18682 v16988 v17262 v19156 v19674 v182\
    63 v19164 v22368 v23024 v18690 v19683 v23033 v23382;v04861 v05696 v05703 v06822;v16745 v16970 \
    v18253 v18679 v16971 v17255 v19144 v19661 v18254 v19145 v22358 v23011 v18680 v19662 v23012 v23\
    371;v04883 v05737 v05771 v06901;v16755 v16983 v18260 v18687 v16990 v17265 v19159 v19678 v1826\
    5 v19167 v22370 v23027 v18693 v19687 v23036 v23386;v16756 v16984 v18259 v18686 v16991 v17266 v\
    19158 v19677 v18264 v19166 v22369 v23026 v18692 v19686 v23035 v23385;v16817 v17168 v18300 v187\
    38 v17174 v17393 v19261 v19804 v18316 v19268 v22406 v23079 v18756 v19812 v23088 v23423;v16818 \
    v17169 v18302 v18740 v17175 v17394 v19262 v19805 v18323 v19269 v22407 v23080 v18764 v19813 v23\
    089 v23424;v16817 v17168 v18299 v18737 v17174 v17393 v19260 v19803 v18309 v19267 v22397 v2307\
    7 v18748 v19811 v23078 v23422;v16819 v17171 v18306 v18745 v17177 v17397 v19264 v19808 v18327 v\
    19272 v22409 v23083 v18769 v19817 v23091 v23427"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16204/m3739 v16377/m3741 v16378/m3743 v16642/m3745 v16378/m\
    4014 v16642/m3749 v17721/m3751 v17896/m3753 v16385/m3755 v17722/m4065 v16650/m3759 v17897/m408\
    1 v16650/m3763 v17897/m4096 v17903/m3767 v21611/m4117;v16208/m3983 v16383/m3741 v16383/m3743 v\
    16647/m3745 v16388/m4014 v16654/m3749 v17725/m4031 v17901/m4043 v16388/m4055 v17725/m4064 v166\
    54/m3759 v17901/m4081 v16660/m3763 v17907/m4096 v17907/m4105 v21614/m4118;v00907/m59;v04759/m3\
    955 v05501/m3962 v05550/m3968 v06673/m3976;v16724/m3984 v16935/m3992 v18217/m4000 v18634/m400\
    7 v16942/m4015 v17238/m4022 v19100/m4032 v19607/m4044 v18225/m4056 v19108/m4066 v22328/m4074 v\
    22957/m4082 v18643/m4089 v19616/m4097 v22966/m4106 v23330/m4119;v00905/m61;v04797/m3955 v05515\
    /m3962 v05592/m3968 v06680/m3976;v16725/m3984 v16936/m3992 v18219/m4000 v18636/m4007 v16943/m4\
    015 v17239/m4022 v19101/m4032 v19608/m4044 v18232/m4056 v19109/m4066 v22329/m4074 v22958/m408\
    2 v18651/m4089 v19617/m4097 v22967/m4106 v23331/m4119;v04804/m3955 v05536/m3962 v05613/m3968 v\
    06701/m3976;v16726/m3984 v16938/m3992 v18223/m4000 v18641/m4007 v16945/m4015 v17242/m4022 v191\
    04/m4032 v19612/m4044 v18236/m4056 v19112/m4066 v22331/m4074 v22961/m4082 v18656/m4089 v19621/\
    m4097 v22970/m4106 v23335/m4119;v16727/m3984 v16939/m3992 v18222/m4000 v18640/m4007 v16946/m40\
    15 v17243/m4022 v19103/m4032 v19611/m4044 v18235/m4056 v19111/m4066 v22330/m4074 v22960/m4082 \
    v18655/m4089 v19620/m4097 v22969/m4106 v23334/m4119;v04860/m3956 v05702/m3963 v05750/m3969 v06\
    873/m3977;v16753/m3985 v16980/m3993 v18254/m4001 v18680/m4008 v16987/m4016 v17261/m4024 v19155\
    /m4033 v19673/m4045 v18262/m4057 v19163/m4067 v22367/m4075 v23023/m4083 v18689/m4090 v19682/m4\
    098 v23032/m4107 v23381/m4120;v04871/m3957 v05716/m3963 v05757/m3970 v06880/m3977;v16754/m398\
    5 v16981/m3993 v18256/m4001 v18682/m4008 v16988/m4016 v17262/m4024 v19156/m4033 v19674/m4045 v\
    18263/m4058 v19164/m4067 v22368/m4075 v23024/m4083 v18690/m4091 v19683/m4098 v23033/m4107 v233\
    82/m4120;v04861/m3958 v05696/m3963 v05703/m3970 v06822/m3977;v16745/m3985 v16970/m3993 v18253/\
    m4001 v18679/m4008 v16971/m4016 v17255/m4024 v19144/m4033 v19661/m4045 v18254/m4058 v19145/m40\
    67 v22358/m4075 v23011/m4083 v18680/m4091 v19662/m4098 v23012/m4107 v23371/m4120;v04883/m3957 \
    v05737/m3963 v05771/m3970 v06901/m3977;v16755/m3985 v16983/m3993 v18260/m4001 v18687/m4008 v16\
    990/m4016 v17265/m4024 v19159/m4033 v19678/m4045 v18265/m4058 v19167/m4067 v22370/m4075 v23027\
    /m4083 v18693/m4091 v19687/m4098 v23036/m4107 v23386/m4120;v16756/m3985 v16984/m3993 v18259/m4\
    001 v18686/m4008 v16991/m4016 v17266/m4024 v19158/m4033 v19677/m4045 v18264/m4058 v19166/m406\
    7 v22369/m4075 v23026/m4083 v18692/m4091 v19686/m4098 v23035/m4107 v23385/m4120;v16817/m3986 v\
    17168/m3994 v18300/m4003 v18738/m4010 v17174/m4017 v17393/m4026 v19261/m4034 v19804/m4046 v183\
    16/m4059 v19268/m4068 v22406/m4076 v23079/m4084 v18756/m4092 v19812/m4099 v23088/m4108 v23423/\
    m4121;v16818/m3986 v17169/m3994 v18302/m4003 v18740/m4010 v17175/m4017 v17394/m4026 v19262/m40\
    34 v19805/m4046 v18323/m4059 v19269/m4068 v22407/m4076 v23080/m4084 v18764/m4092 v19813/m4099 \
    v23089/m4108 v23424/m4121;v16817/m3987 v17168/m3995 v18299/m4003 v18737/m4010 v17174/m4018 v17\
    393/m4027 v19260/m4035 v19803/m4047 v18309/m4059 v19267/m4068 v22397/m4076 v23077/m4084 v18748\
    /m4092 v19811/m4099 v23078/m4109 v23422/m4122;v16819/m3986 v17171/m3994 v18306/m4003 v18745/m4\
    010 v17177/m4017 v17397/m4026 v19264/m4034 v19808/m4046 v18327/m4059 v19272/m4068 v22409/m407\
    6 v23083/m4084 v18769/m4092 v19817/m4099 v23091/m4108 v23427/m4121"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 034 from column 000. -/
def Row034From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 58) : Prop := Row034From000Test j = true

theorem Row034From000Tail : ∀ j : Fin 24, Row034From000Claim (indexAfter (n := 58) 34 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row034From000Test (indexAfter (n := 58) 34 j))
    (by checked_rfl)

theorem Row034From000Check : ∀ j : Fin 58, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 58) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16213 v16397 v16397 v16671 v16397 v16671 v17731 v17917 v16\
    397 v17731 v16671 v17917 v16671 v17917 v17917 v21620;v00972;v04778 v05571 v05571 v06739;v1673\
    3 v16953 v18228 v18647 v16953 v17249 v19120 v19630 v18228 v19120 v22340 v22980 v18647 v19630 v\
    22980 v23344;v00970;v04830 v05634 v05634 v06764;v16737 v16958 v18239 v18660 v16958 v17252 v191\
    26 v19637 v18239 v19126 v22345 v22987 v18660 v19637 v22987 v23350;v04842 v05676 v05676 v06803;\
    v16740 v16965 v18248 v18674 v16965 v17249 v19138 v19655 v18248 v19138 v22352 v23002 v18674 v19\
    655 v23002 v23364;v16742 v16967 v18247 v18673 v16967 v17252 v19135 v19652 v18247 v19135 v2234\
    9 v22998 v18673 v19652 v22998 v23361;v04882 v05770 v05770 v06939;v16762 v16998 v18265 v18693 v\
    16998 v17272 v19175 v19696 v18265 v19175 v22379 v23046 v18693 v19696 v23046 v23395;v04893 v057\
    94 v05794 v06964;v16766 v17003 v18270 v18699 v17003 v17275 v19181 v19703 v18270 v19181 v22384 \
    v23053 v18699 v19703 v23053 v23401;v04884 v05738 v05738 v06853;v16750 v16977 v18260 v18687 v16\
    977 v17258 v19151 v19669 v18260 v19151 v22364 v23019 v18687 v19669 v23019 v23377;v04902 v0581\
    9 v05819 v07003;v16769 v17010 v18276 v18708 v17010 v17272 v19193 v19721 v18276 v19193 v22391 v\
    23068 v18708 v19721 v23068 v23415;v16771 v17012 v18274 v18706 v17012 v17275 v19190 v19718 v182\
    74 v19190 v22388 v23064 v18706 v19718 v23064 v23412;v16826 v17185 v18319 v18760 v17185 v17405 \
    v19279 v19825 v18319 v19279 v22418 v23099 v18760 v19825 v23099 v23434;v16829 v17189 v18330 v18\
    773 v17189 v17409 v19283 v19830 v18330 v19283 v22423 v23104 v18773 v19830 v23104 v23438;v1682\
    6 v17185 v18312 v18752 v17185 v17405 v19274 v19819 v18312 v19274 v22403 v23086 v18752 v19819 v\
    23086 v23429;v16832 v17195 v18339 v18787 v17195 v17416 v19290 v19841 v18339 v19290 v22430 v231\
    13 v18787 v19841 v23113 v23445"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16213/m3739 v16397/m3741 v16397/m3743 v16671/m3745 v16397/\
    m3747 v16671/m3749 v17731/m3751 v17917/m3753 v16397/m3755 v17731/m3757 v16671/m3759 v17917/m37\
    61 v16671/m3763 v17917/m3765 v17917/m3767 v21620/m3769;v00972/m59;v04778/m3955 v05571/m3962 v0\
    5571/m3968 v06739/m3976;v16733/m3984 v16953/m3992 v18228/m4000 v18647/m4007 v16953/m4015 v1724\
    9/m4022 v19120/m4032 v19630/m4044 v18228/m4056 v19120/m4066 v22340/m4074 v22980/m4082 v18647/m\
    4089 v19630/m4097 v22980/m4106 v23344/m4119;v00970/m61;v04830/m3955 v05634/m3962 v05634/m3968 \
    v06764/m3976;v16737/m3984 v16958/m3992 v18239/m4000 v18660/m4007 v16958/m4015 v17252/m4022 v19\
    126/m4032 v19637/m4044 v18239/m4056 v19126/m4066 v22345/m4074 v22987/m4082 v18660/m4089 v19637\
    /m4097 v22987/m4106 v23350/m4119;v04842/m3955 v05676/m3962 v05676/m3968 v06803/m3976;v16740/m3\
    984 v16965/m3992 v18248/m4000 v18674/m4007 v16965/m4015 v17249/m4023 v19138/m4032 v19655/m404\
    4 v18248/m4056 v19138/m4066 v22352/m4074 v23002/m4082 v18674/m4089 v19655/m4097 v23002/m4106 v\
    23364/m4119;v16742/m3984 v16967/m3992 v18247/m4000 v18673/m4007 v16967/m4015 v17252/m4023 v191\
    35/m4032 v19652/m4044 v18247/m4056 v19135/m4066 v22349/m4074 v22998/m4082 v18673/m4089 v19652/\
    m4097 v22998/m4106 v23361/m4119;v04882/m3956 v05770/m3963 v05770/m3969 v06939/m3977;v16762/m39\
    85 v16998/m3993 v18265/m4001 v18693/m4008 v16998/m4016 v17272/m4024 v19175/m4033 v19696/m4045 \
    v18265/m4057 v19175/m4067 v22379/m4075 v23046/m4083 v18693/m4090 v19696/m4098 v23046/m4107 v23\
    395/m4120;v04893/m3957 v05794/m3963 v05794/m3969 v06964/m3977;v16766/m3985 v17003/m3993 v18270\
    /m4001 v18699/m4008 v17003/m4016 v17275/m4024 v19181/m4033 v19703/m4045 v18270/m4057 v19181/m4\
    067 v22384/m4075 v23053/m4083 v18699/m4090 v19703/m4098 v23053/m4107 v23401/m4120;v04884/m395\
    9 v05738/m3964 v05738/m3970 v06853/m3977;v16750/m3985 v16977/m3993 v18260/m4002 v18687/m4009 v\
    16977/m4016 v17258/m4024 v19151/m4033 v19669/m4045 v18260/m4058 v19151/m4067 v22364/m4075 v230\
    19/m4083 v18687/m4091 v19669/m4098 v23019/m4107 v23377/m4120;v04902/m3956 v05819/m3963 v05819/\
    m3969 v07003/m3977;v16769/m3985 v17010/m3993 v18276/m4001 v18708/m4008 v17010/m4016 v17272/m40\
    25 v19193/m4033 v19721/m4045 v18276/m4057 v19193/m4067 v22391/m4075 v23068/m4083 v18708/m4090 \
    v19721/m4098 v23068/m4107 v23415/m4120;v16771/m3985 v17012/m3993 v18274/m4002 v18706/m4009 v17\
    012/m4016 v17275/m4025 v19190/m4033 v19718/m4045 v18274/m4058 v19190/m4067 v22388/m4075 v23064\
    /m4083 v18706/m4091 v19718/m4098 v23064/m4107 v23412/m4120;v16826/m3986 v17185/m3994 v18319/m4\
    003 v18760/m4010 v17185/m4017 v17405/m4026 v19279/m4034 v19825/m4046 v18319/m4059 v19279/m406\
    8 v22418/m4076 v23099/m4084 v18760/m4092 v19825/m4099 v23099/m4108 v23434/m4121;v16829/m3986 v\
    17189/m3994 v18330/m4003 v18773/m4010 v17189/m4017 v17409/m4026 v19283/m4034 v19830/m4046 v183\
    30/m4059 v19283/m4068 v22423/m4076 v23104/m4084 v18773/m4092 v19830/m4099 v23104/m4108 v23438/\
    m4121;v16826/m3987 v17185/m3995 v18312/m4003 v18752/m4010 v17185/m4018 v17405/m4027 v19274/m40\
    35 v19819/m4047 v18312/m4059 v19274/m4069 v22403/m4076 v23086/m4085 v18752/m4092 v19819/m4100 \
    v23086/m4109 v23429/m4123;v16832/m3986 v17195/m3994 v18339/m4003 v18787/m4010 v17195/m4017 v17\
    416/m4026 v19290/m4034 v19841/m4046 v18339/m4059 v19290/m4068 v22430/m4076 v23113/m4084 v18787\
    /m4092 v19841/m4099 v23113/m4108 v23445/m4121"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 035 from column 000. -/
def Row035From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 58) : Prop := Row035From000Test j = true

theorem Row035From000Tail : ∀ j : Fin 23, Row035From000Claim (indexAfter (n := 58) 35 j) := by
  exact RowCheck000325.sound (fun j : Fin 23 => Row035From000Test (indexAfter (n := 58) 35 j))
    (by checked_rfl)

theorem Row035From000Check : ∀ j : Fin 58, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 58) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block023.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block023 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block023



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block023.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block023.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block023.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block023.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block023.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block023.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block023.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block023.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block023
end
end
