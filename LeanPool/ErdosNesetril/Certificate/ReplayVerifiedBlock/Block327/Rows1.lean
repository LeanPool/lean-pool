/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Replay.RowMoves326337.P000
public import LeanPool.ErdosNesetril.Replay.RowCheck326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block326.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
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
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block327Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0002
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0004
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0006
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0008

/-! Check gluing witnesses and row contributions for certificate block 327. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows000From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00279;v00373;v00308;v00338;v00285;v01114;v00379;v01135;v01156;v00311;v01130;v00344;v0115\
      1;v00295;v00883;v00389;v00932;v00320;v00896;v00354;v00914;v00914;v01453;v01509;v01509;v0\
      1472;v01490;v01472;v00282;v01168;v00376;v01208;v00314;v01126;v00341;v01189;v01223;v02038\
      \x3bv02096;v02117;v02055;v02075;v02138;v01526;v01584;v01468;v01563;v01544;v01605;v02283;\
      v02334;v02334;v02298;v02315;v02298;v02352;v00280;v01960;v00374;v01997;v00309;v01978;v003\
      39;v01870;v01923;v02559;v02601;v02580;v02596;v02575;v02614;v02427;v02468;v02450;v02440;v\
      02440;v02484;v02795;v02892;v02871;v02850;v02829;v02810;v02913;v02718;v02739;v02587;v0264\
      2;v02676;v02752;v03095;v03203;v03153;v03113;v03132;v03166;v03182;v02927;v03003;v02841;v0\
      2946;v02822;v02961;v02982;v03341;v03449;v03399;v03359;v03378;v03292;v03412;v03428;v00279\
      \x3bv00373;v00308;v00338"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00279/EN.Certificate.RowMoves326337.m0;v00373/EN.Certificate.RowMoves326337.m0;v00308/EN.Cert\
    ificate.RowMoves326337.m1;v00338/EN.Certificate.RowMoves326337.m0;v00285/EN.Certificate.RowMov\
    es326337.m0;v01114/EN.Certificate.RowMoves326337.m3;v00379/EN.Certificate.RowMoves326337.m0;v0\
    1135/EN.Certificate.RowMoves326337.m2;v01156/EN.Certificate.RowMoves326337.m2;v00311/EN.Certif\
    icate.RowMoves326337.m1;v01130/EN.Certificate.RowMoves326337.m3;v00344/EN.Certificate.RowMoves\
    326337.m0;v01151/EN.Certificate.RowMoves326337.m3;v00295/EN.Certificate.RowMoves326337.m0;v008\
    83/EN.Certificate.RowMoves326337.m4;v00389/EN.Certificate.RowMoves326337.m0;v00932/EN.Certific\
    ate.RowMoves326337.m4;v00320/EN.Certificate.RowMoves326337.m1;v00896/EN.Certificate.RowMoves32\
    6337.m6;v00354/EN.Certificate.RowMoves326337.m0;v00914/EN.Certificate.RowMoves326337.m4;v00914\
    /EN.Certificate.RowMoves326337.m5;v01453/EN.Certificate.RowMoves326337.m8;v01509/EN.Certificat\
    e.RowMoves326337.m8;v01509/EN.Certificate.RowMoves326337.m9;v01472/EN.Certificate.RowMoves3263\
    37.m8;v01490/EN.Certificate.RowMoves326337.m8;v01472/EN.Certificate.RowMoves326337.m9;v00282/E\
    N.Certificate.RowMoves326337.m0;v01168/EN.Certificate.RowMoves326337.m10;v00376/EN.Certificate\
    .RowMoves326337.m0;v01208/EN.Certificate.RowMoves326337.m10;v00314/EN.Certificate.RowMoves3263\
    37.m0;v01126/EN.Certificate.RowMoves326337.m10;v00341/EN.Certificate.RowMoves326337.m0;v01189/\
    EN.Certificate.RowMoves326337.m10;v01223/EN.Certificate.RowMoves326337.m10;v02038/EN.Certifica\
    te.RowMoves326337.m12;v02096/EN.Certificate.RowMoves326337.m12;v02117/EN.Certificate.RowMoves3\
    26337.m12;v02055/EN.Certificate.RowMoves326337.m13;v02075/EN.Certificate.RowMoves326337.m12;v0\
    2138/EN.Certificate.RowMoves326337.m12;v01526/EN.Certificate.RowMoves326337.m14;v01584/EN.Cert\
    ificate.RowMoves326337.m14;v01468/EN.Certificate.RowMoves326337.m14;v01563/EN.Certificate.RowM\
    oves326337.m14;v01544/EN.Certificate.RowMoves326337.m15;v01605/EN.Certificate.RowMoves326337.m\
    14;v02283/EN.Certificate.RowMoves326337.m16;v02334/EN.Certificate.RowMoves326337.m16;v02334/EN\
    .Certificate.RowMoves326337.m17;v02298/EN.Certificate.RowMoves326337.m18;v02315/EN.Certificate\
    .RowMoves326337.m16;v02298/EN.Certificate.RowMoves326337.m19;v02352/EN.Certificate.RowMoves326\
    337.m16;v00280/EN.Certificate.RowMoves326337.m0;v01960/EN.Certificate.RowMoves326337.m22;v0037\
    4/EN.Certificate.RowMoves326337.m0;v01997/EN.Certificate.RowMoves326337.m22;v00309/EN.Certific\
    ate.RowMoves326337.m1;v01978/EN.Certificate.RowMoves326337.m23;v00339/EN.Certificate.RowMoves3\
    26337.m0;v01870/EN.Certificate.RowMoves326337.m22;v01923/EN.Certificate.RowMoves326337.m22;v02\
    559/EN.Certificate.RowMoves326337.m25;v02601/EN.Certificate.RowMoves326337.m24;v02580/EN.Certi\
    ficate.RowMoves326337.m24;v02596/EN.Certificate.RowMoves326337.m25;v02575/EN.Certificate.RowMo\
    ves326337.m25;v02614/EN.Certificate.RowMoves326337.m25;v02427/EN.Certificate.RowMoves326337.m2\
    6;v02468/EN.Certificate.RowMoves326337.m26;v02450/EN.Certificate.RowMoves326337.m31;v02440/EN.\
    Certificate.RowMoves326337.m27;v02440/EN.Certificate.RowMoves326337.m28;v02484/EN.Certificate.\
    RowMoves326337.m26;v02795/EN.Certificate.RowMoves326337.m33;v02892/EN.Certificate.RowMoves3263\
    37.m33;v02871/EN.Certificate.RowMoves326337.m33;v02850/EN.Certificate.RowMoves326337.m33;v0282\
    9/EN.Certificate.RowMoves326337.m33;v02810/EN.Certificate.RowMoves326337.m34;v02913/EN.Certifi\
    cate.RowMoves326337.m33;v02718/EN.Certificate.RowMoves326337.m35;v02739/EN.Certificate.RowMove\
    s326337.m35;v02587/EN.Certificate.RowMoves326337.m35;v02642/EN.Certificate.RowMoves326337.m35;\
    v02676/EN.Certificate.RowMoves326337.m36;v02752/EN.Certificate.RowMoves326337.m35;v03095/EN.Ce\
    rtificate.RowMoves326337.m37;v03203/EN.Certificate.RowMoves326337.m37;v03153/EN.Certificate.Ro\
    wMoves326337.m37;v03113/EN.Certificate.RowMoves326337.m39;v03132/EN.Certificate.RowMoves326337\
    .m37;v03166/EN.Certificate.RowMoves326337.m40;v03182/EN.Certificate.RowMoves326337.m37;v02927/\
    EN.Certificate.RowMoves326337.m41;v03003/EN.Certificate.RowMoves326337.m41;v02841/EN.Certifica\
    te.RowMoves326337.m42;v02946/EN.Certificate.RowMoves326337.m42;v02822/EN.Certificate.RowMoves3\
    26337.m41;v02961/EN.Certificate.RowMoves326337.m41;v02982/EN.Certificate.RowMoves326337.m41;v0\
    3341/EN.Certificate.RowMoves326337.m43;v03449/EN.Certificate.RowMoves326337.m43;v03399/EN.Cert\
    ificate.RowMoves326337.m43;v03359/EN.Certificate.RowMoves326337.m45;v03378/EN.Certificate.RowM\
    oves326337.m43;v03292/EN.Certificate.RowMoves326337.m43;v03412/EN.Certificate.RowMoves326337.m\
    46;v03428/EN.Certificate.RowMoves326337.m43;v00279/EN.Certificate.RowMoves326337.m0;v00373/EN.\
    Certificate.RowMoves326337.m0;v00308/EN.Certificate.RowMoves326337.m1;v00338/EN.Certificate.Ro\
    wMoves326337.m0"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 000 from column 000. -/
def Row000From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 116) : Prop := Row000From000Test j = true

theorem Row000From000Tail : ∀ j : Fin 116, Row000From000Claim j := by
  exact RowCheck326337.sound (fun j : Fin 116 => Row000From000Test j) (by checked_rfl)

theorem Row000From000Check : ∀ j : Fin 116, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 116) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v00450;v00367;v00426;v00379;v01135;v00453;v01177;v01198;v00370;v01211;v00429;v01232;v003\
      89;v00932;v00462;v00989;v00386;v00929;v00438;v00975;v00975;v01509;v01667;v01685;v01588;v\
      01646;v01609;v00376;v01208;v00456;v01168;v00376;v01126;v00432;v01223;v01189;v02096;v0220\
      8;v02228;v02092;v02171;v02224;v01584;v01663;v01505;v01642;v01602;v01681;v02334;v02394;v0\
      2411;v02330;v02378;v02348;v02407;v00374;v01997;v00451;v02015;v00368;v01994;v00427;v01888\
      \x3bv01941;v02601;v02732;v02656;v02745;v02685;v02766;v02468;v02494;v02462;v02480;v02480;\
      v02506;v02892;v03065;v03044;v03006;v02989;v02909;v03080;v02739;v02718;v02587;v02676;v026\
      42;v02752;v03203;v03265;v03203;v03200;v03249;v03200;v03249;v03003;v03056;v02883;v02980;v\
      02906;v03035;v03077;v03449;v03511;v03449;v03446;v03495;v03326;v03446;v03495;v00373;v0045\
      0;v00367;v00426"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00450/EN.Certificate.RowMoves326337.m1;v00367/EN.Certificate.RowMoves326337.m1;v00426/EN.Cer\
    tificate.RowMoves326337.m1;v00379/EN.Certificate.RowMoves326337.m0;v01135/EN.Certificate.RowMo\
    ves326337.m2;v00453/EN.Certificate.RowMoves326337.m1;v01177/EN.Certificate.RowMoves326337.m2;v\
    01198/EN.Certificate.RowMoves326337.m2;v00370/EN.Certificate.RowMoves326337.m1;v01211/EN.Certi\
    ficate.RowMoves326337.m3;v00429/EN.Certificate.RowMoves326337.m1;v01232/EN.Certificate.RowMove\
    s326337.m2;v00389/EN.Certificate.RowMoves326337.m0;v00932/EN.Certificate.RowMoves326337.m4;v00\
    462/EN.Certificate.RowMoves326337.m1;v00989/EN.Certificate.RowMoves326337.m6;v00386/EN.Certifi\
    cate.RowMoves326337.m1;v00929/EN.Certificate.RowMoves326337.m6;v00438/EN.Certificate.RowMoves3\
    26337.m1;v00975/EN.Certificate.RowMoves326337.m6;v00975/EN.Certificate.RowMoves326337.m7;v0150\
    9/EN.Certificate.RowMoves326337.m8;v01667/EN.Certificate.RowMoves326337.m8;v01685/EN.Certifica\
    te.RowMoves326337.m8;v01588/EN.Certificate.RowMoves326337.m8;v01646/EN.Certificate.RowMoves326\
    337.m8;v01609/EN.Certificate.RowMoves326337.m9;v00376/EN.Certificate.RowMoves326337.m0;v01208/\
    EN.Certificate.RowMoves326337.m10;v00456/EN.Certificate.RowMoves326337.m0;v01168/EN.Certificat\
    e.RowMoves326337.m11;v00376/EN.Certificate.RowMoves326337.m1;v01126/EN.Certificate.RowMoves326\
    337.m11;v00432/EN.Certificate.RowMoves326337.m0;v01223/EN.Certificate.RowMoves326337.m11;v0118\
    9/EN.Certificate.RowMoves326337.m11;v02096/EN.Certificate.RowMoves326337.m12;v02208/EN.Certifi\
    cate.RowMoves326337.m13;v02228/EN.Certificate.RowMoves326337.m12;v02092/EN.Certificate.RowMove\
    s326337.m13;v02171/EN.Certificate.RowMoves326337.m13;v02224/EN.Certificate.RowMoves326337.m13;\
    v01584/EN.Certificate.RowMoves326337.m14;v01663/EN.Certificate.RowMoves326337.m14;v01505/EN.Ce\
    rtificate.RowMoves326337.m14;v01642/EN.Certificate.RowMoves326337.m14;v01602/EN.Certificate.Ro\
    wMoves326337.m15;v01681/EN.Certificate.RowMoves326337.m15;v02334/EN.Certificate.RowMoves326337\
    .m16;v02394/EN.Certificate.RowMoves326337.m18;v02411/EN.Certificate.RowMoves326337.m16;v02330/\
    EN.Certificate.RowMoves326337.m18;v02378/EN.Certificate.RowMoves326337.m18;v02348/EN.Certifica\
    te.RowMoves326337.m21;v02407/EN.Certificate.RowMoves326337.m20;v00374/EN.Certificate.RowMoves3\
    26337.m0;v01997/EN.Certificate.RowMoves326337.m22;v00451/EN.Certificate.RowMoves326337.m1;v020\
    15/EN.Certificate.RowMoves326337.m23;v00368/EN.Certificate.RowMoves326337.m1;v01994/EN.Certifi\
    cate.RowMoves326337.m23;v00427/EN.Certificate.RowMoves326337.m1;v01888/EN.Certificate.RowMoves\
    326337.m23;v01941/EN.Certificate.RowMoves326337.m23;v02601/EN.Certificate.RowMoves326337.m24;v\
    02732/EN.Certificate.RowMoves326337.m24;v02656/EN.Certificate.RowMoves326337.m24;v02745/EN.Cer\
    tificate.RowMoves326337.m25;v02685/EN.Certificate.RowMoves326337.m25;v02766/EN.Certificate.Row\
    Moves326337.m24;v02468/EN.Certificate.RowMoves326337.m26;v02494/EN.Certificate.RowMoves326337.\
    m31;v02462/EN.Certificate.RowMoves326337.m31;v02480/EN.Certificate.RowMoves326337.m29;v02480/E\
    N.Certificate.RowMoves326337.m30;v02506/EN.Certificate.RowMoves326337.m31;v02892/EN.Certificat\
    e.RowMoves326337.m33;v03065/EN.Certificate.RowMoves326337.m33;v03044/EN.Certificate.RowMoves32\
    6337.m33;v03006/EN.Certificate.RowMoves326337.m34;v02989/EN.Certificate.RowMoves326337.m33;v02\
    909/EN.Certificate.RowMoves326337.m34;v03080/EN.Certificate.RowMoves326337.m34;v02739/EN.Certi\
    ficate.RowMoves326337.m35;v02718/EN.Certificate.RowMoves326337.m36;v02587/EN.Certificate.RowMo\
    ves326337.m36;v02676/EN.Certificate.RowMoves326337.m35;v02642/EN.Certificate.RowMoves326337.m3\
    6;v02752/EN.Certificate.RowMoves326337.m36;v03203/EN.Certificate.RowMoves326337.m37;v03265/EN.\
    Certificate.RowMoves326337.m39;v03203/EN.Certificate.RowMoves326337.m38;v03200/EN.Certificate.\
    RowMoves326337.m39;v03249/EN.Certificate.RowMoves326337.m39;v03200/EN.Certificate.RowMoves3263\
    37.m40;v03249/EN.Certificate.RowMoves326337.m40;v03003/EN.Certificate.RowMoves326337.m41;v0305\
    6/EN.Certificate.RowMoves326337.m42;v02883/EN.Certificate.RowMoves326337.m42;v02980/EN.Certifi\
    cate.RowMoves326337.m42;v02906/EN.Certificate.RowMoves326337.m41;v03035/EN.Certificate.RowMove\
    s326337.m42;v03077/EN.Certificate.RowMoves326337.m42;v03449/EN.Certificate.RowMoves326337.m43;\
    v03511/EN.Certificate.RowMoves326337.m45;v03449/EN.Certificate.RowMoves326337.m44;v03446/EN.Ce\
    rtificate.RowMoves326337.m45;v03495/EN.Certificate.RowMoves326337.m45;v03326/EN.Certificate.Ro\
    wMoves326337.m45;v03446/EN.Certificate.RowMoves326337.m46;v03495/EN.Certificate.RowMoves326337\
    .m46;v00373/EN.Certificate.RowMoves326337.m0;v00450/EN.Certificate.RowMoves326337.m1;v00367/EN\
    .Certificate.RowMoves326337.m1;v00426/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 001 from column 000. -/
def Row001From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 116) : Prop := Row001From000Test j = true

theorem Row001From000Tail : ∀ j : Fin 115, Row001From000Claim (indexAfter (n := 116) 1 j) := by
  exact RowCheck326337.sound (fun j : Fin 115 => Row001From000Test (indexAfter (n := 116) 1 j))
    (by checked_rfl)

theorem Row001From000Check : ∀ j : Fin 116, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 116) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows000From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00273;v00332;v00311;v01130;v00370;v01211;v01227;v00276;v01172;v00335;v01193;v00320;v00\
      896;v00386;v00929;v00292;v00880;v00351;v00910;v00910;v01472;v01588;v01609;v01530;v01567;\
      v01548;v00314;v01126;v00376;v01126;v00282;v01111;v00341;v01147;v01147;v02055;v02092;v021\
      34;v02034;v02071;v02113;v01468;v01505;v01449;v01486;v01465;v01502;v02298;v02330;v02348;v\
      02279;v02311;v02295;v02327;v00309;v01978;v00368;v01994;v00274;v01957;v00333;v01867;v0192\
      0;v02596;v02745;v02690;v02727;v02651;v02761;v02450;v02462;v02421;v02437;v02437;v02478;v0\
      2850;v03006;v02964;v02930;v02949;v02825;v02985;v02587;v02587;v02553;v02566;v02566;v02608\
      \x3bv03113;v03200;v03166;v03092;v03129;v03150;v03179;v02841;v02883;v02786;v02820;v02807;\
      v02862;v02904;v03359;v03446;v03412;v03338;v03375;v03289;v03396;v03425;v00308;v00367;v002\
      73;v00332"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00273/EN.Certificate.RowMoves326337.m1;v00332/EN.Certificate.RowMoves326337.m1;v00311/\
      EN.Certificate.RowMoves326337.m1;v01130/EN.Certificate.RowMoves326337.m3;v00370/EN.Certi\
      ficate.RowMoves326337.m1;v01211/EN.Certificate.RowMoves326337.m3;v01227/EN.Certificate.R\
      owMoves326337.m3;v00276/EN.Certificate.RowMoves326337.m1;v01172/EN.Certificate.RowMoves3\
      26337.m3;v00335/EN.Certificate.RowMoves326337.m1;v01193/EN.Certificate.RowMoves326337.m3\
      \x3bv00320/EN.Certificate.RowMoves326337.m1;v00896/EN.Certificate.RowMoves326337.m6;v003\
      86/EN.Certificate.RowMoves326337.m1;v00929/EN.Certificate.RowMoves326337.m6;v00292/EN.Ce\
      rtificate.RowMoves326337.m1;v00880/EN.Certificate.RowMoves326337.m6;v00351/EN.Certificat\
      e.RowMoves326337.m1;v00910/EN.Certificate.RowMoves326337.m6;v00910/EN.Certificate.RowMov\
      es326337.m7;v01472/EN.Certificate.RowMoves326337.m8;v01588/EN.Certificate.RowMoves326337\
      .m8;v01609/EN.Certificate.RowMoves326337.m8;v01530/EN.Certificate.RowMoves326337.m8;v015\
      67/EN.Certificate.RowMoves326337.m8;v01548/EN.Certificate.RowMoves326337.m8;v00314/EN.Ce\
      rtificate.RowMoves326337.m0;v01126/EN.Certificate.RowMoves326337.m10;v00376/EN.Certifica\
      te.RowMoves326337.m1;v01126/EN.Certificate.RowMoves326337.m11;v00282/EN.Certificate.RowM\
      oves326337.m1;v01111/EN.Certificate.RowMoves326337.m10;v00341/EN.Certificate.RowMoves326\
      337.m1;v01147/EN.Certificate.RowMoves326337.m10;v01147/EN.Certificate.RowMoves326337.m11\
      \x3bv02055/EN.Certificate.RowMoves326337.m13;v02092/EN.Certificate.RowMoves326337.m13;v0\
      2134/EN.Certificate.RowMoves326337.m13;v02034/EN.Certificate.RowMoves326337.m13;v02071/E\
      N.Certificate.RowMoves326337.m13;v02113/EN.Certificate.RowMoves326337.m13;v01468/EN.Cert\
      ificate.RowMoves326337.m14;v01505/EN.Certificate.RowMoves326337.m14;v01449/EN.Certificat\
      e.RowMoves326337.m15;v01486/EN.Certificate.RowMoves326337.m15;v01465/EN.Certificate.RowM\
      oves326337.m15;v01502/EN.Certificate.RowMoves326337.m15;v02298/EN.Certificate.RowMoves32\
      6337.m18;v02330/EN.Certificate.RowMoves326337.m18;v02348/EN.Certificate.RowMoves326337.m\
      20;v02279/EN.Certificate.RowMoves326337.m20;v02311/EN.Certificate.RowMoves326337.m20;v02\
      295/EN.Certificate.RowMoves326337.m21;v02327/EN.Certificate.RowMoves326337.m20;v00309/EN\
      .Certificate.RowMoves326337.m1;v01978/EN.Certificate.RowMoves326337.m23;v00368/EN.Certif\
      icate.RowMoves326337.m1;v01994/EN.Certificate.RowMoves326337.m23;v00274/EN.Certificate.R\
      owMoves326337.m1;v01957/EN.Certificate.RowMoves326337.m23;v00333/EN.Certificate.RowMoves\
      326337.m1;v01867/EN.Certificate.RowMoves326337.m23;v01920/EN.Certificate.RowMoves326337.\
      m23;v02596/EN.Certificate.RowMoves326337.m25;v02745/EN.Certificate.RowMoves326337.m25;v0\
      2690/EN.Certificate.RowMoves326337.m24;v02727/EN.Certificate.RowMoves326337.m25;v02651/E\
      N.Certificate.RowMoves326337.m25;v02761/EN.Certificate.RowMoves326337.m25;v02450/EN.Cert\
      ificate.RowMoves326337.m31;v02462/EN.Certificate.RowMoves326337.m31;v02421/EN.Certificat\
      e.RowMoves326337.m31;v02437/EN.Certificate.RowMoves326337.m31;v02437/EN.Certificate.RowM\
      oves326337.m32;v02478/EN.Certificate.RowMoves326337.m31;v02850/EN.Certificate.RowMoves32\
      6337.m33;v03006/EN.Certificate.RowMoves326337.m34;v02964/EN.Certificate.RowMoves326337.m\
      34;v02930/EN.Certificate.RowMoves326337.m34;v02949/EN.Certificate.RowMoves326337.m34;v02\
      825/EN.Certificate.RowMoves326337.m34;v02985/EN.Certificate.RowMoves326337.m34;v02587/EN\
      .Certificate.RowMoves326337.m35;v02587/EN.Certificate.RowMoves326337.m36;v02553/EN.Certi\
      ficate.RowMoves326337.m35;v02566/EN.Certificate.RowMoves326337.m35;v02566/EN.Certificate\
      .RowMoves326337.m36;v02608/EN.Certificate.RowMoves326337.m35;v03113/EN.Certificate.RowMo\
      ves326337.m39;v03200/EN.Certificate.RowMoves326337.m39;v03166/EN.Certificate.RowMoves326\
      337.m39;v03092/EN.Certificate.RowMoves326337.m39;v03129/EN.Certificate.RowMoves326337.m3\
      9;v03150/EN.Certificate.RowMoves326337.m39;v03179/EN.Certificate.RowMoves326337.m39;v028\
      41/EN.Certificate.RowMoves326337.m42;v02883/EN.Certificate.RowMoves326337.m42;v02786/EN.\
      Certificate.RowMoves326337.m42;v02820/EN.Certificate.RowMoves326337.m42;v02807/EN.Certif\
      icate.RowMoves326337.m42;v02862/EN.Certificate.RowMoves326337.m42;v02904/EN.Certificate.\
      RowMoves326337.m42;v03359/EN.Certificate.RowMoves326337.m45;v03446/EN.Certificate.RowMov\
      es326337.m45;v03412/EN.Certificate.RowMoves326337.m45;v03338/EN.Certificate.RowMoves3263\
      37.m45;v03375/EN.Certificate.RowMoves326337.m45;v03289/EN.Certificate.RowMoves326337.m45\
      \x3bv03396/EN.Certificate.RowMoves326337.m45;v03425/EN.Certificate.RowMoves326337.m45;v0\
      0308/EN.Certificate.RowMoves326337.m1;v00367/EN.Certificate.RowMoves326337.m1;v00273/EN.\
      Certificate.RowMoves326337.m1;v00332/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 002 from column 000. -/
def Row002From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 116) : Prop := Row002From000Test j = true

theorem Row002From000Tail : ∀ j : Fin 114, Row002From000Claim (indexAfter (n := 116) 2 j) := by
  exact RowCheck326337.sound (fun j : Fin 114 => Row002From000Test (indexAfter (n := 116) 2 j))
    (by checked_rfl)

theorem Row002From000Check : ∀ j : Fin 116, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 116) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v00402;v00344;v01151;v00429;v01232;v01266;v00335;v01193;v00405;v01248;v00354;v00914;v0\
      0438;v00975;v00351;v00910;v00414;v00947;v00961;v01490;v01646;v01646;v01567;v01627;v01567\
      \x3bv00341;v01189;v00432;v01223;v00341;v01147;v00408;v01244;v01263;v02075;v02171;v02191;\
      v02071;v02155;v02187;v01563;v01642;v01486;v01623;v01560;v01639;v02315;v02378;v02378;v023\
      11;v02364;v02311;v02375;v00339;v01870;v00427;v01888;v00333;v01867;v00403;v01835;v01851;v\
      02575;v02685;v02669;v02651;v02630;v02706;v02440;v02480;v02437;v02423;v02452;v02464;v0282\
      9;v02989;v02968;v02949;v02934;v02846;v03010;v02642;v02676;v02566;v02621;v02663;v02697;v0\
      3132;v03249;v03182;v03129;v03221;v03179;v03237;v02946;v02980;v02820;v02925;v02843;v02959\
      \x3bv03001;v03378;v03495;v03428;v03375;v03467;v03310;v03425;v03483;v00338;v00426;v00332;\
      v00402"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00402/EN.Certificate.RowMoves326337.m1;v00344/EN.Certificate.RowMoves326337.m0;v01151\
      /EN.Certificate.RowMoves326337.m3;v00429/EN.Certificate.RowMoves326337.m1;v01232/EN.Cert\
      ificate.RowMoves326337.m2;v01266/EN.Certificate.RowMoves326337.m3;v00335/EN.Certificate.\
      RowMoves326337.m1;v01193/EN.Certificate.RowMoves326337.m3;v00405/EN.Certificate.RowMoves\
      326337.m1;v01248/EN.Certificate.RowMoves326337.m3;v00354/EN.Certificate.RowMoves326337.m\
      0;v00914/EN.Certificate.RowMoves326337.m4;v00438/EN.Certificate.RowMoves326337.m1;v00975\
      /EN.Certificate.RowMoves326337.m6;v00351/EN.Certificate.RowMoves326337.m1;v00910/EN.Cert\
      ificate.RowMoves326337.m6;v00414/EN.Certificate.RowMoves326337.m1;v00947/EN.Certificate.\
      RowMoves326337.m6;v00961/EN.Certificate.RowMoves326337.m6;v01490/EN.Certificate.RowMoves\
      326337.m8;v01646/EN.Certificate.RowMoves326337.m8;v01646/EN.Certificate.RowMoves326337.m\
      9;v01567/EN.Certificate.RowMoves326337.m8;v01627/EN.Certificate.RowMoves326337.m8;v01567\
      /EN.Certificate.RowMoves326337.m9;v00341/EN.Certificate.RowMoves326337.m0;v01189/EN.Cert\
      ificate.RowMoves326337.m10;v00432/EN.Certificate.RowMoves326337.m0;v01223/EN.Certificate\
      .RowMoves326337.m11;v00341/EN.Certificate.RowMoves326337.m1;v01147/EN.Certificate.RowMov\
      es326337.m10;v00408/EN.Certificate.RowMoves326337.m0;v01244/EN.Certificate.RowMoves32633\
      7.m10;v01263/EN.Certificate.RowMoves326337.m10;v02075/EN.Certificate.RowMoves326337.m12;\
      v02171/EN.Certificate.RowMoves326337.m13;v02191/EN.Certificate.RowMoves326337.m12;v02071\
      /EN.Certificate.RowMoves326337.m13;v02155/EN.Certificate.RowMoves326337.m13;v02187/EN.Ce\
      rtificate.RowMoves326337.m13;v01563/EN.Certificate.RowMoves326337.m14;v01642/EN.Certific\
      ate.RowMoves326337.m14;v01486/EN.Certificate.RowMoves326337.m15;v01623/EN.Certificate.Ro\
      wMoves326337.m15;v01560/EN.Certificate.RowMoves326337.m15;v01639/EN.Certificate.RowMoves\
      326337.m15;v02315/EN.Certificate.RowMoves326337.m16;v02378/EN.Certificate.RowMoves326337\
      .m18;v02378/EN.Certificate.RowMoves326337.m19;v02311/EN.Certificate.RowMoves326337.m20;v\
      02364/EN.Certificate.RowMoves326337.m21;v02311/EN.Certificate.RowMoves326337.m21;v02375/\
      EN.Certificate.RowMoves326337.m21;v00339/EN.Certificate.RowMoves326337.m0;v01870/EN.Cert\
      ificate.RowMoves326337.m22;v00427/EN.Certificate.RowMoves326337.m1;v01888/EN.Certificate\
      .RowMoves326337.m23;v00333/EN.Certificate.RowMoves326337.m1;v01867/EN.Certificate.RowMov\
      es326337.m23;v00403/EN.Certificate.RowMoves326337.m1;v01835/EN.Certificate.RowMoves32633\
      7.m23;v01851/EN.Certificate.RowMoves326337.m23;v02575/EN.Certificate.RowMoves326337.m25;\
      v02685/EN.Certificate.RowMoves326337.m25;v02669/EN.Certificate.RowMoves326337.m25;v02651\
      /EN.Certificate.RowMoves326337.m25;v02630/EN.Certificate.RowMoves326337.m25;v02706/EN.Ce\
      rtificate.RowMoves326337.m25;v02440/EN.Certificate.RowMoves326337.m27;v02480/EN.Certific\
      ate.RowMoves326337.m29;v02437/EN.Certificate.RowMoves326337.m31;v02423/EN.Certificate.Ro\
      wMoves326337.m29;v02452/EN.Certificate.RowMoves326337.m29;v02464/EN.Certificate.RowMoves\
      326337.m29;v02829/EN.Certificate.RowMoves326337.m33;v02989/EN.Certificate.RowMoves326337\
      .m33;v02968/EN.Certificate.RowMoves326337.m33;v02949/EN.Certificate.RowMoves326337.m34;v\
      02934/EN.Certificate.RowMoves326337.m33;v02846/EN.Certificate.RowMoves326337.m34;v03010/\
      EN.Certificate.RowMoves326337.m33;v02642/EN.Certificate.RowMoves326337.m35;v02676/EN.Cer\
      tificate.RowMoves326337.m35;v02566/EN.Certificate.RowMoves326337.m35;v02621/EN.Certifica\
      te.RowMoves326337.m35;v02663/EN.Certificate.RowMoves326337.m35;v02697/EN.Certificate.Row\
      Moves326337.m35;v03132/EN.Certificate.RowMoves326337.m37;v03249/EN.Certificate.RowMoves3\
      26337.m39;v03182/EN.Certificate.RowMoves326337.m38;v03129/EN.Certificate.RowMoves326337.\
      m39;v03221/EN.Certificate.RowMoves326337.m39;v03179/EN.Certificate.RowMoves326337.m40;v0\
      3237/EN.Certificate.RowMoves326337.m39;v02946/EN.Certificate.RowMoves326337.m42;v02980/E\
      N.Certificate.RowMoves326337.m42;v02820/EN.Certificate.RowMoves326337.m42;v02925/EN.Cert\
      ificate.RowMoves326337.m42;v02843/EN.Certificate.RowMoves326337.m41;v02959/EN.Certificat\
      e.RowMoves326337.m42;v03001/EN.Certificate.RowMoves326337.m42;v03378/EN.Certificate.RowM\
      oves326337.m43;v03495/EN.Certificate.RowMoves326337.m45;v03428/EN.Certificate.RowMoves32\
      6337.m44;v03375/EN.Certificate.RowMoves326337.m45;v03467/EN.Certificate.RowMoves326337.m\
      45;v03310/EN.Certificate.RowMoves326337.m45;v03425/EN.Certificate.RowMoves326337.m46;v03\
      483/EN.Certificate.RowMoves326337.m45;v00338/EN.Certificate.RowMoves326337.m0;v00426/EN.\
      Certificate.RowMoves326337.m1;v00332/EN.Certificate.RowMoves326337.m1;v00402/EN.Certific\
      ate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 003 from column 000. -/
def Row003From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 116) : Prop := Row003From000Test j = true

theorem Row003From000Tail : ∀ j : Fin 113, Row003From000Claim (indexAfter (n := 116) 3 j) := by
  exact RowCheck326337.sound (fun j : Fin 113 => Row003From000Test (indexAfter (n := 116) 3 j))
    (by checked_rfl)

theorem Row003From000Check : ∀ j : Fin 116, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 116) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows000From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00288;v01118;v00382;v01140;v01161;v00313;v01134;v00347;v01155;v00298;v00886;v00392;v\
      00935;v00322;v00898;v00357;v00918;v00918;v01456;v01513;v01513;v01476;v01493;v01476;v0028\
      7;v01171;v00381;v01210;v00316;v01129;v00346;v01192;v01226;v02042;v02100;v02121;v02058;v0\
      2079;v02142;v01529;v01587;v01471;v01566;v01546;v01608;v02286;v02338;v02338;v02301;v02318\
      \x3bv02301;v02355;v00286;v01963;v00380;v02000;v00312;v01980;v00345;v01873;v01926;v02563;\
      v02606;v02585;v02600;v02579;v02618;v02430;v02471;v02451;v02443;v02443;v02487;v02799;v028\
      96;v02875;v02854;v02833;v02813;v02917;v02719;v02740;v02588;v02643;v02677;v02753;v03098;v\
      03206;v03156;v03115;v03135;v03168;v03185;v02929;v03005;v02842;v02947;v02824;v02963;v0298\
      4;v03344;v03452;v03402;v03361;v03381;v03295;v03414;v03431;v00285;v00379;v00311;v00344"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00288/EN.Certificate.RowMoves326337.m0;v01118/EN.Certificate.RowMoves326337.m3;v0038\
      2/EN.Certificate.RowMoves326337.m0;v01140/EN.Certificate.RowMoves326337.m2;v01161/EN.Cer\
      tificate.RowMoves326337.m2;v00313/EN.Certificate.RowMoves326337.m1;v01134/EN.Certificate\
      .RowMoves326337.m3;v00347/EN.Certificate.RowMoves326337.m0;v01155/EN.Certificate.RowMove\
      s326337.m3;v00298/EN.Certificate.RowMoves326337.m0;v00886/EN.Certificate.RowMoves326337.\
      m4;v00392/EN.Certificate.RowMoves326337.m0;v00935/EN.Certificate.RowMoves326337.m4;v0032\
      2/EN.Certificate.RowMoves326337.m1;v00898/EN.Certificate.RowMoves326337.m6;v00357/EN.Cer\
      tificate.RowMoves326337.m0;v00918/EN.Certificate.RowMoves326337.m4;v00918/EN.Certificate\
      .RowMoves326337.m5;v01456/EN.Certificate.RowMoves326337.m8;v01513/EN.Certificate.RowMove\
      s326337.m8;v01513/EN.Certificate.RowMoves326337.m9;v01476/EN.Certificate.RowMoves326337.\
      m8;v01493/EN.Certificate.RowMoves326337.m8;v01476/EN.Certificate.RowMoves326337.m9;v0028\
      7/EN.Certificate.RowMoves326337.m0;v01171/EN.Certificate.RowMoves326337.m10;v00381/EN.Ce\
      rtificate.RowMoves326337.m0;v01210/EN.Certificate.RowMoves326337.m10;v00316/EN.Certifica\
      te.RowMoves326337.m1;v01129/EN.Certificate.RowMoves326337.m10;v00346/EN.Certificate.RowM\
      oves326337.m0;v01192/EN.Certificate.RowMoves326337.m10;v01226/EN.Certificate.RowMoves326\
      337.m10;v02042/EN.Certificate.RowMoves326337.m12;v02100/EN.Certificate.RowMoves326337.m1\
      2;v02121/EN.Certificate.RowMoves326337.m12;v02058/EN.Certificate.RowMoves326337.m13;v020\
      79/EN.Certificate.RowMoves326337.m12;v02142/EN.Certificate.RowMoves326337.m12;v01529/EN.\
      Certificate.RowMoves326337.m14;v01587/EN.Certificate.RowMoves326337.m14;v01471/EN.Certif\
      icate.RowMoves326337.m14;v01566/EN.Certificate.RowMoves326337.m14;v01546/EN.Certificate.\
      RowMoves326337.m15;v01608/EN.Certificate.RowMoves326337.m14;v02286/EN.Certificate.RowMov\
      es326337.m16;v02338/EN.Certificate.RowMoves326337.m16;v02338/EN.Certificate.RowMoves3263\
      37.m17;v02301/EN.Certificate.RowMoves326337.m18;v02318/EN.Certificate.RowMoves326337.m16\
      \x3bv02301/EN.Certificate.RowMoves326337.m19;v02355/EN.Certificate.RowMoves326337.m16;v0\
      0286/EN.Certificate.RowMoves326337.m0;v01963/EN.Certificate.RowMoves326337.m22;v00380/EN\
      .Certificate.RowMoves326337.m0;v02000/EN.Certificate.RowMoves326337.m22;v00312/EN.Certif\
      icate.RowMoves326337.m1;v01980/EN.Certificate.RowMoves326337.m23;v00345/EN.Certificate.R\
      owMoves326337.m0;v01873/EN.Certificate.RowMoves326337.m22;v01926/EN.Certificate.RowMoves\
      326337.m22;v02563/EN.Certificate.RowMoves326337.m25;v02606/EN.Certificate.RowMoves326337\
      .m24;v02585/EN.Certificate.RowMoves326337.m24;v02600/EN.Certificate.RowMoves326337.m25;v\
      02579/EN.Certificate.RowMoves326337.m25;v02618/EN.Certificate.RowMoves326337.m25;v02430/\
      EN.Certificate.RowMoves326337.m26;v02471/EN.Certificate.RowMoves326337.m26;v02451/EN.Cer\
      tificate.RowMoves326337.m31;v02443/EN.Certificate.RowMoves326337.m27;v02443/EN.Certifica\
      te.RowMoves326337.m28;v02487/EN.Certificate.RowMoves326337.m26;v02799/EN.Certificate.Row\
      Moves326337.m33;v02896/EN.Certificate.RowMoves326337.m33;v02875/EN.Certificate.RowMoves3\
      26337.m33;v02854/EN.Certificate.RowMoves326337.m33;v02833/EN.Certificate.RowMoves326337.\
      m33;v02813/EN.Certificate.RowMoves326337.m34;v02917/EN.Certificate.RowMoves326337.m33;v0\
      2719/EN.Certificate.RowMoves326337.m35;v02740/EN.Certificate.RowMoves326337.m35;v02588/E\
      N.Certificate.RowMoves326337.m35;v02643/EN.Certificate.RowMoves326337.m35;v02677/EN.Cert\
      ificate.RowMoves326337.m36;v02753/EN.Certificate.RowMoves326337.m35;v03098/EN.Certificat\
      e.RowMoves326337.m37;v03206/EN.Certificate.RowMoves326337.m37;v03156/EN.Certificate.RowM\
      oves326337.m37;v03115/EN.Certificate.RowMoves326337.m39;v03135/EN.Certificate.RowMoves32\
      6337.m37;v03168/EN.Certificate.RowMoves326337.m40;v03185/EN.Certificate.RowMoves326337.m\
      37;v02929/EN.Certificate.RowMoves326337.m41;v03005/EN.Certificate.RowMoves326337.m41;v02\
      842/EN.Certificate.RowMoves326337.m42;v02947/EN.Certificate.RowMoves326337.m42;v02824/EN\
      .Certificate.RowMoves326337.m41;v02963/EN.Certificate.RowMoves326337.m41;v02984/EN.Certi\
      ficate.RowMoves326337.m41;v03344/EN.Certificate.RowMoves326337.m43;v03452/EN.Certificate\
      .RowMoves326337.m43;v03402/EN.Certificate.RowMoves326337.m43;v03361/EN.Certificate.RowMo\
      ves326337.m45;v03381/EN.Certificate.RowMoves326337.m43;v03295/EN.Certificate.RowMoves326\
      337.m43;v03414/EN.Certificate.RowMoves326337.m46;v03431/EN.Certificate.RowMoves326337.m4\
      3;v00285/EN.Certificate.RowMoves326337.m0;v00379/EN.Certificate.RowMoves326337.m0;v00311\
      /EN.Certificate.RowMoves326337.m1;v00344/EN.Certificate.RowMoves326337.m0"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 004 from column 000. -/
def Row004From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 116) : Prop := Row004From000Test j = true

theorem Row004From000Tail : ∀ j : Fin 112, Row004From000Claim (indexAfter (n := 116) 4 j) := by
  exact RowCheck326337.sound (fun j : Fin 112 => Row004From000Test (indexAfter (n := 116) 4 j))
    (by checked_rfl)

theorem Row004From000Check : ∀ j : Fin 116, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 116) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v03972 v06073;v01140;v03978 v06098;v03985 v06092;v01134;v03991 v06079;v01155;v03997 \
      v06085;v01119;v03971 v05495;v01139;v03990 v05530;v01139;v03977 v05509;v01160;v03984 v055\
      16;v03984 v05502;v04258 v06408;v04265 v06450;v04265 v06436;v04264 v06422;v04270 v06429;v\
      04264 v06415;v01117;v04908 v08232;v01138;v04913 v08251;v01133;v04912 v08237;v01154;v0491\
      9 v08244;v04925 v08265;v05219 v08661;v05226 v08689;v05233 v08682;v05247 v08668;v05254 v0\
      8675;v05261 v08703;v05218 v08342;v05246 v08369;v05225 v08355;v05239 v08362;v05232 v08348\
      \x3bv05260 v08383;v05887 v08913;v05894 v08947;v05894 v08940;v05893 v08926;v05899 v08933;\
      v05893 v08919;v05904 v08961;v01115;v05072 v09512;v01137;v05079 v09526;v01131;v05107 v095\
      25;v01152;v05093 v09518;v05100 v09533;v05496 v09618;v05510 v09637;v05503 v09623;v05531 v\
      09651;v05524 v09644;v05538 v09658;v06074 v09617;v06080 v09650;v06099 v09636;v06093 v0962\
      9;v06093 v09622;v06105 v09664;v06409 v10220;v06423 v10239;v06416 v10225;v06451 v10238;v0\
      6444 v10231;v06437 v10224;v06458 v10246;v08233 v10357;v08238 v10364;v08252 v10363;v0825\
      9 v10370;v08266 v10291;v08273 v10324;v08343 v10626;v08356 v10633;v08349 v10444;v08370 v1\
      0647;v08377 v10654;v08384 v10500;v08391 v10549;v08662 v10625;v08669 v10646;v08690 v10632\
      \x3bv08697 v10639;v08683 v10443;v08704 v10499;v08711 v10590;v08914 v10875;v08927 v10882;\
      v08920 v10764;v08948 v10881;v08955 v10888;v08941 v10763;v08962 v10809;v08969 v10842;v011\
      14;v01135;v01130;v01151"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v03972/EN.Certificate.RowMoves326337.m47 v06073/EN.Certificate.RowMoves326337.m78;v0\
      1140/EN.Certificate.RowMoves326337.m2;v03978/EN.Certificate.RowMoves326337.m47 v06098/EN\
      .Certificate.RowMoves326337.m78;v03985/EN.Certificate.RowMoves326337.m48 v06092/EN.Certi\
      ficate.RowMoves326337.m79;v01134/EN.Certificate.RowMoves326337.m3;v03991/EN.Certificate.\
      RowMoves326337.m47 v06079/EN.Certificate.RowMoves326337.m78;v01155/EN.Certificate.RowMov\
      es326337.m3;v03997/EN.Certificate.RowMoves326337.m47 v06085/EN.Certificate.RowMoves32633\
      7.m78;v01119/EN.Certificate.RowMoves326337.m3;v03971/EN.Certificate.RowMoves326337.m49 v\
      05495/EN.Certificate.RowMoves326337.m80;v01139/EN.Certificate.RowMoves326337.m2;v03990/E\
      N.Certificate.RowMoves326337.m49 v05530/EN.Certificate.RowMoves326337.m80;v01139/EN.Cert\
      ificate.RowMoves326337.m3;v03977/EN.Certificate.RowMoves326337.m49 v05509/EN.Certificate\
      .RowMoves326337.m80;v01160/EN.Certificate.RowMoves326337.m3;v03984/EN.Certificate.RowMov\
      es326337.m49 v05516/EN.Certificate.RowMoves326337.m80;v03984/EN.Certificate.RowMoves3263\
      37.m50 v05502/EN.Certificate.RowMoves326337.m80;v04258/EN.Certificate.RowMoves326337.m5\
      3 v06408/EN.Certificate.RowMoves326337.m81;v04265/EN.Certificate.RowMoves326337.m51 v064\
      50/EN.Certificate.RowMoves326337.m81;v04265/EN.Certificate.RowMoves326337.m52 v06436/EN.\
      Certificate.RowMoves326337.m81;v04264/EN.Certificate.RowMoves326337.m53 v06422/EN.Certif\
      icate.RowMoves326337.m81;v04270/EN.Certificate.RowMoves326337.m53 v06429/EN.Certificate.\
      RowMoves326337.m81;v04264/EN.Certificate.RowMoves326337.m54 v06415/EN.Certificate.RowMov\
      es326337.m81;v01117/EN.Certificate.RowMoves326337.m3;v04908/EN.Certificate.RowMoves32633\
      7.m56 v08232/EN.Certificate.RowMoves326337.m82;v01138/EN.Certificate.RowMoves326337.m2;v\
      04913/EN.Certificate.RowMoves326337.m55 v08251/EN.Certificate.RowMoves326337.m82;v01133/\
      EN.Certificate.RowMoves326337.m3;v04912/EN.Certificate.RowMoves326337.m58 v08237/EN.Cert\
      ificate.RowMoves326337.m83;v01154/EN.Certificate.RowMoves326337.m3;v04919/EN.Certificate\
      .RowMoves326337.m56 v08244/EN.Certificate.RowMoves326337.m82;v04925/EN.Certificate.RowMo\
      ves326337.m56 v08265/EN.Certificate.RowMoves326337.m82;v05219/EN.Certificate.RowMoves326\
      337.m60 v08661/EN.Certificate.RowMoves326337.m84;v05226/EN.Certificate.RowMoves326337.m6\
      0 v08689/EN.Certificate.RowMoves326337.m84;v05233/EN.Certificate.RowMoves326337.m60 v086\
      82/EN.Certificate.RowMoves326337.m84;v05247/EN.Certificate.RowMoves326337.m60 v08668/EN.\
      Certificate.RowMoves326337.m84;v05254/EN.Certificate.RowMoves326337.m60 v08675/EN.Certif\
      icate.RowMoves326337.m84;v05261/EN.Certificate.RowMoves326337.m60 v08703/EN.Certificate.\
      RowMoves326337.m84;v05218/EN.Certificate.RowMoves326337.m61 v08342/EN.Certificate.RowMov\
      es326337.m85;v05246/EN.Certificate.RowMoves326337.m61 v08369/EN.Certificate.RowMoves3263\
      37.m85;v05225/EN.Certificate.RowMoves326337.m61 v08355/EN.Certificate.RowMoves326337.m85\
      \x3bv05239/EN.Certificate.RowMoves326337.m61 v08362/EN.Certificate.RowMoves326337.m85;v0\
      5232/EN.Certificate.RowMoves326337.m61 v08348/EN.Certificate.RowMoves326337.m86;v05260/E\
      N.Certificate.RowMoves326337.m61 v08383/EN.Certificate.RowMoves326337.m85;v05887/EN.Cert\
      ificate.RowMoves326337.m64 v08913/EN.Certificate.RowMoves326337.m87;v05894/EN.Certificat\
      e.RowMoves326337.m62 v08947/EN.Certificate.RowMoves326337.m87;v05894/EN.Certificate.RowM\
      oves326337.m63 v08940/EN.Certificate.RowMoves326337.m87;v05893/EN.Certificate.RowMoves32\
      6337.m64 v08926/EN.Certificate.RowMoves326337.m87;v05899/EN.Certificate.RowMoves326337.m\
      64 v08933/EN.Certificate.RowMoves326337.m87;v05893/EN.Certificate.RowMoves326337.m65 v08\
      919/EN.Certificate.RowMoves326337.m88;v05904/EN.Certificate.RowMoves326337.m64 v08961/EN\
      .Certificate.RowMoves326337.m87;v01115/EN.Certificate.RowMoves326337.m3;v05072/EN.Certif\
      icate.RowMoves326337.m66 v09512/EN.Certificate.RowMoves326337.m90;v01137/EN.Certificate.\
      RowMoves326337.m2;v05079/EN.Certificate.RowMoves326337.m66 v09526/EN.Certificate.RowMove\
      s326337.m89;v01131/EN.Certificate.RowMoves326337.m3;v05107/EN.Certificate.RowMoves326337\
      .m66 v09525/EN.Certificate.RowMoves326337.m90;v01152/EN.Certificate.RowMoves326337.m3;v0\
      5093/EN.Certificate.RowMoves326337.m66 v09518/EN.Certificate.RowMoves326337.m90;v05100/E\
      N.Certificate.RowMoves326337.m66 v09533/EN.Certificate.RowMoves326337.m89;v05496/EN.Cert\
      ificate.RowMoves326337.m67 v09618/EN.Certificate.RowMoves326337.m91;v05510/EN.Certificat\
      e.RowMoves326337.m67 v09637/EN.Certificate.RowMoves326337.m91;v05503/EN.Certificate.RowM\
      oves326337.m67 v09623/EN.Certificate.RowMoves326337.m91;v05531/EN.Certificate.RowMoves32\
      6337.m67 v09651/EN.Certificate.RowMoves326337.m91;v05524/EN.Certificate.RowMoves326337.m\
      67 v09644/EN.Certificate.RowMoves326337.m91;v05538/EN.Certificate.RowMoves326337.m67 v09\
      658/EN.Certificate.RowMoves326337.m91;v06074/EN.Certificate.RowMoves326337.m68 v09617/EN\
      .Certificate.RowMoves326337.m93;v06080/EN.Certificate.RowMoves326337.m68 v09650/EN.Certi\
      ficate.RowMoves326337.m93;v06099/EN.Certificate.RowMoves326337.m68 v09636/EN.Certificate\
      .RowMoves326337.m93;v06093/EN.Certificate.RowMoves326337.m68 v09629/EN.Certificate.RowMo\
      ves326337.m93;v06093/EN.Certificate.RowMoves326337.m69 v09622/EN.Certificate.RowMoves326\
      337.m94;v06105/EN.Certificate.RowMoves326337.m68 v09664/EN.Certificate.RowMoves326337.m9\
      3;v06409/EN.Certificate.RowMoves326337.m70 v10220/EN.Certificate.RowMoves326337.m97;v064\
      23/EN.Certificate.RowMoves326337.m70 v10239/EN.Certificate.RowMoves326337.m95;v06416/EN.\
      Certificate.RowMoves326337.m70 v10225/EN.Certificate.RowMoves326337.m95;v06451/EN.Certif\
      icate.RowMoves326337.m70 v10238/EN.Certificate.RowMoves326337.m97;v06444/EN.Certificate.\
      RowMoves326337.m70 v10231/EN.Certificate.RowMoves326337.m97;v06437/EN.Certificate.RowMov\
      es326337.m70 v10224/EN.Certificate.RowMoves326337.m99;v06458/EN.Certificate.RowMoves3263\
      37.m70 v10246/EN.Certificate.RowMoves326337.m95;v08233/EN.Certificate.RowMoves326337.m7\
      1 v10357/EN.Certificate.RowMoves326337.m102;v08238/EN.Certificate.RowMoves326337.m71 v10\
      364/EN.Certificate.RowMoves326337.m101;v08252/EN.Certificate.RowMoves326337.m71 v10363/E\
      N.Certificate.RowMoves326337.m102;v08259/EN.Certificate.RowMoves326337.m71 v10370/EN.Cer\
      tificate.RowMoves326337.m102;v08266/EN.Certificate.RowMoves326337.m71 v10291/EN.Certific\
      ate.RowMoves326337.m102;v08273/EN.Certificate.RowMoves326337.m71 v10324/EN.Certificate.R\
      owMoves326337.m101;v08343/EN.Certificate.RowMoves326337.m73 v10626/EN.Certificate.RowMov\
      es326337.m103;v08356/EN.Certificate.RowMoves326337.m73 v10633/EN.Certificate.RowMoves326\
      337.m103;v08349/EN.Certificate.RowMoves326337.m73 v10444/EN.Certificate.RowMoves326337.m\
      103;v08370/EN.Certificate.RowMoves326337.m73 v10647/EN.Certificate.RowMoves326337.m103;v\
      08377/EN.Certificate.RowMoves326337.m73 v10654/EN.Certificate.RowMoves326337.m103;v08384\
      /EN.Certificate.RowMoves326337.m73 v10500/EN.Certificate.RowMoves326337.m103;v08391/EN.C\
      ertificate.RowMoves326337.m73 v10549/EN.Certificate.RowMoves326337.m103;v08662/EN.Certif\
      icate.RowMoves326337.m75 v10625/EN.Certificate.RowMoves326337.m104;v08669/EN.Certificate\
      .RowMoves326337.m75 v10646/EN.Certificate.RowMoves326337.m104;v08690/EN.Certificate.RowM\
      oves326337.m75 v10632/EN.Certificate.RowMoves326337.m104;v08697/EN.Certificate.RowMoves3\
      26337.m75 v10639/EN.Certificate.RowMoves326337.m104;v08683/EN.Certificate.RowMoves326337\
      .m75 v10443/EN.Certificate.RowMoves326337.m104;v08704/EN.Certificate.RowMoves326337.m75 \
      v10499/EN.Certificate.RowMoves326337.m104;v08711/EN.Certificate.RowMoves326337.m75 v1059\
      0/EN.Certificate.RowMoves326337.m104;v08914/EN.Certificate.RowMoves326337.m76 v10875/EN.\
      Certificate.RowMoves326337.m106;v08927/EN.Certificate.RowMoves326337.m76 v10882/EN.Certi\
      ficate.RowMoves326337.m105;v08920/EN.Certificate.RowMoves326337.m76 v10764/EN.Certificat\
      e.RowMoves326337.m105;v08948/EN.Certificate.RowMoves326337.m76 v10881/EN.Certificate.Row\
      Moves326337.m106;v08955/EN.Certificate.RowMoves326337.m76 v10888/EN.Certificate.RowMoves\
      326337.m106;v08941/EN.Certificate.RowMoves326337.m76 v10763/EN.Certificate.RowMoves32633\
      7.m106;v08962/EN.Certificate.RowMoves326337.m76 v10809/EN.Certificate.RowMoves326337.m10\
      6;v08969/EN.Certificate.RowMoves326337.m76 v10842/EN.Certificate.RowMoves326337.m105;v01\
      114/EN.Certificate.RowMoves326337.m3;v01135/EN.Certificate.RowMoves326337.m2;v01130/EN.C\
      ertificate.RowMoves326337.m3;v01151/EN.Certificate.RowMoves326337.m3"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 005 from column 000. -/
def Row005From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 116) : Prop := Row005From000Test j = true

theorem Row005From000Tail : ∀ j : Fin 111, Row005From000Claim (indexAfter (n := 116) 5 j) := by
  exact RowCheck326337.sound (fun j : Fin 111 => Row005From000Test (indexAfter (n := 116) 5 j))
    (by checked_rfl)

theorem Row005From000Check : ∀ j : Fin 116, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 116) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows000From000

end
