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



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00455;v01182;v01203;v00372;v01215;v00431;v01237;v00392;v00935;v00464;v00991;v00388\
      \x3bv00931;v00440;v00978;v00978;v01513;v01671;v01688;v01592;v01650;v01613;v00381;v01210;\
      v00458;v01171;v00378;v01129;v00434;v01226;v01192;v02100;v02211;v02232;v02095;v02174;v022\
      27;v01587;v01666;v01508;v01645;v01604;v01683;v02338;v02397;v02414;v02333;v02381;v02350;v\
      02409;v00380;v02000;v00454;v02017;v00371;v01996;v00430;v01890;v01943;v02606;v02737;v0266\
      1;v02749;v02689;v02771;v02471;v02495;v02463;v02482;v02482;v02507;v02896;v03069;v03048;v0\
      3009;v02993;v02912;v03083;v02740;v02719;v02588;v02677;v02643;v02753;v03206;v03267;v03206\
      \x3bv03202;v03251;v03202;v03251;v03005;v03057;v02884;v02981;v02908;v03036;v03078;v03452;\
      v03513;v03452;v03448;v03497;v03328;v03448;v03497;v00379;v00453;v00370;v00429"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00455/EN.Certificate.RowMoves326337.m1;v01182/EN.Certificate.RowMoves326337.m2;v01\
      203/EN.Certificate.RowMoves326337.m2;v00372/EN.Certificate.RowMoves326337.m1;v01215/EN.C\
      ertificate.RowMoves326337.m3;v00431/EN.Certificate.RowMoves326337.m1;v01237/EN.Certifica\
      te.RowMoves326337.m2;v00392/EN.Certificate.RowMoves326337.m0;v00935/EN.Certificate.RowMo\
      ves326337.m4;v00464/EN.Certificate.RowMoves326337.m1;v00991/EN.Certificate.RowMoves32633\
      7.m6;v00388/EN.Certificate.RowMoves326337.m1;v00931/EN.Certificate.RowMoves326337.m6;v00\
      440/EN.Certificate.RowMoves326337.m1;v00978/EN.Certificate.RowMoves326337.m6;v00978/EN.C\
      ertificate.RowMoves326337.m7;v01513/EN.Certificate.RowMoves326337.m8;v01671/EN.Certifica\
      te.RowMoves326337.m8;v01688/EN.Certificate.RowMoves326337.m8;v01592/EN.Certificate.RowMo\
      ves326337.m8;v01650/EN.Certificate.RowMoves326337.m8;v01613/EN.Certificate.RowMoves32633\
      7.m9;v00381/EN.Certificate.RowMoves326337.m0;v01210/EN.Certificate.RowMoves326337.m10;v0\
      0458/EN.Certificate.RowMoves326337.m1;v01171/EN.Certificate.RowMoves326337.m11;v00378/EN\
      .Certificate.RowMoves326337.m1;v01129/EN.Certificate.RowMoves326337.m11;v00434/EN.Certif\
      icate.RowMoves326337.m1;v01226/EN.Certificate.RowMoves326337.m11;v01192/EN.Certificate.R\
      owMoves326337.m11;v02100/EN.Certificate.RowMoves326337.m12;v02211/EN.Certificate.RowMove\
      s326337.m13;v02232/EN.Certificate.RowMoves326337.m12;v02095/EN.Certificate.RowMoves32633\
      7.m13;v02174/EN.Certificate.RowMoves326337.m13;v02227/EN.Certificate.RowMoves326337.m13;\
      v01587/EN.Certificate.RowMoves326337.m14;v01666/EN.Certificate.RowMoves326337.m14;v01508\
      /EN.Certificate.RowMoves326337.m14;v01645/EN.Certificate.RowMoves326337.m14;v01604/EN.Ce\
      rtificate.RowMoves326337.m15;v01683/EN.Certificate.RowMoves326337.m15;v02338/EN.Certific\
      ate.RowMoves326337.m16;v02397/EN.Certificate.RowMoves326337.m18;v02414/EN.Certificate.Ro\
      wMoves326337.m16;v02333/EN.Certificate.RowMoves326337.m18;v02381/EN.Certificate.RowMoves\
      326337.m18;v02350/EN.Certificate.RowMoves326337.m21;v02409/EN.Certificate.RowMoves326337\
      .m20;v00380/EN.Certificate.RowMoves326337.m0;v02000/EN.Certificate.RowMoves326337.m22;v0\
      0454/EN.Certificate.RowMoves326337.m1;v02017/EN.Certificate.RowMoves326337.m23;v00371/EN\
      .Certificate.RowMoves326337.m1;v01996/EN.Certificate.RowMoves326337.m23;v00430/EN.Certif\
      icate.RowMoves326337.m1;v01890/EN.Certificate.RowMoves326337.m23;v01943/EN.Certificate.R\
      owMoves326337.m23;v02606/EN.Certificate.RowMoves326337.m24;v02737/EN.Certificate.RowMove\
      s326337.m24;v02661/EN.Certificate.RowMoves326337.m24;v02749/EN.Certificate.RowMoves32633\
      7.m25;v02689/EN.Certificate.RowMoves326337.m25;v02771/EN.Certificate.RowMoves326337.m24;\
      v02471/EN.Certificate.RowMoves326337.m26;v02495/EN.Certificate.RowMoves326337.m31;v02463\
      /EN.Certificate.RowMoves326337.m31;v02482/EN.Certificate.RowMoves326337.m29;v02482/EN.Ce\
      rtificate.RowMoves326337.m30;v02507/EN.Certificate.RowMoves326337.m31;v02896/EN.Certific\
      ate.RowMoves326337.m33;v03069/EN.Certificate.RowMoves326337.m33;v03048/EN.Certificate.Ro\
      wMoves326337.m33;v03009/EN.Certificate.RowMoves326337.m34;v02993/EN.Certificate.RowMoves\
      326337.m33;v02912/EN.Certificate.RowMoves326337.m34;v03083/EN.Certificate.RowMoves326337\
      .m34;v02740/EN.Certificate.RowMoves326337.m35;v02719/EN.Certificate.RowMoves326337.m36;v\
      02588/EN.Certificate.RowMoves326337.m36;v02677/EN.Certificate.RowMoves326337.m35;v02643/\
      EN.Certificate.RowMoves326337.m36;v02753/EN.Certificate.RowMoves326337.m36;v03206/EN.Cer\
      tificate.RowMoves326337.m37;v03267/EN.Certificate.RowMoves326337.m39;v03206/EN.Certifica\
      te.RowMoves326337.m38;v03202/EN.Certificate.RowMoves326337.m39;v03251/EN.Certificate.Row\
      Moves326337.m39;v03202/EN.Certificate.RowMoves326337.m40;v03251/EN.Certificate.RowMoves3\
      26337.m40;v03005/EN.Certificate.RowMoves326337.m41;v03057/EN.Certificate.RowMoves326337.\
      m42;v02884/EN.Certificate.RowMoves326337.m42;v02981/EN.Certificate.RowMoves326337.m42;v0\
      2908/EN.Certificate.RowMoves326337.m41;v03036/EN.Certificate.RowMoves326337.m42;v03078/E\
      N.Certificate.RowMoves326337.m42;v03452/EN.Certificate.RowMoves326337.m43;v03513/EN.Cert\
      ificate.RowMoves326337.m45;v03452/EN.Certificate.RowMoves326337.m44;v03448/EN.Certificat\
      e.RowMoves326337.m45;v03497/EN.Certificate.RowMoves326337.m45;v03328/EN.Certificate.RowM\
      oves326337.m45;v03448/EN.Certificate.RowMoves326337.m46;v03497/EN.Certificate.RowMoves32\
      6337.m46;v00379/EN.Certificate.RowMoves326337.m0;v00453/EN.Certificate.RowMoves326337.m1\
      \x3bv00370/EN.Certificate.RowMoves326337.m1;v00429/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 006 from column 000. -/
def Row006From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 116) : Prop := Row006From000Test j = true

theorem Row006From000Tail : ∀ j : Fin 110, Row006From000Claim (indexAfter (n := 116) 6 j) := by
  exact RowCheck326337.sound (fun j : Fin 110 => Row006From000Test (indexAfter (n := 116) 6 j))
    (by checked_rfl)

theorem Row006From000Check : ∀ j : Fin 116, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 116) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v04003 v06193;v04010 v06180;v01215;v04016 v06129;v01237;v04022 v06154;v01139;v0399\
      0 v05530;v01181;v04054 v05670;v01216;v04015 v05607;v01236;v04041 v05635;v04041 v05572;v0\
      4265 v06450;v04278 v06639;v04284 v06604;v04296 v06541;v04307 v06576;v04300 v06499;v01138\
      \x3bv04913 v08251;v01180;v04908 v08299;v01214;v04912 v08249;v01235;v04925 v08282;v04919 \
      v08304;v05226 v08689;v05268 v08843;v05275 v08815;v05289 v08738;v05296 v08780;v05303 v088\
      57;v05246 v08369;v05372 v08443;v05288 v08409;v05351 v08429;v05323 v08382;v05386 v08456;v\
      05894 v08947;v05911 v09053;v05917 v09039;v05929 v08993;v05940 v09019;v05933 v08960;v0594\
      7 v09066;v01137;v05079 v09526;v01179;v05114 v09580;v01212;v05142 v09585;v01234;v05128 v0\
      9558;v05135 v09592;v05510 v09637;v05587 v09672;v05552 v09630;v05608 v09705;v05601 v09698\
      \x3bv05615 v09684;v06080 v09650;v06111 v09737;v06130 v09703;v06124 v09690;v06124 v09663;\
      v06136 v09742;v06423 v10239;v06514 v10253;v06472 v10232;v06542 v10274;v06535 v10269;v065\
      28 v10244;v06549 v10263;v08238 v10364;v08233 v10378;v08252 v10390;v08266 v10397;v08259 v\
      10298;v08273 v10331;v08356 v10633;v08397 v10661;v08356 v10451;v08410 v10675;v08417 v1068\
      2;v08410 v10507;v08417 v10556;v08669 v10646;v08718 v10709;v08739 v10674;v08746 v10695;v0\
      8732 v10464;v08753 v10520;v08760 v10611;v08927 v10882;v08975 v10896;v08927 v10771;v0899\
      4 v10908;v09001 v10915;v08987 v10784;v08994 v10816;v09001 v10849;v01135;v01177;v01211;v0\
      1232"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v04003/EN.Certificate.RowMoves326337.m47 v06193/EN.Certificate.RowMoves326337.m78;\
      v04010/EN.Certificate.RowMoves326337.m48 v06180/EN.Certificate.RowMoves326337.m79;v01215\
      /EN.Certificate.RowMoves326337.m3;v04016/EN.Certificate.RowMoves326337.m47 v06129/EN.Cer\
      tificate.RowMoves326337.m78;v01237/EN.Certificate.RowMoves326337.m2;v04022/EN.Certificat\
      e.RowMoves326337.m47 v06154/EN.Certificate.RowMoves326337.m78;v01139/EN.Certificate.RowM\
      oves326337.m2;v03990/EN.Certificate.RowMoves326337.m49 v05530/EN.Certificate.RowMoves326\
      337.m80;v01181/EN.Certificate.RowMoves326337.m2;v04054/EN.Certificate.RowMoves326337.m4\
      9 v05670/EN.Certificate.RowMoves326337.m80;v01216/EN.Certificate.RowMoves326337.m3;v0401\
      5/EN.Certificate.RowMoves326337.m49 v05607/EN.Certificate.RowMoves326337.m80;v01236/EN.C\
      ertificate.RowMoves326337.m2;v04041/EN.Certificate.RowMoves326337.m49 v05635/EN.Certific\
      ate.RowMoves326337.m80;v04041/EN.Certificate.RowMoves326337.m50 v05572/EN.Certificate.Ro\
      wMoves326337.m80;v04265/EN.Certificate.RowMoves326337.m51 v06450/EN.Certificate.RowMoves\
      326337.m81;v04278/EN.Certificate.RowMoves326337.m51 v06639/EN.Certificate.RowMoves326337\
      .m81;v04284/EN.Certificate.RowMoves326337.m51 v06604/EN.Certificate.RowMoves326337.m81;v\
      04296/EN.Certificate.RowMoves326337.m53 v06541/EN.Certificate.RowMoves326337.m81;v04307/\
      EN.Certificate.RowMoves326337.m51 v06576/EN.Certificate.RowMoves326337.m81;v04300/EN.Cer\
      tificate.RowMoves326337.m54 v06499/EN.Certificate.RowMoves326337.m81;v01138/EN.Certifica\
      te.RowMoves326337.m2;v04913/EN.Certificate.RowMoves326337.m55 v08251/EN.Certificate.RowM\
      oves326337.m82;v01180/EN.Certificate.RowMoves326337.m2;v04908/EN.Certificate.RowMoves326\
      337.m57 v08299/EN.Certificate.RowMoves326337.m83;v01214/EN.Certificate.RowMoves326337.m3\
      \x3bv04912/EN.Certificate.RowMoves326337.m59 v08249/EN.Certificate.RowMoves326337.m83;v0\
      1235/EN.Certificate.RowMoves326337.m2;v04925/EN.Certificate.RowMoves326337.m57 v08282/EN\
      .Certificate.RowMoves326337.m83;v04919/EN.Certificate.RowMoves326337.m57 v08304/EN.Certi\
      ficate.RowMoves326337.m83;v05226/EN.Certificate.RowMoves326337.m60 v08689/EN.Certificate\
      .RowMoves326337.m84;v05268/EN.Certificate.RowMoves326337.m60 v08843/EN.Certificate.RowMo\
      ves326337.m84;v05275/EN.Certificate.RowMoves326337.m60 v08815/EN.Certificate.RowMoves326\
      337.m84;v05289/EN.Certificate.RowMoves326337.m60 v08738/EN.Certificate.RowMoves326337.m8\
      4;v05296/EN.Certificate.RowMoves326337.m60 v08780/EN.Certificate.RowMoves326337.m84;v053\
      03/EN.Certificate.RowMoves326337.m60 v08857/EN.Certificate.RowMoves326337.m84;v05246/EN.\
      Certificate.RowMoves326337.m61 v08369/EN.Certificate.RowMoves326337.m85;v05372/EN.Certif\
      icate.RowMoves326337.m61 v08443/EN.Certificate.RowMoves326337.m85;v05288/EN.Certificate.\
      RowMoves326337.m61 v08409/EN.Certificate.RowMoves326337.m85;v05351/EN.Certificate.RowMov\
      es326337.m61 v08429/EN.Certificate.RowMoves326337.m85;v05323/EN.Certificate.RowMoves3263\
      37.m61 v08382/EN.Certificate.RowMoves326337.m86;v05386/EN.Certificate.RowMoves326337.m6\
      1 v08456/EN.Certificate.RowMoves326337.m86;v05894/EN.Certificate.RowMoves326337.m62 v089\
      47/EN.Certificate.RowMoves326337.m87;v05911/EN.Certificate.RowMoves326337.m62 v09053/EN.\
      Certificate.RowMoves326337.m87;v05917/EN.Certificate.RowMoves326337.m62 v09039/EN.Certif\
      icate.RowMoves326337.m87;v05929/EN.Certificate.RowMoves326337.m64 v08993/EN.Certificate.\
      RowMoves326337.m87;v05940/EN.Certificate.RowMoves326337.m62 v09019/EN.Certificate.RowMov\
      es326337.m87;v05933/EN.Certificate.RowMoves326337.m65 v08960/EN.Certificate.RowMoves3263\
      37.m88;v05947/EN.Certificate.RowMoves326337.m62 v09066/EN.Certificate.RowMoves326337.m88\
      \x3bv01137/EN.Certificate.RowMoves326337.m2;v05079/EN.Certificate.RowMoves326337.m66 v09\
      526/EN.Certificate.RowMoves326337.m89;v01179/EN.Certificate.RowMoves326337.m2;v05114/EN.\
      Certificate.RowMoves326337.m66 v09580/EN.Certificate.RowMoves326337.m89;v01212/EN.Certif\
      icate.RowMoves326337.m3;v05142/EN.Certificate.RowMoves326337.m66 v09585/EN.Certificate.R\
      owMoves326337.m90;v01234/EN.Certificate.RowMoves326337.m2;v05128/EN.Certificate.RowMoves\
      326337.m66 v09558/EN.Certificate.RowMoves326337.m90;v05135/EN.Certificate.RowMoves326337\
      .m66 v09592/EN.Certificate.RowMoves326337.m89;v05510/EN.Certificate.RowMoves326337.m67 v\
      09637/EN.Certificate.RowMoves326337.m91;v05587/EN.Certificate.RowMoves326337.m67 v09672/\
      EN.Certificate.RowMoves326337.m92;v05552/EN.Certificate.RowMoves326337.m67 v09630/EN.Cer\
      tificate.RowMoves326337.m92;v05608/EN.Certificate.RowMoves326337.m67 v09705/EN.Certifica\
      te.RowMoves326337.m92;v05601/EN.Certificate.RowMoves326337.m67 v09698/EN.Certificate.Row\
      Moves326337.m92;v05615/EN.Certificate.RowMoves326337.m67 v09684/EN.Certificate.RowMoves3\
      26337.m92;v06080/EN.Certificate.RowMoves326337.m68 v09650/EN.Certificate.RowMoves326337.\
      m93;v06111/EN.Certificate.RowMoves326337.m68 v09737/EN.Certificate.RowMoves326337.m93;v0\
      6130/EN.Certificate.RowMoves326337.m68 v09703/EN.Certificate.RowMoves326337.m94;v06124/E\
      N.Certificate.RowMoves326337.m68 v09690/EN.Certificate.RowMoves326337.m93;v06124/EN.Cert\
      ificate.RowMoves326337.m69 v09663/EN.Certificate.RowMoves326337.m94;v06136/EN.Certificat\
      e.RowMoves326337.m68 v09742/EN.Certificate.RowMoves326337.m94;v06423/EN.Certificate.RowM\
      oves326337.m70 v10239/EN.Certificate.RowMoves326337.m95;v06514/EN.Certificate.RowMoves32\
      6337.m70 v10253/EN.Certificate.RowMoves326337.m96;v06472/EN.Certificate.RowMoves326337.m\
      70 v10232/EN.Certificate.RowMoves326337.m96;v06542/EN.Certificate.RowMoves326337.m70 v10\
      274/EN.Certificate.RowMoves326337.m99;v06535/EN.Certificate.RowMoves326337.m70 v10269/EN\
      .Certificate.RowMoves326337.m97;v06528/EN.Certificate.RowMoves326337.m70 v10244/EN.Certi\
      ficate.RowMoves326337.m100;v06549/EN.Certificate.RowMoves326337.m70 v10263/EN.Certificat\
      e.RowMoves326337.m98;v08238/EN.Certificate.RowMoves326337.m71 v10364/EN.Certificate.RowM\
      oves326337.m101;v08233/EN.Certificate.RowMoves326337.m72 v10378/EN.Certificate.RowMoves3\
      26337.m101;v08252/EN.Certificate.RowMoves326337.m72 v10390/EN.Certificate.RowMoves326337\
      .m102;v08266/EN.Certificate.RowMoves326337.m72 v10397/EN.Certificate.RowMoves326337.m101\
      \x3bv08259/EN.Certificate.RowMoves326337.m72 v10298/EN.Certificate.RowMoves326337.m101;v\
      08273/EN.Certificate.RowMoves326337.m72 v10331/EN.Certificate.RowMoves326337.m101;v08356\
      /EN.Certificate.RowMoves326337.m73 v10633/EN.Certificate.RowMoves326337.m103;v08397/EN.C\
      ertificate.RowMoves326337.m73 v10661/EN.Certificate.RowMoves326337.m103;v08356/EN.Certif\
      icate.RowMoves326337.m74 v10451/EN.Certificate.RowMoves326337.m103;v08410/EN.Certificate\
      .RowMoves326337.m73 v10675/EN.Certificate.RowMoves326337.m103;v08417/EN.Certificate.RowM\
      oves326337.m73 v10682/EN.Certificate.RowMoves326337.m103;v08410/EN.Certificate.RowMoves3\
      26337.m74 v10507/EN.Certificate.RowMoves326337.m103;v08417/EN.Certificate.RowMoves326337\
      .m74 v10556/EN.Certificate.RowMoves326337.m103;v08669/EN.Certificate.RowMoves326337.m75 \
      v10646/EN.Certificate.RowMoves326337.m104;v08718/EN.Certificate.RowMoves326337.m75 v1070\
      9/EN.Certificate.RowMoves326337.m104;v08739/EN.Certificate.RowMoves326337.m75 v10674/EN.\
      Certificate.RowMoves326337.m104;v08746/EN.Certificate.RowMoves326337.m75 v10695/EN.Certi\
      ficate.RowMoves326337.m104;v08732/EN.Certificate.RowMoves326337.m75 v10464/EN.Certificat\
      e.RowMoves326337.m104;v08753/EN.Certificate.RowMoves326337.m75 v10520/EN.Certificate.Row\
      Moves326337.m104;v08760/EN.Certificate.RowMoves326337.m75 v10611/EN.Certificate.RowMoves\
      326337.m104;v08927/EN.Certificate.RowMoves326337.m76 v10882/EN.Certificate.RowMoves32633\
      7.m105;v08975/EN.Certificate.RowMoves326337.m76 v10896/EN.Certificate.RowMoves326337.m10\
      5;v08927/EN.Certificate.RowMoves326337.m77 v10771/EN.Certificate.RowMoves326337.m105;v08\
      994/EN.Certificate.RowMoves326337.m76 v10908/EN.Certificate.RowMoves326337.m106;v09001/E\
      N.Certificate.RowMoves326337.m76 v10915/EN.Certificate.RowMoves326337.m105;v08987/EN.Cer\
      tificate.RowMoves326337.m76 v10784/EN.Certificate.RowMoves326337.m106;v08994/EN.Certific\
      ate.RowMoves326337.m77 v10816/EN.Certificate.RowMoves326337.m105;v09001/EN.Certificate.R\
      owMoves326337.m77 v10849/EN.Certificate.RowMoves326337.m105;v01135/EN.Certificate.RowMov\
      es326337.m2;v01177/EN.Certificate.RowMoves326337.m2;v01211/EN.Certificate.RowMoves326337\
      .m3;v01232/EN.Certificate.RowMoves326337.m2"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 007 from column 000. -/
def Row007From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 116) : Prop := Row007From000Test j = true

theorem Row007From000Tail : ∀ j : Fin 109, Row007From000Claim (indexAfter (n := 116) 7 j) := by
  exact RowCheck326337.sound (fun j : Fin 109 => Row007From000Test (indexAfter (n := 116) 7 j))
    (by checked_rfl)

theorem Row007From000Check : ∀ j : Fin 116, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 116) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows008From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v04035 v06173;v01231;v04042 v06123;v01270;v04049 v06148;v01160;v03996 v05523;v012\
      02;v04060 v05656;v01236;v04021 v05600;v01271;v04048 v05628;v04048 v05565;v04271 v06443;v\
      04291 v06625;v04291 v06597;v04306 v06534;v04317 v06569;v04306 v06492;v01159;v04920 v0825\
      8;v01201;v04920 v08306;v01230;v04924 v08263;v01269;v04935 v08289;v04935 v08323;v05240 v0\
      8696;v05282 v08850;v05317 v08822;v05352 v08745;v05359 v08787;v05366 v08878;v05253 v08376\
      \x3bv05379 v08450;v05295 v08416;v05358 v08436;v05330 v08389;v05400 v08462;v05900 v08954;\
      v05924 v09060;v05924 v09046;v05939 v09000;v05957 v09026;v05939 v08967;v05963 v09072;v011\
      58;v05086 v09519;v01200;v05121 v09547;v01228;v05170 v09559;v01267;v05156 v09552;v05163 v\
      09566;v05517 v09630;v05594 v09677;v05559 v09637;v05636 v09691;v05629 v09684;v05643 v0969\
      8;v06086 v09643;v06117 v09718;v06155 v09696;v06149 v09683;v06149 v09656;v06161 v09730;v0\
      6430 v10232;v06521 v10258;v06479 v10239;v06577 v10270;v06570 v10263;v06563 v10244;v0658\
      4 v10269;v08245 v10371;v08245 v10385;v08283 v10396;v08290 v10409;v08290 v10305;v08295 v1\
      0338;v08363 v10640;v08403 v10668;v08363 v10458;v08430 v10696;v08437 v10703;v08430 v10514\
      \x3bv08437 v10563;v08676 v10653;v08725 v10716;v08781 v10681;v08788 v10702;v08774 v10471;\
      v08795 v10527;v08802 v10618;v08934 v10889;v08981 v10903;v08934 v10778;v09020 v10914;v090\
      27 v10927;v09013 v10791;v09020 v10823;v09027 v10856;v01156;v01198;v01227;v01266"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v04035/EN.Certificate.RowMoves326337.m47 v06173/EN.Certificate.RowMoves326337.m78\
      \x3bv01231/EN.Certificate.RowMoves326337.m3;v04042/EN.Certificate.RowMoves326337.m47 v06\
      123/EN.Certificate.RowMoves326337.m78;v01270/EN.Certificate.RowMoves326337.m3;v04049/EN.\
      Certificate.RowMoves326337.m47 v06148/EN.Certificate.RowMoves326337.m78;v01160/EN.Certif\
      icate.RowMoves326337.m2;v03996/EN.Certificate.RowMoves326337.m49 v05523/EN.Certificate.R\
      owMoves326337.m80;v01202/EN.Certificate.RowMoves326337.m2;v04060/EN.Certificate.RowMoves\
      326337.m49 v05656/EN.Certificate.RowMoves326337.m80;v01236/EN.Certificate.RowMoves326337\
      .m3;v04021/EN.Certificate.RowMoves326337.m49 v05600/EN.Certificate.RowMoves326337.m80;v0\
      1271/EN.Certificate.RowMoves326337.m3;v04048/EN.Certificate.RowMoves326337.m49 v05628/EN\
      .Certificate.RowMoves326337.m80;v04048/EN.Certificate.RowMoves326337.m50 v05565/EN.Certi\
      ficate.RowMoves326337.m80;v04271/EN.Certificate.RowMoves326337.m51 v06443/EN.Certificate\
      .RowMoves326337.m81;v04291/EN.Certificate.RowMoves326337.m51 v06625/EN.Certificate.RowMo\
      ves326337.m81;v04291/EN.Certificate.RowMoves326337.m52 v06597/EN.Certificate.RowMoves326\
      337.m81;v04306/EN.Certificate.RowMoves326337.m53 v06534/EN.Certificate.RowMoves326337.m8\
      1;v04317/EN.Certificate.RowMoves326337.m53 v06569/EN.Certificate.RowMoves326337.m81;v043\
      06/EN.Certificate.RowMoves326337.m54 v06492/EN.Certificate.RowMoves326337.m81;v01159/EN.\
      Certificate.RowMoves326337.m2;v04920/EN.Certificate.RowMoves326337.m55 v08258/EN.Certifi\
      cate.RowMoves326337.m82;v01201/EN.Certificate.RowMoves326337.m2;v04920/EN.Certificate.Ro\
      wMoves326337.m112 v08306/EN.Certificate.RowMoves326337.m82;v01230/EN.Certificate.RowMove\
      s326337.m3;v04924/EN.Certificate.RowMoves326337.m59 v08263/EN.Certificate.RowMoves326337\
      .m83;v01269/EN.Certificate.RowMoves326337.m3;v04935/EN.Certificate.RowMoves326337.m56 v0\
      8289/EN.Certificate.RowMoves326337.m82;v04935/EN.Certificate.RowMoves326337.m57 v08323/E\
      N.Certificate.RowMoves326337.m83;v05240/EN.Certificate.RowMoves326337.m60 v08696/EN.Cert\
      ificate.RowMoves326337.m84;v05282/EN.Certificate.RowMoves326337.m60 v08850/EN.Certificat\
      e.RowMoves326337.m84;v05317/EN.Certificate.RowMoves326337.m60 v08822/EN.Certificate.RowM\
      oves326337.m84;v05352/EN.Certificate.RowMoves326337.m60 v08745/EN.Certificate.RowMoves32\
      6337.m84;v05359/EN.Certificate.RowMoves326337.m60 v08787/EN.Certificate.RowMoves326337.m\
      84;v05366/EN.Certificate.RowMoves326337.m60 v08878/EN.Certificate.RowMoves326337.m84;v05\
      253/EN.Certificate.RowMoves326337.m61 v08376/EN.Certificate.RowMoves326337.m85;v05379/EN\
      .Certificate.RowMoves326337.m61 v08450/EN.Certificate.RowMoves326337.m85;v05295/EN.Certi\
      ficate.RowMoves326337.m61 v08416/EN.Certificate.RowMoves326337.m85;v05358/EN.Certificate\
      .RowMoves326337.m61 v08436/EN.Certificate.RowMoves326337.m85;v05330/EN.Certificate.RowMo\
      ves326337.m61 v08389/EN.Certificate.RowMoves326337.m86;v05400/EN.Certificate.RowMoves326\
      337.m61 v08462/EN.Certificate.RowMoves326337.m86;v05900/EN.Certificate.RowMoves326337.m6\
      2 v08954/EN.Certificate.RowMoves326337.m87;v05924/EN.Certificate.RowMoves326337.m62 v090\
      60/EN.Certificate.RowMoves326337.m87;v05924/EN.Certificate.RowMoves326337.m63 v09046/EN.\
      Certificate.RowMoves326337.m87;v05939/EN.Certificate.RowMoves326337.m64 v09000/EN.Certif\
      icate.RowMoves326337.m87;v05957/EN.Certificate.RowMoves326337.m64 v09026/EN.Certificate.\
      RowMoves326337.m87;v05939/EN.Certificate.RowMoves326337.m65 v08967/EN.Certificate.RowMov\
      es326337.m88;v05963/EN.Certificate.RowMoves326337.m62 v09072/EN.Certificate.RowMoves3263\
      37.m88;v01158/EN.Certificate.RowMoves326337.m2;v05086/EN.Certificate.RowMoves326337.m66 \
      v09519/EN.Certificate.RowMoves326337.m89;v01200/EN.Certificate.RowMoves326337.m2;v05121/\
      EN.Certificate.RowMoves326337.m66 v09547/EN.Certificate.RowMoves326337.m89;v01228/EN.Cer\
      tificate.RowMoves326337.m3;v05170/EN.Certificate.RowMoves326337.m66 v09559/EN.Certificat\
      e.RowMoves326337.m89;v01267/EN.Certificate.RowMoves326337.m3;v05156/EN.Certificate.RowMo\
      ves326337.m66 v09552/EN.Certificate.RowMoves326337.m90;v05163/EN.Certificate.RowMoves326\
      337.m66 v09566/EN.Certificate.RowMoves326337.m89;v05517/EN.Certificate.RowMoves326337.m6\
      7 v09630/EN.Certificate.RowMoves326337.m91;v05594/EN.Certificate.RowMoves326337.m67 v096\
      77/EN.Certificate.RowMoves326337.m91;v05559/EN.Certificate.RowMoves326337.m67 v09637/EN.\
      Certificate.RowMoves326337.m92;v05636/EN.Certificate.RowMoves326337.m67 v09691/EN.Certif\
      icate.RowMoves326337.m91;v05629/EN.Certificate.RowMoves326337.m67 v09684/EN.Certificate.\
      RowMoves326337.m91;v05643/EN.Certificate.RowMoves326337.m67 v09698/EN.Certificate.RowMov\
      es326337.m91;v06086/EN.Certificate.RowMoves326337.m68 v09643/EN.Certificate.RowMoves3263\
      37.m93;v06117/EN.Certificate.RowMoves326337.m68 v09718/EN.Certificate.RowMoves326337.m93\
      \x3bv06155/EN.Certificate.RowMoves326337.m68 v09696/EN.Certificate.RowMoves326337.m94;v0\
      6149/EN.Certificate.RowMoves326337.m68 v09683/EN.Certificate.RowMoves326337.m93;v06149/E\
      N.Certificate.RowMoves326337.m69 v09656/EN.Certificate.RowMoves326337.m94;v06161/EN.Cert\
      ificate.RowMoves326337.m68 v09730/EN.Certificate.RowMoves326337.m93;v06430/EN.Certificat\
      e.RowMoves326337.m70 v10232/EN.Certificate.RowMoves326337.m95;v06521/EN.Certificate.RowM\
      oves326337.m70 v10258/EN.Certificate.RowMoves326337.m95;v06479/EN.Certificate.RowMoves32\
      6337.m70 v10239/EN.Certificate.RowMoves326337.m96;v06577/EN.Certificate.RowMoves326337.m\
      70 v10270/EN.Certificate.RowMoves326337.m95;v06570/EN.Certificate.RowMoves326337.m70 v10\
      263/EN.Certificate.RowMoves326337.m97;v06563/EN.Certificate.RowMoves326337.m70 v10244/EN\
      .Certificate.RowMoves326337.m99;v06584/EN.Certificate.RowMoves326337.m70 v10269/EN.Certi\
      ficate.RowMoves326337.m98;v08245/EN.Certificate.RowMoves326337.m71 v10371/EN.Certificate\
      .RowMoves326337.m101;v08245/EN.Certificate.RowMoves326337.m72 v10385/EN.Certificate.RowM\
      oves326337.m101;v08283/EN.Certificate.RowMoves326337.m71 v10396/EN.Certificate.RowMoves3\
      26337.m102;v08290/EN.Certificate.RowMoves326337.m71 v10409/EN.Certificate.RowMoves326337\
      .m102;v08290/EN.Certificate.RowMoves326337.m72 v10305/EN.Certificate.RowMoves326337.m101\
      \x3bv08295/EN.Certificate.RowMoves326337.m71 v10338/EN.Certificate.RowMoves326337.m101;v\
      08363/EN.Certificate.RowMoves326337.m73 v10640/EN.Certificate.RowMoves326337.m103;v08403\
      /EN.Certificate.RowMoves326337.m73 v10668/EN.Certificate.RowMoves326337.m103;v08363/EN.C\
      ertificate.RowMoves326337.m74 v10458/EN.Certificate.RowMoves326337.m103;v08430/EN.Certif\
      icate.RowMoves326337.m73 v10696/EN.Certificate.RowMoves326337.m103;v08437/EN.Certificate\
      .RowMoves326337.m73 v10703/EN.Certificate.RowMoves326337.m103;v08430/EN.Certificate.RowM\
      oves326337.m74 v10514/EN.Certificate.RowMoves326337.m103;v08437/EN.Certificate.RowMoves3\
      26337.m74 v10563/EN.Certificate.RowMoves326337.m103;v08676/EN.Certificate.RowMoves326337\
      .m75 v10653/EN.Certificate.RowMoves326337.m104;v08725/EN.Certificate.RowMoves326337.m75 \
      v10716/EN.Certificate.RowMoves326337.m104;v08781/EN.Certificate.RowMoves326337.m75 v1068\
      1/EN.Certificate.RowMoves326337.m104;v08788/EN.Certificate.RowMoves326337.m75 v10702/EN.\
      Certificate.RowMoves326337.m104;v08774/EN.Certificate.RowMoves326337.m75 v10471/EN.Certi\
      ficate.RowMoves326337.m104;v08795/EN.Certificate.RowMoves326337.m75 v10527/EN.Certificat\
      e.RowMoves326337.m104;v08802/EN.Certificate.RowMoves326337.m75 v10618/EN.Certificate.Row\
      Moves326337.m104;v08934/EN.Certificate.RowMoves326337.m76 v10889/EN.Certificate.RowMoves\
      326337.m105;v08981/EN.Certificate.RowMoves326337.m76 v10903/EN.Certificate.RowMoves32633\
      7.m105;v08934/EN.Certificate.RowMoves326337.m77 v10778/EN.Certificate.RowMoves326337.m10\
      5;v09020/EN.Certificate.RowMoves326337.m76 v10914/EN.Certificate.RowMoves326337.m106;v09\
      027/EN.Certificate.RowMoves326337.m76 v10927/EN.Certificate.RowMoves326337.m106;v09013/E\
      N.Certificate.RowMoves326337.m76 v10791/EN.Certificate.RowMoves326337.m106;v09020/EN.Cer\
      tificate.RowMoves326337.m77 v10823/EN.Certificate.RowMoves326337.m105;v09027/EN.Certific\
      ate.RowMoves326337.m77 v10856/EN.Certificate.RowMoves326337.m105;v01156/EN.Certificate.R\
      owMoves326337.m2;v01198/EN.Certificate.RowMoves326337.m2;v01227/EN.Certificate.RowMoves3\
      26337.m3;v01266/EN.Certificate.RowMoves326337.m3"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 008 from column 000. -/
def Row008From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 116) : Prop := Row008From000Test j = true

theorem Row008From000Tail : ∀ j : Fin 108, Row008From000Claim (indexAfter (n := 116) 8 j) := by
  exact RowCheck326337.sound (fun j : Fin 108 => Row008From000Test (indexAfter (n := 116) 8 j))
    (by checked_rfl)

theorem Row008From000Check : ∀ j : Fin 116, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 116) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v00278;v01176;v00337;v01197;v00322;v00898;v00388;v00931;v00294;v00882;v00353;v00\
      913;v00913;v01476;v01592;v01613;v01534;v01571;v01551;v00316;v01129;v00378;v01129;v00284;\
      v01113;v00343;v01150;v01150;v02058;v02095;v02137;v02037;v02074;v02116;v01471;v01508;v014\
      51;v01488;v01467;v01504;v02301;v02333;v02350;v02281;v02313;v02297;v02329;v00312;v01980;v\
      00371;v01996;v00277;v01959;v00336;v01869;v01922;v02600;v02749;v02695;v02731;v02655;v0276\
      5;v02451;v02463;v02422;v02438;v02438;v02479;v02854;v03009;v02967;v02933;v02952;v02828;v0\
      2988;v02588;v02588;v02554;v02567;v02567;v02609;v03115;v03202;v03168;v03094;v03131;v03152\
      \x3bv03181;v02842;v02884;v02787;v02821;v02808;v02863;v02905;v03361;v03448;v03414;v03340;\
      v03377;v03291;v03398;v03427;v00311;v00370;v00276;v00335"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00278/EN.Certificate.RowMoves326337.m1;v01176/EN.Certificate.RowMoves326337.m3;\
      v00337/EN.Certificate.RowMoves326337.m1;v01197/EN.Certificate.RowMoves326337.m3;v00322/E\
      N.Certificate.RowMoves326337.m1;v00898/EN.Certificate.RowMoves326337.m6;v00388/EN.Certif\
      icate.RowMoves326337.m1;v00931/EN.Certificate.RowMoves326337.m6;v00294/EN.Certificate.Ro\
      wMoves326337.m1;v00882/EN.Certificate.RowMoves326337.m6;v00353/EN.Certificate.RowMoves32\
      6337.m1;v00913/EN.Certificate.RowMoves326337.m6;v00913/EN.Certificate.RowMoves326337.m7;\
      v01476/EN.Certificate.RowMoves326337.m8;v01592/EN.Certificate.RowMoves326337.m8;v01613/E\
      N.Certificate.RowMoves326337.m8;v01534/EN.Certificate.RowMoves326337.m8;v01571/EN.Certif\
      icate.RowMoves326337.m8;v01551/EN.Certificate.RowMoves326337.m8;v00316/EN.Certificate.Ro\
      wMoves326337.m1;v01129/EN.Certificate.RowMoves326337.m10;v00378/EN.Certificate.RowMoves3\
      26337.m1;v01129/EN.Certificate.RowMoves326337.m11;v00284/EN.Certificate.RowMoves326337.m\
      1;v01113/EN.Certificate.RowMoves326337.m10;v00343/EN.Certificate.RowMoves326337.m1;v0115\
      0/EN.Certificate.RowMoves326337.m10;v01150/EN.Certificate.RowMoves326337.m11;v02058/EN.C\
      ertificate.RowMoves326337.m13;v02095/EN.Certificate.RowMoves326337.m13;v02137/EN.Certifi\
      cate.RowMoves326337.m13;v02037/EN.Certificate.RowMoves326337.m13;v02074/EN.Certificate.R\
      owMoves326337.m13;v02116/EN.Certificate.RowMoves326337.m13;v01471/EN.Certificate.RowMove\
      s326337.m14;v01508/EN.Certificate.RowMoves326337.m14;v01451/EN.Certificate.RowMoves32633\
      7.m15;v01488/EN.Certificate.RowMoves326337.m15;v01467/EN.Certificate.RowMoves326337.m15;\
      v01504/EN.Certificate.RowMoves326337.m15;v02301/EN.Certificate.RowMoves326337.m18;v02333\
      /EN.Certificate.RowMoves326337.m18;v02350/EN.Certificate.RowMoves326337.m20;v02281/EN.Ce\
      rtificate.RowMoves326337.m20;v02313/EN.Certificate.RowMoves326337.m20;v02297/EN.Certific\
      ate.RowMoves326337.m21;v02329/EN.Certificate.RowMoves326337.m20;v00312/EN.Certificate.Ro\
      wMoves326337.m1;v01980/EN.Certificate.RowMoves326337.m23;v00371/EN.Certificate.RowMoves3\
      26337.m1;v01996/EN.Certificate.RowMoves326337.m23;v00277/EN.Certificate.RowMoves326337.m\
      1;v01959/EN.Certificate.RowMoves326337.m23;v00336/EN.Certificate.RowMoves326337.m1;v0186\
      9/EN.Certificate.RowMoves326337.m23;v01922/EN.Certificate.RowMoves326337.m23;v02600/EN.C\
      ertificate.RowMoves326337.m25;v02749/EN.Certificate.RowMoves326337.m25;v02695/EN.Certifi\
      cate.RowMoves326337.m24;v02731/EN.Certificate.RowMoves326337.m25;v02655/EN.Certificate.R\
      owMoves326337.m25;v02765/EN.Certificate.RowMoves326337.m25;v02451/EN.Certificate.RowMove\
      s326337.m31;v02463/EN.Certificate.RowMoves326337.m31;v02422/EN.Certificate.RowMoves32633\
      7.m31;v02438/EN.Certificate.RowMoves326337.m31;v02438/EN.Certificate.RowMoves326337.m32;\
      v02479/EN.Certificate.RowMoves326337.m31;v02854/EN.Certificate.RowMoves326337.m33;v03009\
      /EN.Certificate.RowMoves326337.m34;v02967/EN.Certificate.RowMoves326337.m34;v02933/EN.Ce\
      rtificate.RowMoves326337.m34;v02952/EN.Certificate.RowMoves326337.m34;v02828/EN.Certific\
      ate.RowMoves326337.m34;v02988/EN.Certificate.RowMoves326337.m34;v02588/EN.Certificate.Ro\
      wMoves326337.m35;v02588/EN.Certificate.RowMoves326337.m36;v02554/EN.Certificate.RowMoves\
      326337.m35;v02567/EN.Certificate.RowMoves326337.m35;v02567/EN.Certificate.RowMoves326337\
      .m36;v02609/EN.Certificate.RowMoves326337.m35;v03115/EN.Certificate.RowMoves326337.m39;v\
      03202/EN.Certificate.RowMoves326337.m39;v03168/EN.Certificate.RowMoves326337.m39;v03094/\
      EN.Certificate.RowMoves326337.m39;v03131/EN.Certificate.RowMoves326337.m39;v03152/EN.Cer\
      tificate.RowMoves326337.m39;v03181/EN.Certificate.RowMoves326337.m39;v02842/EN.Certifica\
      te.RowMoves326337.m42;v02884/EN.Certificate.RowMoves326337.m42;v02787/EN.Certificate.Row\
      Moves326337.m42;v02821/EN.Certificate.RowMoves326337.m42;v02808/EN.Certificate.RowMoves3\
      26337.m42;v02863/EN.Certificate.RowMoves326337.m42;v02905/EN.Certificate.RowMoves326337.\
      m42;v03361/EN.Certificate.RowMoves326337.m45;v03448/EN.Certificate.RowMoves326337.m45;v0\
      3414/EN.Certificate.RowMoves326337.m45;v03340/EN.Certificate.RowMoves326337.m45;v03377/E\
      N.Certificate.RowMoves326337.m45;v03291/EN.Certificate.RowMoves326337.m45;v03398/EN.Cert\
      ificate.RowMoves326337.m45;v03427/EN.Certificate.RowMoves326337.m45;v00311/EN.Certificat\
      e.RowMoves326337.m1;v00370/EN.Certificate.RowMoves326337.m1;v00276/EN.Certificate.RowMov\
      es326337.m1;v00335/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 009 from column 000. -/
def Row009From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 116) : Prop := Row009From000Test j = true

theorem Row009From000Tail : ∀ j : Fin 107, Row009From000Claim (indexAfter (n := 116) 9 j) := by
  exact RowCheck326337.sound (fun j : Fin 107 => Row009From000Test (indexAfter (n := 116) 9 j))
    (by checked_rfl)

theorem Row009From000Check : ∀ j : Fin 116, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 116) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows008From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v04055 v06110;v01197;v04061 v06116;v01139;v03977 v05509;v01216;v04015 v05607;v0\
      1181;v04002 v05586;v01202;v04009 v05593;v04009 v05551;v04264 v06422;v04296 v06541;v0430\
      0 v06527;v04277 v06513;v04290 v06520;v04283 v06471;v01133;v04912 v08237;v01214;v04912 v0\
      8249;v01175;v04907 v08230;v01196;v04918 v08242;v04918 v08256;v05247 v08668;v05289 v08738\
      \x3bv05324 v08731;v05373 v08717;v05380 v08724;v05387 v08752;v05225 v08355;v05288 v08409;\
      v05267 v08396;v05281 v08402;v05274 v08354;v05302 v08408;v05893 v08926;v05929 v08993;v059\
      33 v08986;v05910 v08974;v05923 v08980;v05916 v08925;v05946 v08992;v01131;v05107 v09525;v\
      01212;v05142 v09585;v01173;v05212 v09579;v01194;v05191 v09546;v05205 v09598;v05531 v0965\
      1;v05608 v09705;v05573 v09665;v05671 v09738;v05657 v09719;v05678 v09731;v06099 v09636;v0\
      6130 v09703;v06194 v09670;v06181 v09676;v06181 v09628;v06200 v09689;v06451 v10238;v0654\
      2 v10274;v06500 v10245;v06640 v10251;v06626 v10257;v06605 v10230;v06647 v10268;v08252 v1\
      0363;v08252 v10390;v08300 v10377;v08307 v10384;v08307 v10297;v08312 v10345;v08370 v10647\
      \x3bv08410 v10675;v08384 v10465;v08444 v10710;v08451 v10717;v08457 v10521;v08464 v10570;\
      v08690 v10632;v08739 v10674;v08844 v10660;v08851 v10667;v08816 v10450;v08858 v10506;v088\
      65 v10597;v08948 v10881;v08994 v10908;v08962 v10785;v09054 v10895;v09061 v10902;v09040 v\
      10770;v09067 v10815;v09074 v10863;v01130;v01211;v01172;v01193"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v04055/EN.Certificate.RowMoves326337.m47 v06110/EN.Certificate.RowMoves326337.m78;v0\
    1197/EN.Certificate.RowMoves326337.m3;v04061/EN.Certificate.RowMoves326337.m47 v06116/EN.Certi\
    ficate.RowMoves326337.m78;v01139/EN.Certificate.RowMoves326337.m3;v03977/EN.Certificate.RowMov\
    es326337.m49 v05509/EN.Certificate.RowMoves326337.m80;v01216/EN.Certificate.RowMoves326337.m3;\
    v04015/EN.Certificate.RowMoves326337.m49 v05607/EN.Certificate.RowMoves326337.m80;v01181/EN.Ce\
    rtificate.RowMoves326337.m3;v04002/EN.Certificate.RowMoves326337.m49 v05586/EN.Certificate.Row\
    Moves326337.m80;v01202/EN.Certificate.RowMoves326337.m3;v04009/EN.Certificate.RowMoves326337.m\
    49 v05593/EN.Certificate.RowMoves326337.m80;v04009/EN.Certificate.RowMoves326337.m50 v05551/EN\
    .Certificate.RowMoves326337.m80;v04264/EN.Certificate.RowMoves326337.m53 v06422/EN.Certificate\
    .RowMoves326337.m81;v04296/EN.Certificate.RowMoves326337.m53 v06541/EN.Certificate.RowMoves326\
    337.m81;v04300/EN.Certificate.RowMoves326337.m53 v06527/EN.Certificate.RowMoves326337.m81;v042\
    77/EN.Certificate.RowMoves326337.m53 v06513/EN.Certificate.RowMoves326337.m81;v04290/EN.Certif\
    icate.RowMoves326337.m53 v06520/EN.Certificate.RowMoves326337.m81;v04283/EN.Certificate.RowMov\
    es326337.m53 v06471/EN.Certificate.RowMoves326337.m81;v01133/EN.Certificate.RowMoves326337.m3;\
    v04912/EN.Certificate.RowMoves326337.m58 v08237/EN.Certificate.RowMoves326337.m83;v01214/EN.Ce\
    rtificate.RowMoves326337.m3;v04912/EN.Certificate.RowMoves326337.m59 v08249/EN.Certificate.Row\
    Moves326337.m83;v01175/EN.Certificate.RowMoves326337.m3;v04907/EN.Certificate.RowMoves326337.m\
    59 v08230/EN.Certificate.RowMoves326337.m83;v01196/EN.Certificate.RowMoves326337.m3;v04918/EN.\
    Certificate.RowMoves326337.m58 v08242/EN.Certificate.RowMoves326337.m83;v04918/EN.Certificate.\
    RowMoves326337.m59 v08256/EN.Certificate.RowMoves326337.m83;v05247/EN.Certificate.RowMoves3263\
    37.m60 v08668/EN.Certificate.RowMoves326337.m84;v05289/EN.Certificate.RowMoves326337.m60 v0873\
    8/EN.Certificate.RowMoves326337.m84;v05324/EN.Certificate.RowMoves326337.m60 v08731/EN.Certifi\
    cate.RowMoves326337.m84;v05373/EN.Certificate.RowMoves326337.m60 v08717/EN.Certificate.RowMove\
    s326337.m84;v05380/EN.Certificate.RowMoves326337.m60 v08724/EN.Certificate.RowMoves326337.m84;\
    v05387/EN.Certificate.RowMoves326337.m60 v08752/EN.Certificate.RowMoves326337.m84;v05225/EN.Ce\
    rtificate.RowMoves326337.m61 v08355/EN.Certificate.RowMoves326337.m85;v05288/EN.Certificate.Ro\
    wMoves326337.m61 v08409/EN.Certificate.RowMoves326337.m85;v05267/EN.Certificate.RowMoves326337\
    .m61 v08396/EN.Certificate.RowMoves326337.m86;v05281/EN.Certificate.RowMoves326337.m61 v08402/\
    EN.Certificate.RowMoves326337.m86;v05274/EN.Certificate.RowMoves326337.m61 v08354/EN.Certifica\
    te.RowMoves326337.m86;v05302/EN.Certificate.RowMoves326337.m61 v08408/EN.Certificate.RowMoves3\
    26337.m86;v05893/EN.Certificate.RowMoves326337.m64 v08926/EN.Certificate.RowMoves326337.m87;v0\
    5929/EN.Certificate.RowMoves326337.m64 v08993/EN.Certificate.RowMoves326337.m87;v05933/EN.Cert\
    ificate.RowMoves326337.m64 v08986/EN.Certificate.RowMoves326337.m88;v05910/EN.Certificate.RowM\
    oves326337.m64 v08974/EN.Certificate.RowMoves326337.m88;v05923/EN.Certificate.RowMoves326337.m\
    64 v08980/EN.Certificate.RowMoves326337.m88;v05916/EN.Certificate.RowMoves326337.m64 v08925/EN\
    .Certificate.RowMoves326337.m88;v05946/EN.Certificate.RowMoves326337.m64 v08992/EN.Certificate\
    .RowMoves326337.m88;v01131/EN.Certificate.RowMoves326337.m3;v05107/EN.Certificate.RowMoves3263\
    37.m66 v09525/EN.Certificate.RowMoves326337.m90;v01212/EN.Certificate.RowMoves326337.m3;v05142\
    /EN.Certificate.RowMoves326337.m66 v09585/EN.Certificate.RowMoves326337.m90;v01173/EN.Certific\
    ate.RowMoves326337.m3;v05212/EN.Certificate.RowMoves326337.m66 v09579/EN.Certificate.RowMoves3\
    26337.m90;v01194/EN.Certificate.RowMoves326337.m3;v05191/EN.Certificate.RowMoves326337.m66 v09\
    546/EN.Certificate.RowMoves326337.m90;v05205/EN.Certificate.RowMoves326337.m66 v09598/EN.Certi\
    ficate.RowMoves326337.m90;v05531/EN.Certificate.RowMoves326337.m67 v09651/EN.Certificate.RowMo\
    ves326337.m91;v05608/EN.Certificate.RowMoves326337.m67 v09705/EN.Certificate.RowMoves326337.m9\
    2;v05573/EN.Certificate.RowMoves326337.m67 v09665/EN.Certificate.RowMoves326337.m92;v05671/EN.\
    Certificate.RowMoves326337.m67 v09738/EN.Certificate.RowMoves326337.m91;v05657/EN.Certificate.\
    RowMoves326337.m67 v09719/EN.Certificate.RowMoves326337.m91;v05678/EN.Certificate.RowMoves3263\
    37.m67 v09731/EN.Certificate.RowMoves326337.m92;v06099/EN.Certificate.RowMoves326337.m68 v0963\
    6/EN.Certificate.RowMoves326337.m93;v06130/EN.Certificate.RowMoves326337.m68 v09703/EN.Certifi\
    cate.RowMoves326337.m94;v06194/EN.Certificate.RowMoves326337.m68 v09670/EN.Certificate.RowMove\
    s326337.m94;v06181/EN.Certificate.RowMoves326337.m68 v09676/EN.Certificate.RowMoves326337.m94;\
    v06181/EN.Certificate.RowMoves326337.m69 v09628/EN.Certificate.RowMoves326337.m94;v06200/EN.Ce\
    rtificate.RowMoves326337.m68 v09689/EN.Certificate.RowMoves326337.m94;v06451/EN.Certificate.Ro\
    wMoves326337.m70 v10238/EN.Certificate.RowMoves326337.m97;v06542/EN.Certificate.RowMoves326337\
    .m70 v10274/EN.Certificate.RowMoves326337.m99;v06500/EN.Certificate.RowMoves326337.m70 v10245/\
    EN.Certificate.RowMoves326337.m98;v06640/EN.Certificate.RowMoves326337.m70 v10251/EN.Certifica\
    te.RowMoves326337.m99;v06626/EN.Certificate.RowMoves326337.m70 v10257/EN.Certificate.RowMoves3\
    26337.m99;v06605/EN.Certificate.RowMoves326337.m70 v10230/EN.Certificate.RowMoves326337.m99;v0\
    6647/EN.Certificate.RowMoves326337.m70 v10268/EN.Certificate.RowMoves326337.m99;v08252/EN.Cert\
    ificate.RowMoves326337.m71 v10363/EN.Certificate.RowMoves326337.m102;v08252/EN.Certificate.Row\
    Moves326337.m72 v10390/EN.Certificate.RowMoves326337.m102;v08300/EN.Certificate.RowMoves326337\
    .m71 v10377/EN.Certificate.RowMoves326337.m102;v08307/EN.Certificate.RowMoves326337.m71 v10384\
    /EN.Certificate.RowMoves326337.m102;v08307/EN.Certificate.RowMoves326337.m72 v10297/EN.Certifi\
    cate.RowMoves326337.m102;v08312/EN.Certificate.RowMoves326337.m71 v10345/EN.Certificate.RowMov\
    es326337.m101;v08370/EN.Certificate.RowMoves326337.m73 v10647/EN.Certificate.RowMoves326337.m1\
    03;v08410/EN.Certificate.RowMoves326337.m73 v10675/EN.Certificate.RowMoves326337.m103;v08384/E\
    N.Certificate.RowMoves326337.m74 v10465/EN.Certificate.RowMoves326337.m103;v08444/EN.Certifica\
    te.RowMoves326337.m73 v10710/EN.Certificate.RowMoves326337.m103;v08451/EN.Certificate.RowMoves\
    326337.m73 v10717/EN.Certificate.RowMoves326337.m103;v08457/EN.Certificate.RowMoves326337.m73 \
    v10521/EN.Certificate.RowMoves326337.m103;v08464/EN.Certificate.RowMoves326337.m73 v10570/EN.C\
    ertificate.RowMoves326337.m103;v08690/EN.Certificate.RowMoves326337.m75 v10632/EN.Certificate.\
    RowMoves326337.m104;v08739/EN.Certificate.RowMoves326337.m75 v10674/EN.Certificate.RowMoves326\
    337.m104;v08844/EN.Certificate.RowMoves326337.m75 v10660/EN.Certificate.RowMoves326337.m104;v0\
    8851/EN.Certificate.RowMoves326337.m75 v10667/EN.Certificate.RowMoves326337.m104;v08816/EN.Cer\
    tificate.RowMoves326337.m75 v10450/EN.Certificate.RowMoves326337.m104;v08858/EN.Certificate.Ro\
    wMoves326337.m75 v10506/EN.Certificate.RowMoves326337.m104;v08865/EN.Certificate.RowMoves32633\
    7.m75 v10597/EN.Certificate.RowMoves326337.m104;v08948/EN.Certificate.RowMoves326337.m76 v1088\
    1/EN.Certificate.RowMoves326337.m106;v08994/EN.Certificate.RowMoves326337.m76 v10908/EN.Certif\
    icate.RowMoves326337.m106;v08962/EN.Certificate.RowMoves326337.m77 v10785/EN.Certificate.RowMo\
    ves326337.m105;v09054/EN.Certificate.RowMoves326337.m76 v10895/EN.Certificate.RowMoves326337.m\
    106;v09061/EN.Certificate.RowMoves326337.m76 v10902/EN.Certificate.RowMoves326337.m106;v09040/\
    EN.Certificate.RowMoves326337.m76 v10770/EN.Certificate.RowMoves326337.m106;v09067/EN.Certific\
    ate.RowMoves326337.m76 v10815/EN.Certificate.RowMoves326337.m106;v09074/EN.Certificate.RowMove\
    s326337.m76 v10863/EN.Certificate.RowMoves326337.m105;v01130/EN.Certificate.RowMoves326337.m3;\
    v01211/EN.Certificate.RowMoves326337.m3;v01172/EN.Certificate.RowMoves326337.m3;v01193/EN.Cert\
    ificate.RowMoves326337.m3"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 010 from column 000. -/
def Row010From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 116) : Prop := Row010From000Test j = true

theorem Row010From000Tail : ∀ j : Fin 106, Row010From000Claim (indexAfter (n := 116) 10 j) := by
  exact RowCheck326337.sound (fun j : Fin 106 => Row010From000Test (indexAfter (n := 116) 10 j))
    (by checked_rfl)

theorem Row010From000Check : ∀ j : Fin 116, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 116) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v00407;v01252;v00357;v00918;v00440;v00978;v00353;v00913;v00416;v00950;v00963;v\
      01493;v01650;v01650;v01571;v01630;v01571;v00346;v01192;v00434;v01226;v00343;v01150;v0041\
      0;v01247;v01265;v02079;v02174;v02195;v02074;v02158;v02190;v01566;v01645;v01488;v01625;v0\
      1562;v01641;v02318;v02381;v02381;v02313;v02366;v02313;v02377;v00345;v01873;v00430;v01890\
      \x3bv00336;v01869;v00406;v01837;v01853;v02579;v02689;v02673;v02655;v02634;v02710;v02443;\
      v02482;v02438;v02425;v02454;v02466;v02833;v02993;v02972;v02952;v02938;v02849;v03014;v026\
      43;v02677;v02567;v02622;v02664;v02698;v03135;v03251;v03185;v03131;v03223;v03181;v03239;v\
      02947;v02981;v02821;v02926;v02845;v02960;v03002;v03381;v03497;v03431;v03377;v03469;v0331\
      2;v03427;v03485;v00344;v00429;v00335;v00405"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00407/EN.Certificate.RowMoves326337.m1;v01252/EN.Certificate.RowMoves326337.m3;v00\
    357/EN.Certificate.RowMoves326337.m0;v00918/EN.Certificate.RowMoves326337.m4;v00440/EN.Certifi\
    cate.RowMoves326337.m1;v00978/EN.Certificate.RowMoves326337.m6;v00353/EN.Certificate.RowMoves3\
    26337.m1;v00913/EN.Certificate.RowMoves326337.m6;v00416/EN.Certificate.RowMoves326337.m1;v0095\
    0/EN.Certificate.RowMoves326337.m6;v00963/EN.Certificate.RowMoves326337.m6;v01493/EN.Certifica\
    te.RowMoves326337.m8;v01650/EN.Certificate.RowMoves326337.m8;v01650/EN.Certificate.RowMoves326\
    337.m9;v01571/EN.Certificate.RowMoves326337.m8;v01630/EN.Certificate.RowMoves326337.m8;v01571/\
    EN.Certificate.RowMoves326337.m9;v00346/EN.Certificate.RowMoves326337.m0;v01192/EN.Certificate\
    .RowMoves326337.m10;v00434/EN.Certificate.RowMoves326337.m1;v01226/EN.Certificate.RowMoves3263\
    37.m11;v00343/EN.Certificate.RowMoves326337.m1;v01150/EN.Certificate.RowMoves326337.m10;v00410\
    /EN.Certificate.RowMoves326337.m1;v01247/EN.Certificate.RowMoves326337.m10;v01265/EN.Certifica\
    te.RowMoves326337.m10;v02079/EN.Certificate.RowMoves326337.m12;v02174/EN.Certificate.RowMoves3\
    26337.m13;v02195/EN.Certificate.RowMoves326337.m12;v02074/EN.Certificate.RowMoves326337.m13;v0\
    2158/EN.Certificate.RowMoves326337.m13;v02190/EN.Certificate.RowMoves326337.m13;v01566/EN.Cert\
    ificate.RowMoves326337.m14;v01645/EN.Certificate.RowMoves326337.m14;v01488/EN.Certificate.RowM\
    oves326337.m15;v01625/EN.Certificate.RowMoves326337.m15;v01562/EN.Certificate.RowMoves326337.m\
    15;v01641/EN.Certificate.RowMoves326337.m15;v02318/EN.Certificate.RowMoves326337.m16;v02381/EN\
    .Certificate.RowMoves326337.m18;v02381/EN.Certificate.RowMoves326337.m19;v02313/EN.Certificate\
    .RowMoves326337.m20;v02366/EN.Certificate.RowMoves326337.m21;v02313/EN.Certificate.RowMoves326\
    337.m21;v02377/EN.Certificate.RowMoves326337.m21;v00345/EN.Certificate.RowMoves326337.m0;v0187\
    3/EN.Certificate.RowMoves326337.m22;v00430/EN.Certificate.RowMoves326337.m1;v01890/EN.Certific\
    ate.RowMoves326337.m23;v00336/EN.Certificate.RowMoves326337.m1;v01869/EN.Certificate.RowMoves3\
    26337.m23;v00406/EN.Certificate.RowMoves326337.m1;v01837/EN.Certificate.RowMoves326337.m23;v01\
    853/EN.Certificate.RowMoves326337.m23;v02579/EN.Certificate.RowMoves326337.m25;v02689/EN.Certi\
    ficate.RowMoves326337.m25;v02673/EN.Certificate.RowMoves326337.m25;v02655/EN.Certificate.RowMo\
    ves326337.m25;v02634/EN.Certificate.RowMoves326337.m25;v02710/EN.Certificate.RowMoves326337.m2\
    5;v02443/EN.Certificate.RowMoves326337.m27;v02482/EN.Certificate.RowMoves326337.m29;v02438/EN.\
    Certificate.RowMoves326337.m31;v02425/EN.Certificate.RowMoves326337.m29;v02454/EN.Certificate.\
    RowMoves326337.m29;v02466/EN.Certificate.RowMoves326337.m29;v02833/EN.Certificate.RowMoves3263\
    37.m33;v02993/EN.Certificate.RowMoves326337.m33;v02972/EN.Certificate.RowMoves326337.m33;v0295\
    2/EN.Certificate.RowMoves326337.m34;v02938/EN.Certificate.RowMoves326337.m33;v02849/EN.Certifi\
    cate.RowMoves326337.m34;v03014/EN.Certificate.RowMoves326337.m33;v02643/EN.Certificate.RowMove\
    s326337.m35;v02677/EN.Certificate.RowMoves326337.m35;v02567/EN.Certificate.RowMoves326337.m35;\
    v02622/EN.Certificate.RowMoves326337.m35;v02664/EN.Certificate.RowMoves326337.m35;v02698/EN.Ce\
    rtificate.RowMoves326337.m35;v03135/EN.Certificate.RowMoves326337.m37;v03251/EN.Certificate.Ro\
    wMoves326337.m39;v03185/EN.Certificate.RowMoves326337.m38;v03131/EN.Certificate.RowMoves326337\
    .m39;v03223/EN.Certificate.RowMoves326337.m39;v03181/EN.Certificate.RowMoves326337.m40;v03239/\
    EN.Certificate.RowMoves326337.m39;v02947/EN.Certificate.RowMoves326337.m42;v02981/EN.Certifica\
    te.RowMoves326337.m42;v02821/EN.Certificate.RowMoves326337.m42;v02926/EN.Certificate.RowMoves3\
    26337.m42;v02845/EN.Certificate.RowMoves326337.m41;v02960/EN.Certificate.RowMoves326337.m42;v0\
    3002/EN.Certificate.RowMoves326337.m42;v03381/EN.Certificate.RowMoves326337.m43;v03497/EN.Cert\
    ificate.RowMoves326337.m45;v03431/EN.Certificate.RowMoves326337.m44;v03377/EN.Certificate.RowM\
    oves326337.m45;v03469/EN.Certificate.RowMoves326337.m45;v03312/EN.Certificate.RowMoves326337.m\
    45;v03427/EN.Certificate.RowMoves326337.m46;v03485/EN.Certificate.RowMoves326337.m45;v00344/EN\
    .Certificate.RowMoves326337.m0;v00429/EN.Certificate.RowMoves326337.m1;v00335/EN.Certificate.R\
    owMoves326337.m1;v00405/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 011 from column 000. -/
def Row011From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 116) : Prop := Row011From000Test j = true

theorem Row011From000Tail : ∀ j : Fin 105, Row011From000Claim (indexAfter (n := 116) 11 j) := by
  exact RowCheck326337.sound (fun j : Fin 105 => Row011From000Test (indexAfter (n := 116) 11 j))
    (by checked_rfl)

theorem Row011From000Check : ∀ j : Fin 116, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 116) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows008From000

end
