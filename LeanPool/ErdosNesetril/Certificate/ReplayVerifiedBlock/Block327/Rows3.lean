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

namespace EN.Certificate.ReplayGluingRows.Block327.Rows008From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v04067 v06141;v01160;v03984 v05516;v01236;v04041 v05635;v01202;v04009 v05593;\
      v01257;v04028 v05621;v04034 v05558;v04270 v06429;v04307 v06576;v04307 v06562;v04290 v065\
      20;v04312 v06555;v04290 v06478;v01154;v04919 v08244;v01235;v04925 v08282;v01196;v04918 v\
      08242;v01251;v04929 v08277;v04934 v08287;v05254 v08675;v05296 v08780;v05331 v08773;v0538\
      0 v08724;v05394 v08766;v05401 v08794;v05239 v08362;v05351 v08429;v05281 v08402;v05344 v0\
      8422;v05316 v08361;v05365 v08428;v05899 v08933;v05940 v09019;v05940 v09012;v05923 v08980\
      \x3bv05952 v09006;v05923 v08932;v05962 v09018;v01152;v05093 v09518;v01234;v05128 v09558;\
      v01194;v05191 v09546;v01249;v05177 v09539;v05184 v09572;v05524 v09644;v05601 v09698;v055\
      66 v09658;v05657 v09719;v05650 v09712;v05664 v09724;v06093 v09629;v06124 v09690;v06181 v\
      09676;v06168 v09671;v06174 v09635;v06188 v09704;v06444 v10231;v06535 v10269;v06493 v1024\
      6;v06626 v10257;v06619 v10252;v06598 v10237;v06633 v10275;v08259 v10370;v08266 v10397;v0\
      8307 v10384;v08319 v10403;v08324 v10304;v08331 v10352;v08377 v10654;v08417 v10682;v0839\
      1 v10472;v08451 v10717;v08471 v10724;v08464 v10528;v08477 v10577;v08697 v10639;v08746 v1\
      0695;v08851 v10667;v08872 v10688;v08823 v10457;v08879 v10513;v08886 v10604;v08955 v10888\
      \x3bv09001 v10915;v08969 v10792;v09061 v10902;v09081 v10921;v09047 v10777;v09074 v10822;\
      v09087 v10870;v01151;v01232;v01193;v01248"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v04067/EN.Certificate.RowMoves326337.m47 v06141/EN.Certificate.RowMoves326337\
      .m78;v01160/EN.Certificate.RowMoves326337.m3;v03984/EN.Certificate.RowMoves326337.m49 v0\
      5516/EN.Certificate.RowMoves326337.m80;v01236/EN.Certificate.RowMoves326337.m2;v04041/EN\
      .Certificate.RowMoves326337.m49 v05635/EN.Certificate.RowMoves326337.m80;v01202/EN.Certi\
      ficate.RowMoves326337.m3;v04009/EN.Certificate.RowMoves326337.m49 v05593/EN.Certificate.\
      RowMoves326337.m80;v01257/EN.Certificate.RowMoves326337.m3;v04028/EN.Certificate.RowMove\
      s326337.m49 v05621/EN.Certificate.RowMoves326337.m80;v04034/EN.Certificate.RowMoves32633\
      7.m49 v05558/EN.Certificate.RowMoves326337.m80;v04270/EN.Certificate.RowMoves326337.m53 \
      v06429/EN.Certificate.RowMoves326337.m81;v04307/EN.Certificate.RowMoves326337.m51 v06576\
      /EN.Certificate.RowMoves326337.m81;v04307/EN.Certificate.RowMoves326337.m52 v06562/EN.Ce\
      rtificate.RowMoves326337.m81;v04290/EN.Certificate.RowMoves326337.m53 v06520/EN.Certific\
      ate.RowMoves326337.m81;v04312/EN.Certificate.RowMoves326337.m53 v06555/EN.Certificate.Ro\
      wMoves326337.m81;v04290/EN.Certificate.RowMoves326337.m54 v06478/EN.Certificate.RowMoves\
      326337.m81;v01154/EN.Certificate.RowMoves326337.m3;v04919/EN.Certificate.RowMoves326337.\
      m56 v08244/EN.Certificate.RowMoves326337.m82;v01235/EN.Certificate.RowMoves326337.m2;v04\
      925/EN.Certificate.RowMoves326337.m57 v08282/EN.Certificate.RowMoves326337.m83;v01196/EN\
      .Certificate.RowMoves326337.m3;v04918/EN.Certificate.RowMoves326337.m58 v08242/EN.Certif\
      icate.RowMoves326337.m83;v01251/EN.Certificate.RowMoves326337.m3;v04929/EN.Certificate.R\
      owMoves326337.m58 v08277/EN.Certificate.RowMoves326337.m83;v04934/EN.Certificate.RowMove\
      s326337.m59 v08287/EN.Certificate.RowMoves326337.m83;v05254/EN.Certificate.RowMoves32633\
      7.m60 v08675/EN.Certificate.RowMoves326337.m84;v05296/EN.Certificate.RowMoves326337.m60 \
      v08780/EN.Certificate.RowMoves326337.m84;v05331/EN.Certificate.RowMoves326337.m60 v08773\
      /EN.Certificate.RowMoves326337.m84;v05380/EN.Certificate.RowMoves326337.m60 v08724/EN.Ce\
      rtificate.RowMoves326337.m84;v05394/EN.Certificate.RowMoves326337.m60 v08766/EN.Certific\
      ate.RowMoves326337.m84;v05401/EN.Certificate.RowMoves326337.m60 v08794/EN.Certificate.Ro\
      wMoves326337.m84;v05239/EN.Certificate.RowMoves326337.m61 v08362/EN.Certificate.RowMoves\
      326337.m85;v05351/EN.Certificate.RowMoves326337.m61 v08429/EN.Certificate.RowMoves326337\
      .m85;v05281/EN.Certificate.RowMoves326337.m61 v08402/EN.Certificate.RowMoves326337.m86;v\
      05344/EN.Certificate.RowMoves326337.m61 v08422/EN.Certificate.RowMoves326337.m86;v05316/\
      EN.Certificate.RowMoves326337.m61 v08361/EN.Certificate.RowMoves326337.m86;v05365/EN.Cer\
      tificate.RowMoves326337.m61 v08428/EN.Certificate.RowMoves326337.m86;v05899/EN.Certifica\
      te.RowMoves326337.m64 v08933/EN.Certificate.RowMoves326337.m87;v05940/EN.Certificate.Row\
      Moves326337.m62 v09019/EN.Certificate.RowMoves326337.m87;v05940/EN.Certificate.RowMoves3\
      26337.m63 v09012/EN.Certificate.RowMoves326337.m88;v05923/EN.Certificate.RowMoves326337.\
      m64 v08980/EN.Certificate.RowMoves326337.m88;v05952/EN.Certificate.RowMoves326337.m64 v0\
      9006/EN.Certificate.RowMoves326337.m88;v05923/EN.Certificate.RowMoves326337.m65 v08932/E\
      N.Certificate.RowMoves326337.m88;v05962/EN.Certificate.RowMoves326337.m64 v09018/EN.Cert\
      ificate.RowMoves326337.m88;v01152/EN.Certificate.RowMoves326337.m3;v05093/EN.Certificate\
      .RowMoves326337.m66 v09518/EN.Certificate.RowMoves326337.m90;v01234/EN.Certificate.RowMo\
      ves326337.m2;v05128/EN.Certificate.RowMoves326337.m66 v09558/EN.Certificate.RowMoves3263\
      37.m90;v01194/EN.Certificate.RowMoves326337.m3;v05191/EN.Certificate.RowMoves326337.m66 \
      v09546/EN.Certificate.RowMoves326337.m90;v01249/EN.Certificate.RowMoves326337.m3;v05177/\
      EN.Certificate.RowMoves326337.m66 v09539/EN.Certificate.RowMoves326337.m90;v05184/EN.Cer\
      tificate.RowMoves326337.m66 v09572/EN.Certificate.RowMoves326337.m90;v05524/EN.Certifica\
      te.RowMoves326337.m67 v09644/EN.Certificate.RowMoves326337.m91;v05601/EN.Certificate.Row\
      Moves326337.m67 v09698/EN.Certificate.RowMoves326337.m92;v05566/EN.Certificate.RowMoves3\
      26337.m67 v09658/EN.Certificate.RowMoves326337.m92;v05657/EN.Certificate.RowMoves326337.\
      m67 v09719/EN.Certificate.RowMoves326337.m91;v05650/EN.Certificate.RowMoves326337.m67 v0\
      9712/EN.Certificate.RowMoves326337.m91;v05664/EN.Certificate.RowMoves326337.m67 v09724/E\
      N.Certificate.RowMoves326337.m91;v06093/EN.Certificate.RowMoves326337.m68 v09629/EN.Cert\
      ificate.RowMoves326337.m93;v06124/EN.Certificate.RowMoves326337.m68 v09690/EN.Certificat\
      e.RowMoves326337.m93;v06181/EN.Certificate.RowMoves326337.m68 v09676/EN.Certificate.RowM\
      oves326337.m94;v06168/EN.Certificate.RowMoves326337.m68 v09671/EN.Certificate.RowMoves32\
      6337.m93;v06174/EN.Certificate.RowMoves326337.m68 v09635/EN.Certificate.RowMoves326337.m\
      94;v06188/EN.Certificate.RowMoves326337.m68 v09704/EN.Certificate.RowMoves326337.m93;v06\
      444/EN.Certificate.RowMoves326337.m70 v10231/EN.Certificate.RowMoves326337.m97;v06535/EN\
      .Certificate.RowMoves326337.m70 v10269/EN.Certificate.RowMoves326337.m97;v06493/EN.Certi\
      ficate.RowMoves326337.m70 v10246/EN.Certificate.RowMoves326337.m96;v06626/EN.Certificate\
      .RowMoves326337.m70 v10257/EN.Certificate.RowMoves326337.m99;v06619/EN.Certificate.RowMo\
      ves326337.m70 v10252/EN.Certificate.RowMoves326337.m97;v06598/EN.Certificate.RowMoves326\
      337.m70 v10237/EN.Certificate.RowMoves326337.m99;v06633/EN.Certificate.RowMoves326337.m7\
      0 v10275/EN.Certificate.RowMoves326337.m97;v08259/EN.Certificate.RowMoves326337.m71 v103\
      70/EN.Certificate.RowMoves326337.m102;v08266/EN.Certificate.RowMoves326337.m72 v10397/EN\
      .Certificate.RowMoves326337.m101;v08307/EN.Certificate.RowMoves326337.m71 v10384/EN.Cert\
      ificate.RowMoves326337.m102;v08319/EN.Certificate.RowMoves326337.m71 v10403/EN.Certifica\
      te.RowMoves326337.m102;v08324/EN.Certificate.RowMoves326337.m71 v10304/EN.Certificate.Ro\
      wMoves326337.m102;v08331/EN.Certificate.RowMoves326337.m71 v10352/EN.Certificate.RowMove\
      s326337.m101;v08377/EN.Certificate.RowMoves326337.m73 v10654/EN.Certificate.RowMoves3263\
      37.m103;v08417/EN.Certificate.RowMoves326337.m73 v10682/EN.Certificate.RowMoves326337.m1\
      03;v08391/EN.Certificate.RowMoves326337.m74 v10472/EN.Certificate.RowMoves326337.m103;v0\
      8451/EN.Certificate.RowMoves326337.m73 v10717/EN.Certificate.RowMoves326337.m103;v08471/\
      EN.Certificate.RowMoves326337.m73 v10724/EN.Certificate.RowMoves326337.m103;v08464/EN.Ce\
      rtificate.RowMoves326337.m74 v10528/EN.Certificate.RowMoves326337.m103;v08477/EN.Certifi\
      cate.RowMoves326337.m73 v10577/EN.Certificate.RowMoves326337.m103;v08697/EN.Certificate.\
      RowMoves326337.m75 v10639/EN.Certificate.RowMoves326337.m104;v08746/EN.Certificate.RowMo\
      ves326337.m75 v10695/EN.Certificate.RowMoves326337.m104;v08851/EN.Certificate.RowMoves32\
      6337.m75 v10667/EN.Certificate.RowMoves326337.m104;v08872/EN.Certificate.RowMoves326337.\
      m75 v10688/EN.Certificate.RowMoves326337.m104;v08823/EN.Certificate.RowMoves326337.m75 v\
      10457/EN.Certificate.RowMoves326337.m104;v08879/EN.Certificate.RowMoves326337.m75 v10513\
      /EN.Certificate.RowMoves326337.m104;v08886/EN.Certificate.RowMoves326337.m75 v10604/EN.C\
      ertificate.RowMoves326337.m104;v08955/EN.Certificate.RowMoves326337.m76 v10888/EN.Certif\
      icate.RowMoves326337.m106;v09001/EN.Certificate.RowMoves326337.m76 v10915/EN.Certificate\
      .RowMoves326337.m105;v08969/EN.Certificate.RowMoves326337.m77 v10792/EN.Certificate.RowM\
      oves326337.m105;v09061/EN.Certificate.RowMoves326337.m76 v10902/EN.Certificate.RowMoves3\
      26337.m106;v09081/EN.Certificate.RowMoves326337.m76 v10921/EN.Certificate.RowMoves326337\
      .m106;v09047/EN.Certificate.RowMoves326337.m76 v10777/EN.Certificate.RowMoves326337.m106\
      \x3bv09074/EN.Certificate.RowMoves326337.m77 v10822/EN.Certificate.RowMoves326337.m106;v\
      09087/EN.Certificate.RowMoves326337.m76 v10870/EN.Certificate.RowMoves326337.m105;v01151\
      /EN.Certificate.RowMoves326337.m3;v01232/EN.Certificate.RowMoves326337.m2;v01193/EN.Cert\
      ificate.RowMoves326337.m3;v01248/EN.Certificate.RowMoves326337.m3"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 116) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 104, Row012From000Claim (indexAfter (n := 116) 12 j) := by
  exact RowCheck326337.sound (fun j : Fin 104 => Row012From000Test (indexAfter (n := 116) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 116, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 116) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v00302;v00890;v00396;v00939;v00326;v00902;v00361;v00923;v00923;v01460;v01518\
      \x3bv01518;v01481;v01497;v01481;v00297;v01180;v00391;v01214;v00323;v01138;v00356;v01201;\
      v01235;v02047;v02105;v02126;v02063;v02084;v02147;v01538;v01596;v01480;v01575;v01554;v016\
      17;v02290;v02343;v02343;v02306;v02322;v02306;v02359;v00296;v01967;v00390;v02004;v00321;v\
      01984;v00355;v01877;v01930;v02564;v02605;v02584;v02605;v02584;v02619;v02434;v02475;v0245\
      8;v02447;v02447;v02491;v02804;v02901;v02880;v02859;v02838;v02817;v02922;v02733;v02746;v0\
      2602;v02657;v02686;v02767;v03107;v03215;v03160;v03123;v03144;v03172;v03194;v02941;v03017\
      \x3bv02856;v02955;v02836;v02975;v02996;v03353;v03461;v03406;v03369;v03390;v03304;v03418;\
      v03440;v00295;v00389;v00320;v00354"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v00302/EN.Certificate.RowMoves326337.m0;v00890/EN.Certificate.RowMoves326337\
      .m4;v00396/EN.Certificate.RowMoves326337.m0;v00939/EN.Certificate.RowMoves326337.m4;v003\
      26/EN.Certificate.RowMoves326337.m1;v00902/EN.Certificate.RowMoves326337.m6;v00361/EN.Ce\
      rtificate.RowMoves326337.m0;v00923/EN.Certificate.RowMoves326337.m4;v00923/EN.Certificat\
      e.RowMoves326337.m5;v01460/EN.Certificate.RowMoves326337.m8;v01518/EN.Certificate.RowMov\
      es326337.m8;v01518/EN.Certificate.RowMoves326337.m9;v01481/EN.Certificate.RowMoves326337\
      .m8;v01497/EN.Certificate.RowMoves326337.m8;v01481/EN.Certificate.RowMoves326337.m9;v002\
      97/EN.Certificate.RowMoves326337.m0;v01180/EN.Certificate.RowMoves326337.m10;v00391/EN.C\
      ertificate.RowMoves326337.m0;v01214/EN.Certificate.RowMoves326337.m11;v00323/EN.Certific\
      ate.RowMoves326337.m0;v01138/EN.Certificate.RowMoves326337.m10;v00356/EN.Certificate.Row\
      Moves326337.m0;v01201/EN.Certificate.RowMoves326337.m10;v01235/EN.Certificate.RowMoves32\
      6337.m10;v02047/EN.Certificate.RowMoves326337.m12;v02105/EN.Certificate.RowMoves326337.m\
      12;v02126/EN.Certificate.RowMoves326337.m12;v02063/EN.Certificate.RowMoves326337.m13;v02\
      084/EN.Certificate.RowMoves326337.m12;v02147/EN.Certificate.RowMoves326337.m12;v01538/EN\
      .Certificate.RowMoves326337.m14;v01596/EN.Certificate.RowMoves326337.m14;v01480/EN.Certi\
      ficate.RowMoves326337.m14;v01575/EN.Certificate.RowMoves326337.m14;v01554/EN.Certificate\
      .RowMoves326337.m15;v01617/EN.Certificate.RowMoves326337.m14;v02290/EN.Certificate.RowMo\
      ves326337.m16;v02343/EN.Certificate.RowMoves326337.m16;v02343/EN.Certificate.RowMoves326\
      337.m17;v02306/EN.Certificate.RowMoves326337.m18;v02322/EN.Certificate.RowMoves326337.m1\
      6;v02306/EN.Certificate.RowMoves326337.m19;v02359/EN.Certificate.RowMoves326337.m16;v002\
      96/EN.Certificate.RowMoves326337.m0;v01967/EN.Certificate.RowMoves326337.m22;v00390/EN.C\
      ertificate.RowMoves326337.m0;v02004/EN.Certificate.RowMoves326337.m22;v00321/EN.Certific\
      ate.RowMoves326337.m1;v01984/EN.Certificate.RowMoves326337.m23;v00355/EN.Certificate.Row\
      Moves326337.m0;v01877/EN.Certificate.RowMoves326337.m22;v01930/EN.Certificate.RowMoves32\
      6337.m22;v02564/EN.Certificate.RowMoves326337.m25;v02605/EN.Certificate.RowMoves326337.m\
      24;v02584/EN.Certificate.RowMoves326337.m24;v02605/EN.Certificate.RowMoves326337.m25;v02\
      584/EN.Certificate.RowMoves326337.m25;v02619/EN.Certificate.RowMoves326337.m25;v02434/EN\
      .Certificate.RowMoves326337.m26;v02475/EN.Certificate.RowMoves326337.m26;v02458/EN.Certi\
      ficate.RowMoves326337.m31;v02447/EN.Certificate.RowMoves326337.m27;v02447/EN.Certificate\
      .RowMoves326337.m28;v02491/EN.Certificate.RowMoves326337.m26;v02804/EN.Certificate.RowMo\
      ves326337.m33;v02901/EN.Certificate.RowMoves326337.m33;v02880/EN.Certificate.RowMoves326\
      337.m33;v02859/EN.Certificate.RowMoves326337.m33;v02838/EN.Certificate.RowMoves326337.m3\
      3;v02817/EN.Certificate.RowMoves326337.m34;v02922/EN.Certificate.RowMoves326337.m33;v027\
      33/EN.Certificate.RowMoves326337.m35;v02746/EN.Certificate.RowMoves326337.m36;v02602/EN.\
      Certificate.RowMoves326337.m35;v02657/EN.Certificate.RowMoves326337.m35;v02686/EN.Certif\
      icate.RowMoves326337.m36;v02767/EN.Certificate.RowMoves326337.m35;v03107/EN.Certificate.\
      RowMoves326337.m37;v03215/EN.Certificate.RowMoves326337.m37;v03160/EN.Certificate.RowMov\
      es326337.m38;v03123/EN.Certificate.RowMoves326337.m39;v03144/EN.Certificate.RowMoves3263\
      37.m37;v03172/EN.Certificate.RowMoves326337.m40;v03194/EN.Certificate.RowMoves326337.m37\
      \x3bv02941/EN.Certificate.RowMoves326337.m41;v03017/EN.Certificate.RowMoves326337.m41;v0\
      2856/EN.Certificate.RowMoves326337.m42;v02955/EN.Certificate.RowMoves326337.m42;v02836/E\
      N.Certificate.RowMoves326337.m41;v02975/EN.Certificate.RowMoves326337.m41;v02996/EN.Cert\
      ificate.RowMoves326337.m41;v03353/EN.Certificate.RowMoves326337.m43;v03461/EN.Certificat\
      e.RowMoves326337.m43;v03406/EN.Certificate.RowMoves326337.m44;v03369/EN.Certificate.RowM\
      oves326337.m45;v03390/EN.Certificate.RowMoves326337.m43;v03304/EN.Certificate.RowMoves32\
      6337.m43;v03418/EN.Certificate.RowMoves326337.m46;v03440/EN.Certificate.RowMoves326337.m\
      43;v00295/EN.Certificate.RowMoves326337.m0;v00389/EN.Certificate.RowMoves326337.m0;v0032\
      0/EN.Certificate.RowMoves326337.m1;v00354/EN.Certificate.RowMoves326337.m0"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 116) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 103, Row013From000Claim (indexAfter (n := 116) 13 j) := by
  exact RowCheck326337.sound (fun j : Fin 103 => Row013From000Test (indexAfter (n := 116) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 116, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 116) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows008From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v03837 v04856;v00939;v03852 v04878;v00902;v03841 v04865;v00923;v03847 v0487\
      2;v03847 v04861;v04130 v05691;v04148 v05731;v04148 v05724;v04136 v05710;v04142 v05717;v0\
      4136 v05696;v00885;v04001 v05583;v00934;v04014 v05604;v00899;v03976 v05506;v00917;v0400\
      8 v05590;v04020 v05597;v04564 v06659;v04582 v06707;v04588 v06686;v04569 v06665;v04576 v0\
      6679;v04594 v06693;v04153 v05743;v04171 v05776;v04135 v05707;v04165 v05755;v04158 v05701\
      \x3bv04177 v05762;v04645 v06859;v04662 v06907;v04662 v06886;v04650 v06865;v04656 v06879;\
      v04650 v06821;v04667 v06893;v00884;v04786 v07218;v00933;v04813 v07243;v00897;v04792 v072\
      23;v00916;v04761 v07230;v04806 v07237;v05495 v07714;v05530 v07746;v05523 v07733;v05509 v\
      07720;v05502 v07727;v05537 v07740;v04856 v07328;v04878 v07353;v04865 v07333;v04861 v0734\
      0;v04861 v07305;v04884 v07347;v05691 v07914;v05731 v07946;v05724 v07933;v05710 v07920;v0\
      5703 v07927;v05696 v07876;v05738 v07940;v05583 v07751;v05604 v07777;v05506 v07719;v0554\
      8 v07758;v05597 v07764;v05611 v07771;v06659 v08070;v06707 v08104;v06686 v08088;v06665 v0\
      8075;v06672 v08082;v06693 v08092;v06700 v08098;v05743 v07951;v05776 v07977;v05707 v07919\
      \x3bv05749 v07958;v05701 v07881;v05762 v07964;v05769 v07971;v06859 v08160;v06907 v08194;\
      v06886 v08178;v06865 v08165;v06872 v08172;v06821 v08144;v06893 v08182;v06900 v08188;v008\
      83;v00932;v00896;v00914"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v03837/EN.Certificate.RowMoves326337.m107 v04856/EN.Certificate.RowMoves326337.m\
    138;v00939/EN.Certificate.RowMoves326337.m4;v03852/EN.Certificate.RowMoves326337.m107 v04878/E\
    N.Certificate.RowMoves326337.m138;v00902/EN.Certificate.RowMoves326337.m6;v03841/EN.Certificat\
    e.RowMoves326337.m109 v04865/EN.Certificate.RowMoves326337.m140;v00923/EN.Certificate.RowMoves\
    326337.m4;v03847/EN.Certificate.RowMoves326337.m107 v04872/EN.Certificate.RowMoves326337.m138;\
    v03847/EN.Certificate.RowMoves326337.m108 v04861/EN.Certificate.RowMoves326337.m139;v04130/EN.\
    Certificate.RowMoves326337.m110 v05691/EN.Certificate.RowMoves326337.m141;v04148/EN.Certificat\
    e.RowMoves326337.m110 v05731/EN.Certificate.RowMoves326337.m141;v04148/EN.Certificate.RowMoves\
    326337.m111 v05724/EN.Certificate.RowMoves326337.m141;v04136/EN.Certificate.RowMoves326337.m11\
    0 v05710/EN.Certificate.RowMoves326337.m141;v04142/EN.Certificate.RowMoves326337.m110 v05717/E\
    N.Certificate.RowMoves326337.m141;v04136/EN.Certificate.RowMoves326337.m111 v05696/EN.Certific\
    ate.RowMoves326337.m142;v00885/EN.Certificate.RowMoves326337.m4;v04001/EN.Certificate.RowMoves\
    326337.m113 v05583/EN.Certificate.RowMoves326337.m143;v00934/EN.Certificate.RowMoves326337.m4;\
    v04014/EN.Certificate.RowMoves326337.m113 v05604/EN.Certificate.RowMoves326337.m143;v00899/EN.\
    Certificate.RowMoves326337.m4;v03976/EN.Certificate.RowMoves326337.m113 v05506/EN.Certificate.\
    RowMoves326337.m143;v00917/EN.Certificate.RowMoves326337.m4;v04008/EN.Certificate.RowMoves3263\
    37.m113 v05590/EN.Certificate.RowMoves326337.m143;v04020/EN.Certificate.RowMoves326337.m113 v0\
    5597/EN.Certificate.RowMoves326337.m143;v04564/EN.Certificate.RowMoves326337.m114 v06659/EN.Ce\
    rtificate.RowMoves326337.m144;v04582/EN.Certificate.RowMoves326337.m114 v06707/EN.Certificate.\
    RowMoves326337.m144;v04588/EN.Certificate.RowMoves326337.m114 v06686/EN.Certificate.RowMoves32\
    6337.m144;v04569/EN.Certificate.RowMoves326337.m115 v06665/EN.Certificate.RowMoves326337.m145;\
    v04576/EN.Certificate.RowMoves326337.m114 v06679/EN.Certificate.RowMoves326337.m144;v04594/EN.\
    Certificate.RowMoves326337.m114 v06693/EN.Certificate.RowMoves326337.m144;v04153/EN.Certificat\
    e.RowMoves326337.m116 v05743/EN.Certificate.RowMoves326337.m146;v04171/EN.Certificate.RowMoves\
    326337.m116 v05776/EN.Certificate.RowMoves326337.m146;v04135/EN.Certificate.RowMoves326337.m11\
    6 v05707/EN.Certificate.RowMoves326337.m147;v04165/EN.Certificate.RowMoves326337.m116 v05755/E\
    N.Certificate.RowMoves326337.m146;v04158/EN.Certificate.RowMoves326337.m117 v05701/EN.Certific\
    ate.RowMoves326337.m146;v04177/EN.Certificate.RowMoves326337.m116 v05762/EN.Certificate.RowMov\
    es326337.m146;v04645/EN.Certificate.RowMoves326337.m118 v06859/EN.Certificate.RowMoves326337.m\
    148;v04662/EN.Certificate.RowMoves326337.m118 v06907/EN.Certificate.RowMoves326337.m148;v04662\
    /EN.Certificate.RowMoves326337.m119 v06886/EN.Certificate.RowMoves326337.m148;v04650/EN.Certif\
    icate.RowMoves326337.m120 v06865/EN.Certificate.RowMoves326337.m149;v04656/EN.Certificate.RowM\
    oves326337.m118 v06879/EN.Certificate.RowMoves326337.m148;v04650/EN.Certificate.RowMoves326337\
    .m121 v06821/EN.Certificate.RowMoves326337.m148;v04667/EN.Certificate.RowMoves326337.m118 v068\
    93/EN.Certificate.RowMoves326337.m148;v00884/EN.Certificate.RowMoves326337.m5;v04786/EN.Certif\
    icate.RowMoves326337.m122 v07218/EN.Certificate.RowMoves326337.m150;v00933/EN.Certificate.RowM\
    oves326337.m5;v04813/EN.Certificate.RowMoves326337.m122 v07243/EN.Certificate.RowMoves326337.m\
    150;v00897/EN.Certificate.RowMoves326337.m7;v04792/EN.Certificate.RowMoves326337.m123 v07223/E\
    N.Certificate.RowMoves326337.m151;v00916/EN.Certificate.RowMoves326337.m4;v04761/EN.Certificat\
    e.RowMoves326337.m122 v07230/EN.Certificate.RowMoves326337.m150;v04806/EN.Certificate.RowMoves\
    326337.m122 v07237/EN.Certificate.RowMoves326337.m150;v05495/EN.Certificate.RowMoves326337.m12\
    4 v07714/EN.Certificate.RowMoves326337.m152;v05530/EN.Certificate.RowMoves326337.m124 v07746/E\
    N.Certificate.RowMoves326337.m152;v05523/EN.Certificate.RowMoves326337.m124 v07733/EN.Certific\
    ate.RowMoves326337.m152;v05509/EN.Certificate.RowMoves326337.m124 v07720/EN.Certificate.RowMov\
    es326337.m152;v05502/EN.Certificate.RowMoves326337.m124 v07727/EN.Certificate.RowMoves326337.m\
    152;v05537/EN.Certificate.RowMoves326337.m124 v07740/EN.Certificate.RowMoves326337.m152;v04856\
    /EN.Certificate.RowMoves326337.m125 v07328/EN.Certificate.RowMoves326337.m153;v04878/EN.Certif\
    icate.RowMoves326337.m125 v07353/EN.Certificate.RowMoves326337.m153;v04865/EN.Certificate.RowM\
    oves326337.m128 v07333/EN.Certificate.RowMoves326337.m154;v04861/EN.Certificate.RowMoves326337\
    .m126 v07340/EN.Certificate.RowMoves326337.m153;v04861/EN.Certificate.RowMoves326337.m127 v073\
    05/EN.Certificate.RowMoves326337.m153;v04884/EN.Certificate.RowMoves326337.m125 v07347/EN.Cert\
    ificate.RowMoves326337.m153;v05691/EN.Certificate.RowMoves326337.m129 v07914/EN.Certificate.Ro\
    wMoves326337.m155;v05731/EN.Certificate.RowMoves326337.m129 v07946/EN.Certificate.RowMoves3263\
    37.m155;v05724/EN.Certificate.RowMoves326337.m129 v07933/EN.Certificate.RowMoves326337.m155;v0\
    5710/EN.Certificate.RowMoves326337.m129 v07920/EN.Certificate.RowMoves326337.m155;v05703/EN.Ce\
    rtificate.RowMoves326337.m129 v07927/EN.Certificate.RowMoves326337.m155;v05696/EN.Certificate.\
    RowMoves326337.m130 v07876/EN.Certificate.RowMoves326337.m155;v05738/EN.Certificate.RowMoves32\
    6337.m129 v07940/EN.Certificate.RowMoves326337.m155;v05583/EN.Certificate.RowMoves326337.m131 \
    v07751/EN.Certificate.RowMoves326337.m156;v05604/EN.Certificate.RowMoves326337.m131 v07777/EN.\
    Certificate.RowMoves326337.m156;v05506/EN.Certificate.RowMoves326337.m131 v07719/EN.Certificat\
    e.RowMoves326337.m156;v05548/EN.Certificate.RowMoves326337.m131 v07758/EN.Certificate.RowMoves\
    326337.m156;v05597/EN.Certificate.RowMoves326337.m131 v07764/EN.Certificate.RowMoves326337.m15\
    6;v05611/EN.Certificate.RowMoves326337.m131 v07771/EN.Certificate.RowMoves326337.m156;v06659/E\
    N.Certificate.RowMoves326337.m132 v08070/EN.Certificate.RowMoves326337.m157;v06707/EN.Certific\
    ate.RowMoves326337.m132 v08104/EN.Certificate.RowMoves326337.m157;v06686/EN.Certificate.RowMov\
    es326337.m132 v08088/EN.Certificate.RowMoves326337.m157;v06665/EN.Certificate.RowMoves326337.m\
    133 v08075/EN.Certificate.RowMoves326337.m158;v06672/EN.Certificate.RowMoves326337.m132 v08082\
    /EN.Certificate.RowMoves326337.m157;v06693/EN.Certificate.RowMoves326337.m132 v08092/EN.Certif\
    icate.RowMoves326337.m159;v06700/EN.Certificate.RowMoves326337.m132 v08098/EN.Certificate.RowM\
    oves326337.m157;v05743/EN.Certificate.RowMoves326337.m134 v07951/EN.Certificate.RowMoves326337\
    .m160;v05776/EN.Certificate.RowMoves326337.m134 v07977/EN.Certificate.RowMoves326337.m160;v057\
    07/EN.Certificate.RowMoves326337.m135 v07919/EN.Certificate.RowMoves326337.m160;v05749/EN.Cert\
    ificate.RowMoves326337.m135 v07958/EN.Certificate.RowMoves326337.m160;v05701/EN.Certificate.Ro\
    wMoves326337.m134 v07881/EN.Certificate.RowMoves326337.m160;v05762/EN.Certificate.RowMoves3263\
    37.m134 v07964/EN.Certificate.RowMoves326337.m160;v05769/EN.Certificate.RowMoves326337.m134 v0\
    7971/EN.Certificate.RowMoves326337.m160;v06859/EN.Certificate.RowMoves326337.m136 v08160/EN.Ce\
    rtificate.RowMoves326337.m161;v06907/EN.Certificate.RowMoves326337.m136 v08194/EN.Certificate.\
    RowMoves326337.m161;v06886/EN.Certificate.RowMoves326337.m136 v08178/EN.Certificate.RowMoves32\
    6337.m161;v06865/EN.Certificate.RowMoves326337.m137 v08165/EN.Certificate.RowMoves326337.m162;\
    v06872/EN.Certificate.RowMoves326337.m136 v08172/EN.Certificate.RowMoves326337.m161;v06821/EN.\
    Certificate.RowMoves326337.m136 v08144/EN.Certificate.RowMoves326337.m161;v06893/EN.Certificat\
    e.RowMoves326337.m136 v08182/EN.Certificate.RowMoves326337.m163;v06900/EN.Certificate.RowMoves\
    326337.m136 v08188/EN.Certificate.RowMoves326337.m161;v00883/EN.Certificate.RowMoves326337.m4;\
    v00932/EN.Certificate.RowMoves326337.m4;v00896/EN.Certificate.RowMoves326337.m6;v00914/EN.Cert\
    ificate.RowMoves326337.m4"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 116) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 102, Row014From000Claim (indexAfter (n := 116) 14 j) := by
  exact RowCheck326337.sound (fun j : Fin 102 => Row014From000Test (indexAfter (n := 116) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 116, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 116) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v00468;v00995;v00395;v00938;v00444;v00983;v00983;v01518;v01676;v01692;v015\
      97;v01655;v01618;v00391;v01214;v00465;v01175;v00391;v01133;v00441;v01230;v01196;v02105;v\
      02216;v02237;v02104;v02179;v02236;v01596;v01675;v01517;v01654;v01616;v01691;v02343;v0240\
      2;v02418;v02342;v02386;v02358;v02417;v00390;v02004;v00463;v02021;v00387;v02003;v00439;v0\
      1894;v01947;v02605;v02736;v02660;v02750;v02694;v02770;v02475;v02502;v02473;v02490;v02490\
      \x3bv02511;v02901;v03074;v03053;v03018;v02998;v02921;v03087;v02746;v02728;v02597;v02691;\
      v02652;v02762;v03215;v03271;v03210;v03214;v03259;v03209;v03255;v03017;v03071;v02898;v029\
      95;v02920;v03050;v03086;v03461;v03517;v03456;v03460;v03505;v03332;v03455;v03501;v00389;v\
      00462;v00386;v00438"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v00468/EN.Certificate.RowMoves326337.m1;v00995/EN.Certificate.RowMoves3263\
      37.m6;v00395/EN.Certificate.RowMoves326337.m1;v00938/EN.Certificate.RowMoves326337.m6;v0\
      0444/EN.Certificate.RowMoves326337.m1;v00983/EN.Certificate.RowMoves326337.m6;v00983/EN.\
      Certificate.RowMoves326337.m7;v01518/EN.Certificate.RowMoves326337.m8;v01676/EN.Certific\
      ate.RowMoves326337.m8;v01692/EN.Certificate.RowMoves326337.m8;v01597/EN.Certificate.RowM\
      oves326337.m8;v01655/EN.Certificate.RowMoves326337.m8;v01618/EN.Certificate.RowMoves3263\
      37.m9;v00391/EN.Certificate.RowMoves326337.m0;v01214/EN.Certificate.RowMoves326337.m11;v\
      00465/EN.Certificate.RowMoves326337.m0;v01175/EN.Certificate.RowMoves326337.m11;v00391/E\
      N.Certificate.RowMoves326337.m1;v01133/EN.Certificate.RowMoves326337.m11;v00441/EN.Certi\
      ficate.RowMoves326337.m0;v01230/EN.Certificate.RowMoves326337.m11;v01196/EN.Certificate.\
      RowMoves326337.m11;v02105/EN.Certificate.RowMoves326337.m12;v02216/EN.Certificate.RowMov\
      es326337.m13;v02237/EN.Certificate.RowMoves326337.m12;v02104/EN.Certificate.RowMoves3263\
      37.m13;v02179/EN.Certificate.RowMoves326337.m13;v02236/EN.Certificate.RowMoves326337.m13\
      \x3bv01596/EN.Certificate.RowMoves326337.m14;v01675/EN.Certificate.RowMoves326337.m14;v0\
      1517/EN.Certificate.RowMoves326337.m14;v01654/EN.Certificate.RowMoves326337.m14;v01616/E\
      N.Certificate.RowMoves326337.m15;v01691/EN.Certificate.RowMoves326337.m15;v02343/EN.Cert\
      ificate.RowMoves326337.m16;v02402/EN.Certificate.RowMoves326337.m18;v02418/EN.Certificat\
      e.RowMoves326337.m16;v02342/EN.Certificate.RowMoves326337.m18;v02386/EN.Certificate.RowM\
      oves326337.m18;v02358/EN.Certificate.RowMoves326337.m21;v02417/EN.Certificate.RowMoves32\
      6337.m20;v00390/EN.Certificate.RowMoves326337.m0;v02004/EN.Certificate.RowMoves326337.m2\
      2;v00463/EN.Certificate.RowMoves326337.m1;v02021/EN.Certificate.RowMoves326337.m23;v0038\
      7/EN.Certificate.RowMoves326337.m1;v02003/EN.Certificate.RowMoves326337.m23;v00439/EN.Ce\
      rtificate.RowMoves326337.m1;v01894/EN.Certificate.RowMoves326337.m23;v01947/EN.Certifica\
      te.RowMoves326337.m23;v02605/EN.Certificate.RowMoves326337.m24;v02736/EN.Certificate.Row\
      Moves326337.m24;v02660/EN.Certificate.RowMoves326337.m24;v02750/EN.Certificate.RowMoves3\
      26337.m25;v02694/EN.Certificate.RowMoves326337.m25;v02770/EN.Certificate.RowMoves326337.\
      m24;v02475/EN.Certificate.RowMoves326337.m26;v02502/EN.Certificate.RowMoves326337.m31;v0\
      2473/EN.Certificate.RowMoves326337.m31;v02490/EN.Certificate.RowMoves326337.m29;v02490/E\
      N.Certificate.RowMoves326337.m30;v02511/EN.Certificate.RowMoves326337.m31;v02901/EN.Cert\
      ificate.RowMoves326337.m33;v03074/EN.Certificate.RowMoves326337.m33;v03053/EN.Certificat\
      e.RowMoves326337.m33;v03018/EN.Certificate.RowMoves326337.m34;v02998/EN.Certificate.RowM\
      oves326337.m33;v02921/EN.Certificate.RowMoves326337.m34;v03087/EN.Certificate.RowMoves32\
      6337.m34;v02746/EN.Certificate.RowMoves326337.m36;v02728/EN.Certificate.RowMoves326337.m\
      36;v02597/EN.Certificate.RowMoves326337.m36;v02691/EN.Certificate.RowMoves326337.m35;v02\
      652/EN.Certificate.RowMoves326337.m36;v02762/EN.Certificate.RowMoves326337.m36;v03215/EN\
      .Certificate.RowMoves326337.m37;v03271/EN.Certificate.RowMoves326337.m40;v03210/EN.Certi\
      ficate.RowMoves326337.m38;v03214/EN.Certificate.RowMoves326337.m39;v03259/EN.Certificate\
      .RowMoves326337.m39;v03209/EN.Certificate.RowMoves326337.m40;v03255/EN.Certificate.RowMo\
      ves326337.m40;v03017/EN.Certificate.RowMoves326337.m41;v03071/EN.Certificate.RowMoves326\
      337.m42;v02898/EN.Certificate.RowMoves326337.m42;v02995/EN.Certificate.RowMoves326337.m4\
      2;v02920/EN.Certificate.RowMoves326337.m41;v03050/EN.Certificate.RowMoves326337.m42;v030\
      86/EN.Certificate.RowMoves326337.m42;v03461/EN.Certificate.RowMoves326337.m43;v03517/EN.\
      Certificate.RowMoves326337.m46;v03456/EN.Certificate.RowMoves326337.m44;v03460/EN.Certif\
      icate.RowMoves326337.m45;v03505/EN.Certificate.RowMoves326337.m45;v03332/EN.Certificate.\
      RowMoves326337.m46;v03455/EN.Certificate.RowMoves326337.m46;v03501/EN.Certificate.RowMov\
      es326337.m46;v00389/EN.Certificate.RowMoves326337.m0;v00462/EN.Certificate.RowMoves32633\
      7.m1;v00386/EN.Certificate.RowMoves326337.m1;v00438/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 116) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 101, Row015From000Claim (indexAfter (n := 116) 15 j) := by
  exact RowCheck326337.sound (fun j : Fin 101 => Row015From000Test (indexAfter (n := 116) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 116, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 116) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows016From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v03871 v04897;v00938;v03851 v04876;v00983;v03867 v04892;v03867 v04883;v04\
      148 v05731;v04202 v05814;v04207 v05807;v04172 v05777;v04196 v05795;v04178 v05737;v00934;\
      v04014 v05604;v00992;v04053 v05667;v00934;v03989 v05527;v00979;v04040 v05632;v04059 v056\
      53;v04582 v06707;v04623 v06808;v04629 v06790;v04581 v06706;v04611 v06763;v04628 v06789;v\
      04171 v05776;v04201 v05811;v04147 v05728;v04195 v05792;v04176 v05736;v04206 v05804;v0466\
      2 v06907;v04687 v07008;v04692 v06990;v04661 v06906;v04682 v06963;v04666 v06852;v04691 v0\
      6989;v00933;v04813 v07243;v00990;v04849 v07294;v00930;v04812 v07242;v00977;v04779 v07272\
      \x3bv04843 v07289;v05530 v07746;v05670 v07864;v05656 v07838;v05607 v07778;v05572 v07819;\
      v05677 v07858;v04878 v07353;v04897 v07404;v04876 v07352;v04883 v07382;v04883 v07322;v049\
      02 v07399;v05731 v07946;v05814 v08064;v05807 v08038;v05777 v07978;v05771 v08019;v05737 v\
      07908;v05819 v08058;v05604 v07777;v05667 v07863;v05527 v07745;v05569 v07818;v05653 v0783\
      7;v05674 v07857;v06707 v08104;v06808 v08135;v06790 v08104;v06706 v08103;v06738 v08130;v0\
      6789 v08103;v06802 v08130;v05776 v07977;v05811 v08063;v05728 v07945;v05768 v08018;v0573\
      6 v07907;v05804 v08037;v05818 v08057;v06907 v08194;v07008 v08225;v06990 v08194;v06906 v0\
      8193;v06938 v08220;v06852 v08155;v06989 v08193;v07002 v08220;v00932;v00989;v00929;v00975"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v03871/EN.Certificate.RowMoves326337.m109 v04897/EN.Certificate.RowMoves326337\
    .m140;v00938/EN.Certificate.RowMoves326337.m6;v03851/EN.Certificate.RowMoves326337.m109 v04876\
    /EN.Certificate.RowMoves326337.m140;v00983/EN.Certificate.RowMoves326337.m6;v03867/EN.Certific\
    ate.RowMoves326337.m109 v04892/EN.Certificate.RowMoves326337.m140;v03867/EN.Certificate.RowMov\
    es326337.m165 v04883/EN.Certificate.RowMoves326337.m206;v04148/EN.Certificate.RowMoves326337.m\
    110 v05731/EN.Certificate.RowMoves326337.m141;v04202/EN.Certificate.RowMoves326337.m110 v05814\
    /EN.Certificate.RowMoves326337.m141;v04207/EN.Certificate.RowMoves326337.m110 v05807/EN.Certif\
    icate.RowMoves326337.m141;v04172/EN.Certificate.RowMoves326337.m110 v05777/EN.Certificate.RowM\
    oves326337.m142;v04196/EN.Certificate.RowMoves326337.m110 v05795/EN.Certificate.RowMoves326337\
    .m141;v04178/EN.Certificate.RowMoves326337.m111 v05737/EN.Certificate.RowMoves326337.m142;v009\
    34/EN.Certificate.RowMoves326337.m4;v04014/EN.Certificate.RowMoves326337.m113 v05604/EN.Certif\
    icate.RowMoves326337.m143;v00992/EN.Certificate.RowMoves326337.m4;v04053/EN.Certificate.RowMov\
    es326337.m113 v05667/EN.Certificate.RowMoves326337.m143;v00934/EN.Certificate.RowMoves326337.m\
    6;v03989/EN.Certificate.RowMoves326337.m113 v05527/EN.Certificate.RowMoves326337.m143;v00979/E\
    N.Certificate.RowMoves326337.m4;v04040/EN.Certificate.RowMoves326337.m113 v05632/EN.Certificat\
    e.RowMoves326337.m143;v04059/EN.Certificate.RowMoves326337.m113 v05653/EN.Certificate.RowMoves\
    326337.m143;v04582/EN.Certificate.RowMoves326337.m114 v06707/EN.Certificate.RowMoves326337.m14\
    4;v04623/EN.Certificate.RowMoves326337.m115 v06808/EN.Certificate.RowMoves326337.m145;v04629/E\
    N.Certificate.RowMoves326337.m114 v06790/EN.Certificate.RowMoves326337.m144;v04581/EN.Certific\
    ate.RowMoves326337.m115 v06706/EN.Certificate.RowMoves326337.m145;v04611/EN.Certificate.RowMov\
    es326337.m115 v06763/EN.Certificate.RowMoves326337.m145;v04628/EN.Certificate.RowMoves326337.m\
    115 v06789/EN.Certificate.RowMoves326337.m145;v04171/EN.Certificate.RowMoves326337.m116 v05776\
    /EN.Certificate.RowMoves326337.m146;v04201/EN.Certificate.RowMoves326337.m116 v05811/EN.Certif\
    icate.RowMoves326337.m147;v04147/EN.Certificate.RowMoves326337.m116 v05728/EN.Certificate.RowM\
    oves326337.m147;v04195/EN.Certificate.RowMoves326337.m116 v05792/EN.Certificate.RowMoves326337\
    .m147;v04176/EN.Certificate.RowMoves326337.m117 v05736/EN.Certificate.RowMoves326337.m146;v042\
    06/EN.Certificate.RowMoves326337.m117 v05804/EN.Certificate.RowMoves326337.m147;v04662/EN.Cert\
    ificate.RowMoves326337.m118 v06907/EN.Certificate.RowMoves326337.m148;v04687/EN.Certificate.Ro\
    wMoves326337.m120 v07008/EN.Certificate.RowMoves326337.m149;v04692/EN.Certificate.RowMoves3263\
    37.m118 v06990/EN.Certificate.RowMoves326337.m148;v04661/EN.Certificate.RowMoves326337.m120 v0\
    6906/EN.Certificate.RowMoves326337.m149;v04682/EN.Certificate.RowMoves326337.m120 v06963/EN.Ce\
    rtificate.RowMoves326337.m149;v04666/EN.Certificate.RowMoves326337.m186 v06852/EN.Certificate.\
    RowMoves326337.m149;v04691/EN.Certificate.RowMoves326337.m184 v06989/EN.Certificate.RowMoves32\
    6337.m149;v00933/EN.Certificate.RowMoves326337.m5;v04813/EN.Certificate.RowMoves326337.m122 v0\
    7243/EN.Certificate.RowMoves326337.m150;v00990/EN.Certificate.RowMoves326337.m7;v04849/EN.Cert\
    ificate.RowMoves326337.m123 v07294/EN.Certificate.RowMoves326337.m151;v00930/EN.Certificate.Ro\
    wMoves326337.m7;v04812/EN.Certificate.RowMoves326337.m123 v07242/EN.Certificate.RowMoves326337\
    .m151;v00977/EN.Certificate.RowMoves326337.m6;v04779/EN.Certificate.RowMoves326337.m123 v07272\
    /EN.Certificate.RowMoves326337.m151;v04843/EN.Certificate.RowMoves326337.m123 v07289/EN.Certif\
    icate.RowMoves326337.m151;v05530/EN.Certificate.RowMoves326337.m124 v07746/EN.Certificate.RowM\
    oves326337.m152;v05670/EN.Certificate.RowMoves326337.m124 v07864/EN.Certificate.RowMoves326337\
    .m152;v05656/EN.Certificate.RowMoves326337.m124 v07838/EN.Certificate.RowMoves326337.m152;v056\
    07/EN.Certificate.RowMoves326337.m124 v07778/EN.Certificate.RowMoves326337.m152;v05572/EN.Cert\
    ificate.RowMoves326337.m124 v07819/EN.Certificate.RowMoves326337.m152;v05677/EN.Certificate.Ro\
    wMoves326337.m124 v07858/EN.Certificate.RowMoves326337.m152;v04878/EN.Certificate.RowMoves3263\
    37.m125 v07353/EN.Certificate.RowMoves326337.m153;v04897/EN.Certificate.RowMoves326337.m128 v0\
    7404/EN.Certificate.RowMoves326337.m154;v04876/EN.Certificate.RowMoves326337.m128 v07352/EN.Ce\
    rtificate.RowMoves326337.m154;v04883/EN.Certificate.RowMoves326337.m193 v07382/EN.Certificate.\
    RowMoves326337.m154;v04883/EN.Certificate.RowMoves326337.m194 v07322/EN.Certificate.RowMoves32\
    6337.m154;v04902/EN.Certificate.RowMoves326337.m128 v07399/EN.Certificate.RowMoves326337.m154;\
    v05731/EN.Certificate.RowMoves326337.m129 v07946/EN.Certificate.RowMoves326337.m155;v05814/EN.\
    Certificate.RowMoves326337.m129 v08064/EN.Certificate.RowMoves326337.m155;v05807/EN.Certificat\
    e.RowMoves326337.m129 v08038/EN.Certificate.RowMoves326337.m155;v05777/EN.Certificate.RowMoves\
    326337.m130 v07978/EN.Certificate.RowMoves326337.m155;v05771/EN.Certificate.RowMoves326337.m12\
    9 v08019/EN.Certificate.RowMoves326337.m155;v05737/EN.Certificate.RowMoves326337.m130 v07908/E\
    N.Certificate.RowMoves326337.m155;v05819/EN.Certificate.RowMoves326337.m130 v08058/EN.Certific\
    ate.RowMoves326337.m155;v05604/EN.Certificate.RowMoves326337.m131 v07777/EN.Certificate.RowMov\
    es326337.m156;v05667/EN.Certificate.RowMoves326337.m131 v07863/EN.Certificate.RowMoves326337.m\
    156;v05527/EN.Certificate.RowMoves326337.m131 v07745/EN.Certificate.RowMoves326337.m156;v05569\
    /EN.Certificate.RowMoves326337.m131 v07818/EN.Certificate.RowMoves326337.m156;v05653/EN.Certif\
    icate.RowMoves326337.m131 v07837/EN.Certificate.RowMoves326337.m156;v05674/EN.Certificate.RowM\
    oves326337.m131 v07857/EN.Certificate.RowMoves326337.m156;v06707/EN.Certificate.RowMoves326337\
    .m132 v08104/EN.Certificate.RowMoves326337.m157;v06808/EN.Certificate.RowMoves326337.m133 v081\
    35/EN.Certificate.RowMoves326337.m158;v06790/EN.Certificate.RowMoves326337.m132 v08104/EN.Cert\
    ificate.RowMoves326337.m233;v06706/EN.Certificate.RowMoves326337.m133 v08103/EN.Certificate.Ro\
    wMoves326337.m158;v06738/EN.Certificate.RowMoves326337.m133 v08130/EN.Certificate.RowMoves3263\
    37.m158;v06789/EN.Certificate.RowMoves326337.m133 v08103/EN.Certificate.RowMoves326337.m159;v0\
    6802/EN.Certificate.RowMoves326337.m133 v08130/EN.Certificate.RowMoves326337.m159;v05776/EN.Ce\
    rtificate.RowMoves326337.m134 v07977/EN.Certificate.RowMoves326337.m160;v05811/EN.Certificate.\
    RowMoves326337.m135 v08063/EN.Certificate.RowMoves326337.m160;v05728/EN.Certificate.RowMoves32\
    6337.m135 v07945/EN.Certificate.RowMoves326337.m160;v05768/EN.Certificate.RowMoves326337.m135 \
    v08018/EN.Certificate.RowMoves326337.m160;v05736/EN.Certificate.RowMoves326337.m134 v07907/EN.\
    Certificate.RowMoves326337.m160;v05804/EN.Certificate.RowMoves326337.m135 v08037/EN.Certificat\
    e.RowMoves326337.m160;v05818/EN.Certificate.RowMoves326337.m135 v08057/EN.Certificate.RowMoves\
    326337.m160;v06907/EN.Certificate.RowMoves326337.m136 v08194/EN.Certificate.RowMoves326337.m16\
    1;v07008/EN.Certificate.RowMoves326337.m137 v08225/EN.Certificate.RowMoves326337.m162;v06990/E\
    N.Certificate.RowMoves326337.m136 v08194/EN.Certificate.RowMoves326337.m242;v06906/EN.Certific\
    ate.RowMoves326337.m137 v08193/EN.Certificate.RowMoves326337.m162;v06938/EN.Certificate.RowMov\
    es326337.m137 v08220/EN.Certificate.RowMoves326337.m162;v06852/EN.Certificate.RowMoves326337.m\
    137 v08155/EN.Certificate.RowMoves326337.m162;v06989/EN.Certificate.RowMoves326337.m137 v08193\
    /EN.Certificate.RowMoves326337.m163;v07002/EN.Certificate.RowMoves326337.m137 v08220/EN.Certif\
    icate.RowMoves326337.m163;v00932/EN.Certificate.RowMoves326337.m4;v00989/EN.Certificate.RowMov\
    es326337.m6;v00929/EN.Certificate.RowMoves326337.m6;v00975/EN.Certificate.RowMoves326337.m6"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 116) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 100, Row016From000Claim (indexAfter (n := 116) 16 j) := by
  exact RowCheck326337.sound (fun j : Fin 100 => Row016From000Test (indexAfter (n := 116) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 116, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 116) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v00301;v00889;v00360;v00922;v00922;v01481;v01597;v01618;v01539;v01576;v0\
      1555;v00323;v01138;v00391;v01133;v00297;v01117;v00356;v01159;v01154;v02063;v02104;v02146\
      \x3bv02046;v02083;v02125;v01480;v01517;v01459;v01496;v01479;v01516;v02306;v02342;v02358;\
      v02289;v02321;v02305;v02341;v00321;v01984;v00387;v02003;v00293;v01966;v00352;v01876;v019\
      29;v02605;v02750;v02694;v02736;v02660;v02770;v02458;v02473;v02432;v02446;v02446;v02489;v\
      02859;v03018;v02976;v02942;v02956;v02837;v02997;v02602;v02597;v02560;v02581;v02576;v0261\
      5;v03123;v03214;v03173;v03106;v03143;v03159;v03193;v02856;v02898;v02801;v02835;v02816;v0\
      2877;v02919;v03369;v03460;v03419;v03352;v03389;v03303;v03405;v03439;v00320;v00386;v00292\
      \x3bv00351"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00301/EN.Certificate.RowMoves326337.m1;v00889/EN.Certificate.RowMoves32\
      6337.m6;v00360/EN.Certificate.RowMoves326337.m1;v00922/EN.Certificate.RowMoves326337.m6;\
      v00922/EN.Certificate.RowMoves326337.m7;v01481/EN.Certificate.RowMoves326337.m8;v01597/E\
      N.Certificate.RowMoves326337.m8;v01618/EN.Certificate.RowMoves326337.m8;v01539/EN.Certif\
      icate.RowMoves326337.m8;v01576/EN.Certificate.RowMoves326337.m8;v01555/EN.Certificate.Ro\
      wMoves326337.m8;v00323/EN.Certificate.RowMoves326337.m0;v01138/EN.Certificate.RowMoves32\
      6337.m10;v00391/EN.Certificate.RowMoves326337.m1;v01133/EN.Certificate.RowMoves326337.m1\
      1;v00297/EN.Certificate.RowMoves326337.m1;v01117/EN.Certificate.RowMoves326337.m11;v0035\
      6/EN.Certificate.RowMoves326337.m1;v01159/EN.Certificate.RowMoves326337.m10;v01154/EN.Ce\
      rtificate.RowMoves326337.m11;v02063/EN.Certificate.RowMoves326337.m13;v02104/EN.Certific\
      ate.RowMoves326337.m13;v02146/EN.Certificate.RowMoves326337.m13;v02046/EN.Certificate.Ro\
      wMoves326337.m13;v02083/EN.Certificate.RowMoves326337.m13;v02125/EN.Certificate.RowMoves\
      326337.m13;v01480/EN.Certificate.RowMoves326337.m14;v01517/EN.Certificate.RowMoves326337\
      .m14;v01459/EN.Certificate.RowMoves326337.m15;v01496/EN.Certificate.RowMoves326337.m15;v\
      01479/EN.Certificate.RowMoves326337.m15;v01516/EN.Certificate.RowMoves326337.m15;v02306/\
      EN.Certificate.RowMoves326337.m18;v02342/EN.Certificate.RowMoves326337.m18;v02358/EN.Cer\
      tificate.RowMoves326337.m20;v02289/EN.Certificate.RowMoves326337.m20;v02321/EN.Certifica\
      te.RowMoves326337.m20;v02305/EN.Certificate.RowMoves326337.m21;v02341/EN.Certificate.Row\
      Moves326337.m20;v00321/EN.Certificate.RowMoves326337.m1;v01984/EN.Certificate.RowMoves32\
      6337.m23;v00387/EN.Certificate.RowMoves326337.m1;v02003/EN.Certificate.RowMoves326337.m2\
      3;v00293/EN.Certificate.RowMoves326337.m1;v01966/EN.Certificate.RowMoves326337.m23;v0035\
      2/EN.Certificate.RowMoves326337.m1;v01876/EN.Certificate.RowMoves326337.m23;v01929/EN.Ce\
      rtificate.RowMoves326337.m23;v02605/EN.Certificate.RowMoves326337.m25;v02750/EN.Certific\
      ate.RowMoves326337.m25;v02694/EN.Certificate.RowMoves326337.m24;v02736/EN.Certificate.Ro\
      wMoves326337.m25;v02660/EN.Certificate.RowMoves326337.m25;v02770/EN.Certificate.RowMoves\
      326337.m25;v02458/EN.Certificate.RowMoves326337.m31;v02473/EN.Certificate.RowMoves326337\
      .m31;v02432/EN.Certificate.RowMoves326337.m31;v02446/EN.Certificate.RowMoves326337.m31;v\
      02446/EN.Certificate.RowMoves326337.m32;v02489/EN.Certificate.RowMoves326337.m31;v02859/\
      EN.Certificate.RowMoves326337.m33;v03018/EN.Certificate.RowMoves326337.m34;v02976/EN.Cer\
      tificate.RowMoves326337.m34;v02942/EN.Certificate.RowMoves326337.m34;v02956/EN.Certifica\
      te.RowMoves326337.m34;v02837/EN.Certificate.RowMoves326337.m34;v02997/EN.Certificate.Row\
      Moves326337.m34;v02602/EN.Certificate.RowMoves326337.m35;v02597/EN.Certificate.RowMoves3\
      26337.m36;v02560/EN.Certificate.RowMoves326337.m36;v02581/EN.Certificate.RowMoves326337.\
      m35;v02576/EN.Certificate.RowMoves326337.m36;v02615/EN.Certificate.RowMoves326337.m36;v0\
      3123/EN.Certificate.RowMoves326337.m39;v03214/EN.Certificate.RowMoves326337.m39;v03173/E\
      N.Certificate.RowMoves326337.m38;v03106/EN.Certificate.RowMoves326337.m39;v03143/EN.Cert\
      ificate.RowMoves326337.m39;v03159/EN.Certificate.RowMoves326337.m40;v03193/EN.Certificat\
      e.RowMoves326337.m39;v02856/EN.Certificate.RowMoves326337.m42;v02898/EN.Certificate.RowM\
      oves326337.m42;v02801/EN.Certificate.RowMoves326337.m42;v02835/EN.Certificate.RowMoves32\
      6337.m42;v02816/EN.Certificate.RowMoves326337.m42;v02877/EN.Certificate.RowMoves326337.m\
      42;v02919/EN.Certificate.RowMoves326337.m42;v03369/EN.Certificate.RowMoves326337.m45;v03\
      460/EN.Certificate.RowMoves326337.m45;v03419/EN.Certificate.RowMoves326337.m44;v03352/EN\
      .Certificate.RowMoves326337.m45;v03389/EN.Certificate.RowMoves326337.m45;v03303/EN.Certi\
      ficate.RowMoves326337.m45;v03405/EN.Certificate.RowMoves326337.m46;v03439/EN.Certificate\
      .RowMoves326337.m45;v00320/EN.Certificate.RowMoves326337.m1;v00386/EN.Certificate.RowMov\
      es326337.m1;v00292/EN.Certificate.RowMoves326337.m1;v00351/EN.Certificate.RowMoves326337\
      .m1"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 116) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 99, Row017From000Claim (indexAfter (n := 116) 17 j) := by
  exact RowCheck326337.sound (fun j : Fin 99 => Row017From000Test (indexAfter (n := 116) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 116, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 116) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows016From000

end
