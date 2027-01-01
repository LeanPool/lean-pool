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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves326337.P000
public import LeanPool.ErdosNesetril.Replay.RowCheck326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block326.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows024From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v04446 v06977;v04423 v06927;v04434 v06952;v04423 v06894;v01511;v0\
      5301 v08407;v01687;v05385 v08455;v01612;v05259 v08381;v01648;v05364 v08427;v05399 v08461\
      \x3bv06450 v09208;v06604 v09329;v06625 v09309;v06499 v09256;v06576 v09289;v06646 v09343;\
      v05731 v08505;v05807 v08532;v05737 v08510;v05795 v08521;v05771 v08511;v05819 v08536;v068\
      47 v09393;v06984 v09479;v06984 v09466;v06901 v09437;v06958 v09454;v06901 v09399;v07003 v\
      09490;v01510;v07121 v09832;v01686;v07200 v09993;v01610;v07180 v09958;v01647;v07147 v0992\
      3;v07207 v10007;v07643 v10451;v07690 v10668;v07660 v10633;v07699 v10598;v07670 v10556;v0\
      7706 v10682;v07318 v10089;v07394 v10190;v07377 v10168;v07348 v10155;v07348 v10102;v0740\
      0 v10202;v07903 v10771;v08052 v10903;v08033 v10882;v08013 v10862;v07973 v10849;v07941 v1\
      0784;v08059 v10915;v09839 v11112;v09993 v11253;v09888 v11167;v09930 v11193;v10021 v11227\
      \x3bv10028 v11240;v10458 v11522;v10668 v11604;v10640 v11522;v10514 v11574;v10563 v11592;\
      v10696 v11574;v10703 v11592;v10096 v11337;v10190 v11478;v10136 v11392;v10162 v11418;v101\
      09 v11298;v10201 v11452;v10214 v11465;v10778 v11677;v10903 v11759;v10889 v11677;v10823 v\
      11729;v10856 v11747;v10791 v11634;v10914 v11729;v10927 v11747;v01509;v01685;v01609;v0164\
      6"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v04446/EN.Certificate.RowMoves326337.m249 v06977/EN.Certificate.RowMov\
    es326337.m208;v04423/EN.Certificate.RowMoves326337.m169 v06927/EN.Certificate.RowMoves326337.m\
    208;v04434/EN.Certificate.RowMoves326337.m248 v06952/EN.Certificate.RowMoves326337.m208;v04423\
    /EN.Certificate.RowMoves326337.m249 v06894/EN.Certificate.RowMoves326337.m209;v01511/EN.Certif\
    icate.RowMoves326337.m9;v05301/EN.Certificate.RowMoves326337.m173 v08407/EN.Certificate.RowMov\
    es326337.m279;v01687/EN.Certificate.RowMoves326337.m9;v05385/EN.Certificate.RowMoves326337.m17\
    3 v08455/EN.Certificate.RowMoves326337.m210;v01612/EN.Certificate.RowMoves326337.m8;v05259/EN.\
    Certificate.RowMoves326337.m173 v08381/EN.Certificate.RowMoves326337.m210;v01648/EN.Certificat\
    e.RowMoves326337.m9;v05364/EN.Certificate.RowMoves326337.m173 v08427/EN.Certificate.RowMoves32\
    6337.m279;v05399/EN.Certificate.RowMoves326337.m173 v08461/EN.Certificate.RowMoves326337.m279;\
    v06450/EN.Certificate.RowMoves326337.m176 v09208/EN.Certificate.RowMoves326337.m280;v06604/EN.\
    Certificate.RowMoves326337.m176 v09329/EN.Certificate.RowMoves326337.m211;v06625/EN.Certificat\
    e.RowMoves326337.m176 v09309/EN.Certificate.RowMoves326337.m280;v06499/EN.Certificate.RowMoves\
    326337.m176 v09256/EN.Certificate.RowMoves326337.m211;v06576/EN.Certificate.RowMoves326337.m17\
    6 v09289/EN.Certificate.RowMoves326337.m280;v06646/EN.Certificate.RowMoves326337.m176 v09343/E\
    N.Certificate.RowMoves326337.m280;v05731/EN.Certificate.RowMoves326337.m179 v08505/EN.Certific\
    ate.RowMoves326337.m281;v05807/EN.Certificate.RowMoves326337.m179 v08532/EN.Certificate.RowMov\
    es326337.m212;v05737/EN.Certificate.RowMoves326337.m180 v08510/EN.Certificate.RowMoves326337.m\
    214;v05795/EN.Certificate.RowMoves326337.m179 v08521/EN.Certificate.RowMoves326337.m283;v05771\
    /EN.Certificate.RowMoves326337.m179 v08511/EN.Certificate.RowMoves326337.m282;v05819/EN.Certif\
    icate.RowMoves326337.m180 v08536/EN.Certificate.RowMoves326337.m215;v06847/EN.Certificate.RowM\
    oves326337.m188 v09393/EN.Certificate.RowMoves326337.m285;v06984/EN.Certificate.RowMoves326337\
    .m188 v09479/EN.Certificate.RowMoves326337.m216;v06984/EN.Certificate.RowMoves326337.m189 v094\
    66/EN.Certificate.RowMoves326337.m285;v06901/EN.Certificate.RowMoves326337.m188 v09437/EN.Cert\
    ificate.RowMoves326337.m216;v06958/EN.Certificate.RowMoves326337.m188 v09454/EN.Certificate.Ro\
    wMoves326337.m285;v06901/EN.Certificate.RowMoves326337.m189 v09399/EN.Certificate.RowMoves3263\
    37.m286;v07003/EN.Certificate.RowMoves326337.m188 v09490/EN.Certificate.RowMoves326337.m217;v0\
    1510/EN.Certificate.RowMoves326337.m9;v07121/EN.Certificate.RowMoves326337.m261 v09832/EN.Cert\
    ificate.RowMoves326337.m220;v01686/EN.Certificate.RowMoves326337.m8;v07200/EN.Certificate.RowM\
    oves326337.m190 v09993/EN.Certificate.RowMoves326337.m220;v01610/EN.Certificate.RowMoves326337\
    .m8;v07180/EN.Certificate.RowMoves326337.m190 v09958/EN.Certificate.RowMoves326337.m220;v01647\
    /EN.Certificate.RowMoves326337.m9;v07147/EN.Certificate.RowMoves326337.m261 v09923/EN.Certific\
    ate.RowMoves326337.m220;v07207/EN.Certificate.RowMoves326337.m261 v10007/EN.Certificate.RowMov\
    es326337.m220;v07643/EN.Certificate.RowMoves326337.m262 v10451/EN.Certificate.RowMoves326337.m\
    222;v07690/EN.Certificate.RowMoves326337.m191 v10668/EN.Certificate.RowMoves326337.m222;v07660\
    /EN.Certificate.RowMoves326337.m262 v10633/EN.Certificate.RowMoves326337.m222;v07699/EN.Certif\
    icate.RowMoves326337.m192 v10598/EN.Certificate.RowMoves326337.m222;v07670/EN.Certificate.RowM\
    oves326337.m263 v10556/EN.Certificate.RowMoves326337.m222;v07706/EN.Certificate.RowMoves326337\
    .m262 v10682/EN.Certificate.RowMoves326337.m222;v07318/EN.Certificate.RowMoves326337.m264 v100\
    89/EN.Certificate.RowMoves326337.m225;v07394/EN.Certificate.RowMoves326337.m196 v10190/EN.Cert\
    ificate.RowMoves326337.m225;v07377/EN.Certificate.RowMoves326337.m196 v10168/EN.Certificate.Ro\
    wMoves326337.m226;v07348/EN.Certificate.RowMoves326337.m264 v10155/EN.Certificate.RowMoves3263\
    37.m225;v07348/EN.Certificate.RowMoves326337.m265 v10102/EN.Certificate.RowMoves326337.m226;v0\
    7400/EN.Certificate.RowMoves326337.m264 v10202/EN.Certificate.RowMoves326337.m225;v07903/EN.Ce\
    rtificate.RowMoves326337.m266 v10771/EN.Certificate.RowMoves326337.m228;v08052/EN.Certificate.\
    RowMoves326337.m198 v10903/EN.Certificate.RowMoves326337.m228;v08033/EN.Certificate.RowMoves32\
    6337.m266 v10882/EN.Certificate.RowMoves326337.m228;v08013/EN.Certificate.RowMoves326337.m198 \
    v10862/EN.Certificate.RowMoves326337.m229;v07973/EN.Certificate.RowMoves326337.m266 v10849/EN.\
    Certificate.RowMoves326337.m228;v07941/EN.Certificate.RowMoves326337.m266 v10784/EN.Certificat\
    e.RowMoves326337.m229;v08059/EN.Certificate.RowMoves326337.m266 v10915/EN.Certificate.RowMoves\
    326337.m228;v09839/EN.Certificate.RowMoves326337.m199 v11112/EN.Certificate.RowMoves326337.m30\
    0;v09993/EN.Certificate.RowMoves326337.m199 v11253/EN.Certificate.RowMoves326337.m231;v09888/E\
    N.Certificate.RowMoves326337.m199 v11167/EN.Certificate.RowMoves326337.m231;v09930/EN.Certific\
    ate.RowMoves326337.m199 v11193/EN.Certificate.RowMoves326337.m300;v10021/EN.Certificate.RowMov\
    es326337.m199 v11227/EN.Certificate.RowMoves326337.m231;v10028/EN.Certificate.RowMoves326337.m\
    199 v11240/EN.Certificate.RowMoves326337.m300;v10458/EN.Certificate.RowMoves326337.m200 v11522\
    /EN.Certificate.RowMoves326337.m301;v10668/EN.Certificate.RowMoves326337.m200 v11604/EN.Certif\
    icate.RowMoves326337.m237;v10640/EN.Certificate.RowMoves326337.m200 v11522/EN.Certificate.RowM\
    oves326337.m302;v10514/EN.Certificate.RowMoves326337.m200 v11574/EN.Certificate.RowMoves326337\
    .m237;v10563/EN.Certificate.RowMoves326337.m200 v11592/EN.Certificate.RowMoves326337.m301;v106\
    96/EN.Certificate.RowMoves326337.m200 v11574/EN.Certificate.RowMoves326337.m238;v10703/EN.Cert\
    ificate.RowMoves326337.m200 v11592/EN.Certificate.RowMoves326337.m302;v10096/EN.Certificate.Ro\
    wMoves326337.m201 v11337/EN.Certificate.RowMoves326337.m303;v10190/EN.Certificate.RowMoves3263\
    37.m201 v11478/EN.Certificate.RowMoves326337.m240;v10136/EN.Certificate.RowMoves326337.m201 v1\
    1392/EN.Certificate.RowMoves326337.m240;v10162/EN.Certificate.RowMoves326337.m201 v11418/EN.Ce\
    rtificate.RowMoves326337.m303;v10109/EN.Certificate.RowMoves326337.m202 v11298/EN.Certificate.\
    RowMoves326337.m303;v10201/EN.Certificate.RowMoves326337.m202 v11452/EN.Certificate.RowMoves32\
    6337.m240;v10214/EN.Certificate.RowMoves326337.m202 v11465/EN.Certificate.RowMoves326337.m303;\
    v10778/EN.Certificate.RowMoves326337.m203 v11677/EN.Certificate.RowMoves326337.m304;v10903/EN.\
    Certificate.RowMoves326337.m203 v11759/EN.Certificate.RowMoves326337.m246;v10889/EN.Certificat\
    e.RowMoves326337.m203 v11677/EN.Certificate.RowMoves326337.m305;v10823/EN.Certificate.RowMoves\
    326337.m203 v11729/EN.Certificate.RowMoves326337.m246;v10856/EN.Certificate.RowMoves326337.m20\
    3 v11747/EN.Certificate.RowMoves326337.m304;v10791/EN.Certificate.RowMoves326337.m204 v11634/E\
    N.Certificate.RowMoves326337.m304;v10914/EN.Certificate.RowMoves326337.m204 v11729/EN.Certific\
    ate.RowMoves326337.m247;v10927/EN.Certificate.RowMoves326337.m204 v11747/EN.Certificate.RowMov\
    es326337.m305;v01509/EN.Certificate.RowMoves326337.m9;v01685/EN.Certificate.RowMoves326337.m8;\
    v01609/EN.Certificate.RowMoves326337.m8;v01646/EN.Certificate.RowMoves326337.m9"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 116) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 92, Row024From000Claim (indexAfter (n := 116) 24 j) := by
  exact RowCheck326337.sound (fun j : Fin 92 => Row024From000Test (indexAfter (n := 116) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 116, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 116) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v04398 v06914;v04410 v06920;v04404 v06873;v01475;v05224 v08353;v\
      01591;v05245 v08367;v01533;v05217 v08340;v01570;v05238 v08360;v05252 v08374;v06415 v0918\
      9;v06485 v09249;v06492 v09242;v06464 v09222;v06478 v09235;v06506 v09263;v05696 v08492;v0\
      5723 v08503;v05690 v08480;v05716 v08496;v05709 v08491;v05730 v08502;v06822 v09374;v0688\
      7 v09430;v06894 v09423;v06860 v09406;v06880 v09417;v06866 v09373;v06908 v09429;v01473;v0\
      7114 v09825;v01589;v07173 v09965;v01531;v07160 v09951;v01568;v07140 v09916;v07187 v09979\
      \x3bv07642 v10437;v07695 v10605;v07671 v10591;v07683 v10584;v07659 v10542;v07705 v10619;\
      v07312 v10082;v07371 v10175;v07360 v10142;v07341 v10148;v07341 v10074;v07383 v10161;v078\
      90 v10757;v08006 v10869;v07999 v10841;v07986 v10829;v07960 v10835;v07928 v10749;v08020 v\
      10855;v09811 v11086;v09881 v11160;v09860 v11119;v09867 v11132;v09895 v11139;v09902 v1115\
      3;v10423 v11491;v10507 v11567;v10500 v11509;v10479 v11529;v10486 v11542;v10521 v11549;v1\
      0528 v11560;v10068 v11311;v10129 v11385;v10115 v11344;v10122 v11357;v10067 v11272;v1012\
      8 v11364;v10135 v11378;v10743 v11646;v10816 v11722;v10809 v11664;v10797 v11684;v10804 v1\
      1697;v10742 v11621;v10815 v11704;v10822 v11715;v01472;v01588;v01530;v01567"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v04398/EN.Certificate.RowMoves326337.m169 v06914/EN.Certificate.\
      RowMoves326337.m208;v04410/EN.Certificate.RowMoves326337.m169 v06920/EN.Certificate.RowM\
      oves326337.m208;v04404/EN.Certificate.RowMoves326337.m170 v06873/EN.Certificate.RowMoves\
      326337.m209;v01475/EN.Certificate.RowMoves326337.m8;v05224/EN.Certificate.RowMoves326337\
      .m173 v08353/EN.Certificate.RowMoves326337.m210;v01591/EN.Certificate.RowMoves326337.m8;\
      v05245/EN.Certificate.RowMoves326337.m173 v08367/EN.Certificate.RowMoves326337.m210;v015\
      33/EN.Certificate.RowMoves326337.m8;v05217/EN.Certificate.RowMoves326337.m173 v08340/EN.\
      Certificate.RowMoves326337.m210;v01570/EN.Certificate.RowMoves326337.m8;v05238/EN.Certif\
      icate.RowMoves326337.m173 v08360/EN.Certificate.RowMoves326337.m210;v05252/EN.Certificat\
      e.RowMoves326337.m173 v08374/EN.Certificate.RowMoves326337.m210;v06415/EN.Certificate.Ro\
      wMoves326337.m176 v09189/EN.Certificate.RowMoves326337.m211;v06485/EN.Certificate.RowMov\
      es326337.m176 v09249/EN.Certificate.RowMoves326337.m211;v06492/EN.Certificate.RowMoves32\
      6337.m176 v09242/EN.Certificate.RowMoves326337.m211;v06464/EN.Certificate.RowMoves326337\
      .m176 v09222/EN.Certificate.RowMoves326337.m211;v06478/EN.Certificate.RowMoves326337.m17\
      6 v09235/EN.Certificate.RowMoves326337.m211;v06506/EN.Certificate.RowMoves326337.m176 v0\
      9263/EN.Certificate.RowMoves326337.m211;v05696/EN.Certificate.RowMoves326337.m180 v08492\
      /EN.Certificate.RowMoves326337.m214;v05723/EN.Certificate.RowMoves326337.m180 v08503/EN.\
      Certificate.RowMoves326337.m214;v05690/EN.Certificate.RowMoves326337.m180 v08480/EN.Cert\
      ificate.RowMoves326337.m215;v05716/EN.Certificate.RowMoves326337.m180 v08496/EN.Certific\
      ate.RowMoves326337.m215;v05709/EN.Certificate.RowMoves326337.m180 v08491/EN.Certificate.\
      RowMoves326337.m215;v05730/EN.Certificate.RowMoves326337.m180 v08502/EN.Certificate.RowM\
      oves326337.m215;v06822/EN.Certificate.RowMoves326337.m188 v09374/EN.Certificate.RowMoves\
      326337.m216;v06887/EN.Certificate.RowMoves326337.m188 v09430/EN.Certificate.RowMoves3263\
      37.m216;v06894/EN.Certificate.RowMoves326337.m188 v09423/EN.Certificate.RowMoves326337.m\
      217;v06860/EN.Certificate.RowMoves326337.m188 v09406/EN.Certificate.RowMoves326337.m217;\
      v06880/EN.Certificate.RowMoves326337.m188 v09417/EN.Certificate.RowMoves326337.m217;v068\
      66/EN.Certificate.RowMoves326337.m188 v09373/EN.Certificate.RowMoves326337.m217;v06908/E\
      N.Certificate.RowMoves326337.m188 v09429/EN.Certificate.RowMoves326337.m217;v01473/EN.Ce\
      rtificate.RowMoves326337.m8;v07114/EN.Certificate.RowMoves326337.m190 v09825/EN.Certific\
      ate.RowMoves326337.m220;v01589/EN.Certificate.RowMoves326337.m8;v07173/EN.Certificate.Ro\
      wMoves326337.m190 v09965/EN.Certificate.RowMoves326337.m220;v01531/EN.Certificate.RowMov\
      es326337.m8;v07160/EN.Certificate.RowMoves326337.m190 v09951/EN.Certificate.RowMoves3263\
      37.m220;v01568/EN.Certificate.RowMoves326337.m8;v07140/EN.Certificate.RowMoves326337.m19\
      0 v09916/EN.Certificate.RowMoves326337.m220;v07187/EN.Certificate.RowMoves326337.m190 v0\
      9979/EN.Certificate.RowMoves326337.m220;v07642/EN.Certificate.RowMoves326337.m192 v10437\
      /EN.Certificate.RowMoves326337.m222;v07695/EN.Certificate.RowMoves326337.m192 v10605/EN.\
      Certificate.RowMoves326337.m222;v07671/EN.Certificate.RowMoves326337.m191 v10591/EN.Cert\
      ificate.RowMoves326337.m222;v07683/EN.Certificate.RowMoves326337.m192 v10584/EN.Certific\
      ate.RowMoves326337.m222;v07659/EN.Certificate.RowMoves326337.m192 v10542/EN.Certificate.\
      RowMoves326337.m222;v07705/EN.Certificate.RowMoves326337.m192 v10619/EN.Certificate.RowM\
      oves326337.m222;v07312/EN.Certificate.RowMoves326337.m196 v10082/EN.Certificate.RowMoves\
      326337.m225;v07371/EN.Certificate.RowMoves326337.m196 v10175/EN.Certificate.RowMoves3263\
      37.m226;v07360/EN.Certificate.RowMoves326337.m196 v10142/EN.Certificate.RowMoves326337.m\
      226;v07341/EN.Certificate.RowMoves326337.m196 v10148/EN.Certificate.RowMoves326337.m226;\
      v07341/EN.Certificate.RowMoves326337.m197 v10074/EN.Certificate.RowMoves326337.m226;v073\
      83/EN.Certificate.RowMoves326337.m196 v10161/EN.Certificate.RowMoves326337.m226;v07890/E\
      N.Certificate.RowMoves326337.m198 v10757/EN.Certificate.RowMoves326337.m228;v08006/EN.Ce\
      rtificate.RowMoves326337.m198 v10869/EN.Certificate.RowMoves326337.m229;v07999/EN.Certif\
      icate.RowMoves326337.m198 v10841/EN.Certificate.RowMoves326337.m229;v07986/EN.Certificat\
      e.RowMoves326337.m198 v10829/EN.Certificate.RowMoves326337.m229;v07960/EN.Certificate.Ro\
      wMoves326337.m198 v10835/EN.Certificate.RowMoves326337.m229;v07928/EN.Certificate.RowMov\
      es326337.m198 v10749/EN.Certificate.RowMoves326337.m229;v08020/EN.Certificate.RowMoves32\
      6337.m198 v10855/EN.Certificate.RowMoves326337.m229;v09811/EN.Certificate.RowMoves326337\
      .m199 v11086/EN.Certificate.RowMoves326337.m231;v09881/EN.Certificate.RowMoves326337.m19\
      9 v11160/EN.Certificate.RowMoves326337.m231;v09860/EN.Certificate.RowMoves326337.m199 v1\
      1119/EN.Certificate.RowMoves326337.m231;v09867/EN.Certificate.RowMoves326337.m199 v11132\
      /EN.Certificate.RowMoves326337.m231;v09895/EN.Certificate.RowMoves326337.m199 v11139/EN.\
      Certificate.RowMoves326337.m231;v09902/EN.Certificate.RowMoves326337.m199 v11153/EN.Cert\
      ificate.RowMoves326337.m231;v10423/EN.Certificate.RowMoves326337.m200 v11491/EN.Certific\
      ate.RowMoves326337.m237;v10507/EN.Certificate.RowMoves326337.m200 v11567/EN.Certificate.\
      RowMoves326337.m237;v10500/EN.Certificate.RowMoves326337.m200 v11509/EN.Certificate.RowM\
      oves326337.m238;v10479/EN.Certificate.RowMoves326337.m200 v11529/EN.Certificate.RowMoves\
      326337.m237;v10486/EN.Certificate.RowMoves326337.m200 v11542/EN.Certificate.RowMoves3263\
      37.m237;v10521/EN.Certificate.RowMoves326337.m200 v11549/EN.Certificate.RowMoves326337.m\
      237;v10528/EN.Certificate.RowMoves326337.m200 v11560/EN.Certificate.RowMoves326337.m237;\
      v10068/EN.Certificate.RowMoves326337.m201 v11311/EN.Certificate.RowMoves326337.m240;v101\
      29/EN.Certificate.RowMoves326337.m201 v11385/EN.Certificate.RowMoves326337.m240;v10115/E\
      N.Certificate.RowMoves326337.m202 v11344/EN.Certificate.RowMoves326337.m240;v10122/EN.Ce\
      rtificate.RowMoves326337.m201 v11357/EN.Certificate.RowMoves326337.m240;v10067/EN.Certif\
      icate.RowMoves326337.m202 v11272/EN.Certificate.RowMoves326337.m240;v10128/EN.Certificat\
      e.RowMoves326337.m202 v11364/EN.Certificate.RowMoves326337.m240;v10135/EN.Certificate.Ro\
      wMoves326337.m202 v11378/EN.Certificate.RowMoves326337.m240;v10743/EN.Certificate.RowMov\
      es326337.m203 v11646/EN.Certificate.RowMoves326337.m246;v10816/EN.Certificate.RowMoves32\
      6337.m203 v11722/EN.Certificate.RowMoves326337.m246;v10809/EN.Certificate.RowMoves326337\
      .m204 v11664/EN.Certificate.RowMoves326337.m247;v10797/EN.Certificate.RowMoves326337.m20\
      4 v11684/EN.Certificate.RowMoves326337.m246;v10804/EN.Certificate.RowMoves326337.m203 v1\
      1697/EN.Certificate.RowMoves326337.m246;v10742/EN.Certificate.RowMoves326337.m204 v11621\
      /EN.Certificate.RowMoves326337.m246;v10815/EN.Certificate.RowMoves326337.m204 v11704/EN.\
      Certificate.RowMoves326337.m246;v10822/EN.Certificate.RowMoves326337.m204 v11715/EN.Cert\
      ificate.RowMoves326337.m246;v01472/EN.Certificate.RowMoves326337.m8;v01588/EN.Certificat\
      e.RowMoves326337.m8;v01530/EN.Certificate.RowMoves326337.m8;v01567/EN.Certificate.RowMov\
      es326337.m8"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 116) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 91, Row025From000Claim (indexAfter (n := 116) 25 j) := by
  exact RowCheck326337.sound (fun j : Fin 91 => Row025From000Test (indexAfter (n := 116) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 116, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 116) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows024From000
end
end
end

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows024From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v04428 v06945;v04410 v06880;v01492;v05280 v08401;v01649;v05350 \
      v08427;v01570;v05238 v08360;v01629;v05343 v08421;v05357 v08434;v06429 v09195;v06562 v092\
      89;v06569 v09282;v06478 v09235;v06555 v09276;v06583 v09296;v05717 v08498;v05788 v08521;v\
      05716 v08496;v05783 v08516;v05757 v08497;v05794 v08520;v06834 v09380;v06952 v09454;v0695\
      2 v09447;v06880 v09417;v06945 v09442;v06880 v09379;v06964 v09453;v01491;v07107 v09818;v0\
      1647;v07147 v09930;v01568;v07140 v09916;v01628;v07133 v09909;v07153 v09944;v07635 v10430\
      \x3bv07670 v10563;v07664 v10549;v07659 v10542;v07652 v10535;v07676 v10577;v07306 v10075;\
      v07348 v10162;v07341 v10148;v07329 v10143;v07334 v10081;v07354 v10176;v07883 v10750;v079\
      73 v10856;v07966 v10842;v07960 v10835;v07953 v10830;v07921 v10756;v07979 v10870;v09818 v\
      11092;v09923 v11193;v09867 v11132;v09909 v11173;v09937 v11180;v09944 v11186;v10430 v1149\
      7;v10556 v11592;v10549 v11515;v10486 v11542;v10535 v11580;v10570 v11560;v10577 v11586;v1\
      0075 v11317;v10155 v11418;v10122 v11357;v10143 v11398;v10081 v11278;v10169 v11405;v1017\
      6 v11411;v10750 v11652;v10849 v11747;v10842 v11670;v10804 v11697;v10830 v11735;v10756 v1\
      1627;v10863 v11715;v10870 v11741;v01490;v01646;v01567;v01627"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v04428/EN.Certificate.RowMoves326337.m169 v06945/EN.Certificate.RowM\
    oves326337.m208;v04410/EN.Certificate.RowMoves326337.m171 v06880/EN.Certificate.RowMoves326337\
    .m209;v01492/EN.Certificate.RowMoves326337.m9;v05280/EN.Certificate.RowMoves326337.m173 v08401\
    /EN.Certificate.RowMoves326337.m210;v01649/EN.Certificate.RowMoves326337.m8;v05350/EN.Certific\
    ate.RowMoves326337.m173 v08427/EN.Certificate.RowMoves326337.m210;v01570/EN.Certificate.RowMov\
    es326337.m8;v05238/EN.Certificate.RowMoves326337.m173 v08360/EN.Certificate.RowMoves326337.m21\
    0;v01629/EN.Certificate.RowMoves326337.m9;v05343/EN.Certificate.RowMoves326337.m173 v08421/EN.\
    Certificate.RowMoves326337.m210;v05357/EN.Certificate.RowMoves326337.m173 v08434/EN.Certificat\
    e.RowMoves326337.m210;v06429/EN.Certificate.RowMoves326337.m176 v09195/EN.Certificate.RowMoves\
    326337.m211;v06562/EN.Certificate.RowMoves326337.m176 v09289/EN.Certificate.RowMoves326337.m21\
    1;v06569/EN.Certificate.RowMoves326337.m176 v09282/EN.Certificate.RowMoves326337.m211;v06478/E\
    N.Certificate.RowMoves326337.m176 v09235/EN.Certificate.RowMoves326337.m211;v06555/EN.Certific\
    ate.RowMoves326337.m176 v09276/EN.Certificate.RowMoves326337.m211;v06583/EN.Certificate.RowMov\
    es326337.m176 v09296/EN.Certificate.RowMoves326337.m211;v05717/EN.Certificate.RowMoves326337.m\
    179 v08498/EN.Certificate.RowMoves326337.m212;v05788/EN.Certificate.RowMoves326337.m180 v08521\
    /EN.Certificate.RowMoves326337.m214;v05716/EN.Certificate.RowMoves326337.m180 v08496/EN.Certif\
    icate.RowMoves326337.m215;v05783/EN.Certificate.RowMoves326337.m180 v08516/EN.Certificate.RowM\
    oves326337.m215;v05757/EN.Certificate.RowMoves326337.m179 v08497/EN.Certificate.RowMoves326337\
    .m213;v05794/EN.Certificate.RowMoves326337.m180 v08520/EN.Certificate.RowMoves326337.m215;v068\
    34/EN.Certificate.RowMoves326337.m188 v09380/EN.Certificate.RowMoves326337.m216;v06952/EN.Cert\
    ificate.RowMoves326337.m188 v09454/EN.Certificate.RowMoves326337.m216;v06952/EN.Certificate.Ro\
    wMoves326337.m189 v09447/EN.Certificate.RowMoves326337.m217;v06880/EN.Certificate.RowMoves3263\
    37.m188 v09417/EN.Certificate.RowMoves326337.m217;v06945/EN.Certificate.RowMoves326337.m188 v0\
    9442/EN.Certificate.RowMoves326337.m217;v06880/EN.Certificate.RowMoves326337.m189 v09379/EN.Ce\
    rtificate.RowMoves326337.m217;v06964/EN.Certificate.RowMoves326337.m188 v09453/EN.Certificate.\
    RowMoves326337.m217;v01491/EN.Certificate.RowMoves326337.m8;v07107/EN.Certificate.RowMoves3263\
    37.m190 v09818/EN.Certificate.RowMoves326337.m220;v01647/EN.Certificate.RowMoves326337.m8;v071\
    47/EN.Certificate.RowMoves326337.m190 v09930/EN.Certificate.RowMoves326337.m220;v01568/EN.Cert\
    ificate.RowMoves326337.m8;v07140/EN.Certificate.RowMoves326337.m190 v09916/EN.Certificate.RowM\
    oves326337.m220;v01628/EN.Certificate.RowMoves326337.m8;v07133/EN.Certificate.RowMoves326337.m\
    190 v09909/EN.Certificate.RowMoves326337.m220;v07153/EN.Certificate.RowMoves326337.m190 v09944\
    /EN.Certificate.RowMoves326337.m220;v07635/EN.Certificate.RowMoves326337.m192 v10430/EN.Certif\
    icate.RowMoves326337.m222;v07670/EN.Certificate.RowMoves326337.m192 v10563/EN.Certificate.RowM\
    oves326337.m222;v07664/EN.Certificate.RowMoves326337.m192 v10549/EN.Certificate.RowMoves326337\
    .m222;v07659/EN.Certificate.RowMoves326337.m192 v10542/EN.Certificate.RowMoves326337.m222;v076\
    52/EN.Certificate.RowMoves326337.m192 v10535/EN.Certificate.RowMoves326337.m222;v07676/EN.Cert\
    ificate.RowMoves326337.m192 v10577/EN.Certificate.RowMoves326337.m222;v07306/EN.Certificate.Ro\
    wMoves326337.m196 v10075/EN.Certificate.RowMoves326337.m225;v07348/EN.Certificate.RowMoves3263\
    37.m196 v10162/EN.Certificate.RowMoves326337.m225;v07341/EN.Certificate.RowMoves326337.m196 v1\
    0148/EN.Certificate.RowMoves326337.m226;v07329/EN.Certificate.RowMoves326337.m196 v10143/EN.Ce\
    rtificate.RowMoves326337.m225;v07334/EN.Certificate.RowMoves326337.m196 v10081/EN.Certificate.\
    RowMoves326337.m226;v07354/EN.Certificate.RowMoves326337.m196 v10176/EN.Certificate.RowMoves32\
    6337.m225;v07883/EN.Certificate.RowMoves326337.m198 v10750/EN.Certificate.RowMoves326337.m228;\
    v07973/EN.Certificate.RowMoves326337.m198 v10856/EN.Certificate.RowMoves326337.m228;v07966/EN.\
    Certificate.RowMoves326337.m198 v10842/EN.Certificate.RowMoves326337.m228;v07960/EN.Certificat\
    e.RowMoves326337.m198 v10835/EN.Certificate.RowMoves326337.m229;v07953/EN.Certificate.RowMoves\
    326337.m198 v10830/EN.Certificate.RowMoves326337.m228;v07921/EN.Certificate.RowMoves326337.m19\
    8 v10756/EN.Certificate.RowMoves326337.m229;v07979/EN.Certificate.RowMoves326337.m198 v10870/E\
    N.Certificate.RowMoves326337.m228;v09818/EN.Certificate.RowMoves326337.m199 v11092/EN.Certific\
    ate.RowMoves326337.m231;v09923/EN.Certificate.RowMoves326337.m199 v11193/EN.Certificate.RowMov\
    es326337.m231;v09867/EN.Certificate.RowMoves326337.m199 v11132/EN.Certificate.RowMoves326337.m\
    231;v09909/EN.Certificate.RowMoves326337.m199 v11173/EN.Certificate.RowMoves326337.m231;v09937\
    /EN.Certificate.RowMoves326337.m199 v11180/EN.Certificate.RowMoves326337.m231;v09944/EN.Certif\
    icate.RowMoves326337.m199 v11186/EN.Certificate.RowMoves326337.m231;v10430/EN.Certificate.RowM\
    oves326337.m200 v11497/EN.Certificate.RowMoves326337.m237;v10556/EN.Certificate.RowMoves326337\
    .m200 v11592/EN.Certificate.RowMoves326337.m237;v10549/EN.Certificate.RowMoves326337.m200 v115\
    15/EN.Certificate.RowMoves326337.m238;v10486/EN.Certificate.RowMoves326337.m200 v11542/EN.Cert\
    ificate.RowMoves326337.m237;v10535/EN.Certificate.RowMoves326337.m200 v11580/EN.Certificate.Ro\
    wMoves326337.m237;v10570/EN.Certificate.RowMoves326337.m200 v11560/EN.Certificate.RowMoves3263\
    37.m238;v10577/EN.Certificate.RowMoves326337.m200 v11586/EN.Certificate.RowMoves326337.m237;v1\
    0075/EN.Certificate.RowMoves326337.m201 v11317/EN.Certificate.RowMoves326337.m240;v10155/EN.Ce\
    rtificate.RowMoves326337.m201 v11418/EN.Certificate.RowMoves326337.m240;v10122/EN.Certificate.\
    RowMoves326337.m201 v11357/EN.Certificate.RowMoves326337.m240;v10143/EN.Certificate.RowMoves32\
    6337.m201 v11398/EN.Certificate.RowMoves326337.m240;v10081/EN.Certificate.RowMoves326337.m202 \
    v11278/EN.Certificate.RowMoves326337.m240;v10169/EN.Certificate.RowMoves326337.m201 v11405/EN.\
    Certificate.RowMoves326337.m240;v10176/EN.Certificate.RowMoves326337.m201 v11411/EN.Certificat\
    e.RowMoves326337.m240;v10750/EN.Certificate.RowMoves326337.m203 v11652/EN.Certificate.RowMoves\
    326337.m246;v10849/EN.Certificate.RowMoves326337.m203 v11747/EN.Certificate.RowMoves326337.m24\
    6;v10842/EN.Certificate.RowMoves326337.m203 v11670/EN.Certificate.RowMoves326337.m247;v10804/E\
    N.Certificate.RowMoves326337.m203 v11697/EN.Certificate.RowMoves326337.m246;v10830/EN.Certific\
    ate.RowMoves326337.m203 v11735/EN.Certificate.RowMoves326337.m246;v10756/EN.Certificate.RowMov\
    es326337.m204 v11627/EN.Certificate.RowMoves326337.m246;v10863/EN.Certificate.RowMoves326337.m\
    203 v11715/EN.Certificate.RowMoves326337.m247;v10870/EN.Certificate.RowMoves326337.m203 v11741\
    /EN.Certificate.RowMoves326337.m246;v01490/EN.Certificate.RowMoves326337.m8;v01646/EN.Certific\
    ate.RowMoves326337.m8;v01567/EN.Certificate.RowMoves326337.m8;v01627/EN.Certificate.RowMoves32\
    6337.m8"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 116) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 90, Row026From000Claim (indexAfter (n := 116) 26 j) := by
  exact RowCheck326337.sound (fun j : Fin 90 => Row026From000Test (indexAfter (n := 116) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 116, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 116) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v04404 v06866;v01474;v05273 v08353;v01611;v05322 v08381;v01550\
      \x3bv05231 v08347;v01569;v05315 v08360;v05329 v08388;v06422 v09189;v06527 v09256;v06534 \
      v09242;v06471 v09228;v06520 v09235;v06548 v09270;v05710 v08492;v05763 v08510;v05702 v084\
      86;v05756 v08496;v05750 v08491;v05770 v08509;v06828 v09374;v06927 v09437;v06927 v09423;v\
      06873 v09411;v06920 v09417;v06873 v09373;v06939 v09436;v01473;v07114 v09811;v01610;v0718\
      0 v09888;v01549;v07166 v09874;v01568;v07140 v09867;v07187 v09902;v07642 v10423;v07699 v1\
      0514;v07671 v10500;v07689 v10493;v07659 v10486;v07705 v10528;v07312 v10068;v07377 v10136\
      \x3bv07365 v10121;v07341 v10122;v07341 v10067;v07383 v10135;v07890 v10743;v08013 v10823;\
      v07999 v10809;v07992 v10803;v07960 v10804;v07928 v10742;v08020 v10822;v09825 v11086;v099\
      58 v11167;v09874 v11125;v09916 v11132;v09972 v11146;v09979 v11153;v10437 v11491;v10598 v\
      11574;v10591 v11509;v10493 v11535;v10542 v11542;v10612 v11554;v10619 v11560;v10082 v1131\
      1;v10168 v11392;v10121 v11350;v10148 v11357;v10074 v11272;v10154 v11371;v10161 v11378;v1\
      0757 v11646;v10862 v11729;v10841 v11664;v10803 v11690;v10835 v11697;v10749 v11621;v1084\
      8 v11709;v10855 v11715;v01472;v01609;v01548;v01567"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v04404/EN.Certificate.RowMoves326337.m249 v06866/EN.Certificate.Row\
    Moves326337.m208;v01474/EN.Certificate.RowMoves326337.m9;v05273/EN.Certificate.RowMoves326337.\
    m173 v08353/EN.Certificate.RowMoves326337.m279;v01611/EN.Certificate.RowMoves326337.m9;v05322/\
    EN.Certificate.RowMoves326337.m173 v08381/EN.Certificate.RowMoves326337.m279;v01550/EN.Certifi\
    cate.RowMoves326337.m9;v05231/EN.Certificate.RowMoves326337.m173 v08347/EN.Certificate.RowMove\
    s326337.m210;v01569/EN.Certificate.RowMoves326337.m9;v05315/EN.Certificate.RowMoves326337.m17\
    3 v08360/EN.Certificate.RowMoves326337.m279;v05329/EN.Certificate.RowMoves326337.m173 v08388/E\
    N.Certificate.RowMoves326337.m279;v06422/EN.Certificate.RowMoves326337.m176 v09189/EN.Certific\
    ate.RowMoves326337.m280;v06527/EN.Certificate.RowMoves326337.m176 v09256/EN.Certificate.RowMov\
    es326337.m280;v06534/EN.Certificate.RowMoves326337.m176 v09242/EN.Certificate.RowMoves326337.m\
    280;v06471/EN.Certificate.RowMoves326337.m176 v09228/EN.Certificate.RowMoves326337.m211;v06520\
    /EN.Certificate.RowMoves326337.m176 v09235/EN.Certificate.RowMoves326337.m280;v06548/EN.Certif\
    icate.RowMoves326337.m176 v09270/EN.Certificate.RowMoves326337.m280;v05710/EN.Certificate.RowM\
    oves326337.m179 v08492/EN.Certificate.RowMoves326337.m283;v05763/EN.Certificate.RowMoves326337\
    .m180 v08510/EN.Certificate.RowMoves326337.m283;v05702/EN.Certificate.RowMoves326337.m180 v084\
    86/EN.Certificate.RowMoves326337.m215;v05756/EN.Certificate.RowMoves326337.m180 v08496/EN.Cert\
    ificate.RowMoves326337.m284;v05750/EN.Certificate.RowMoves326337.m180 v08491/EN.Certificate.Ro\
    wMoves326337.m284;v05770/EN.Certificate.RowMoves326337.m180 v08509/EN.Certificate.RowMoves3263\
    37.m284;v06828/EN.Certificate.RowMoves326337.m188 v09374/EN.Certificate.RowMoves326337.m285;v0\
    6927/EN.Certificate.RowMoves326337.m188 v09437/EN.Certificate.RowMoves326337.m285;v06927/EN.Ce\
    rtificate.RowMoves326337.m189 v09423/EN.Certificate.RowMoves326337.m286;v06873/EN.Certificate.\
    RowMoves326337.m188 v09411/EN.Certificate.RowMoves326337.m217;v06920/EN.Certificate.RowMoves32\
    6337.m188 v09417/EN.Certificate.RowMoves326337.m286;v06873/EN.Certificate.RowMoves326337.m189 \
    v09373/EN.Certificate.RowMoves326337.m286;v06939/EN.Certificate.RowMoves326337.m188 v09436/EN.\
    Certificate.RowMoves326337.m286;v01473/EN.Certificate.RowMoves326337.m9;v07114/EN.Certificate.\
    RowMoves326337.m261 v09811/EN.Certificate.RowMoves326337.m220;v01610/EN.Certificate.RowMoves32\
    6337.m9;v07180/EN.Certificate.RowMoves326337.m261 v09888/EN.Certificate.RowMoves326337.m220;v0\
    1549/EN.Certificate.RowMoves326337.m8;v07166/EN.Certificate.RowMoves326337.m190 v09874/EN.Cert\
    ificate.RowMoves326337.m220;v01568/EN.Certificate.RowMoves326337.m9;v07140/EN.Certificate.RowM\
    oves326337.m261 v09867/EN.Certificate.RowMoves326337.m220;v07187/EN.Certificate.RowMoves326337\
    .m261 v09902/EN.Certificate.RowMoves326337.m220;v07642/EN.Certificate.RowMoves326337.m263 v104\
    23/EN.Certificate.RowMoves326337.m222;v07699/EN.Certificate.RowMoves326337.m263 v10514/EN.Cert\
    ificate.RowMoves326337.m222;v07671/EN.Certificate.RowMoves326337.m262 v10500/EN.Certificate.Ro\
    wMoves326337.m222;v07689/EN.Certificate.RowMoves326337.m192 v10493/EN.Certificate.RowMoves3263\
    37.m222;v07659/EN.Certificate.RowMoves326337.m263 v10486/EN.Certificate.RowMoves326337.m222;v0\
    7705/EN.Certificate.RowMoves326337.m263 v10528/EN.Certificate.RowMoves326337.m222;v07312/EN.Ce\
    rtificate.RowMoves326337.m264 v10068/EN.Certificate.RowMoves326337.m225;v07377/EN.Certificate.\
    RowMoves326337.m264 v10136/EN.Certificate.RowMoves326337.m225;v07365/EN.Certificate.RowMoves32\
    6337.m196 v10121/EN.Certificate.RowMoves326337.m226;v07341/EN.Certificate.RowMoves326337.m264 \
    v10122/EN.Certificate.RowMoves326337.m225;v07341/EN.Certificate.RowMoves326337.m265 v10067/EN.\
    Certificate.RowMoves326337.m226;v07383/EN.Certificate.RowMoves326337.m264 v10135/EN.Certificat\
    e.RowMoves326337.m226;v07890/EN.Certificate.RowMoves326337.m266 v10743/EN.Certificate.RowMoves\
    326337.m228;v08013/EN.Certificate.RowMoves326337.m266 v10823/EN.Certificate.RowMoves326337.m22\
    8;v07999/EN.Certificate.RowMoves326337.m266 v10809/EN.Certificate.RowMoves326337.m229;v07992/E\
    N.Certificate.RowMoves326337.m198 v10803/EN.Certificate.RowMoves326337.m229;v07960/EN.Certific\
    ate.RowMoves326337.m266 v10804/EN.Certificate.RowMoves326337.m228;v07928/EN.Certificate.RowMov\
    es326337.m266 v10742/EN.Certificate.RowMoves326337.m229;v08020/EN.Certificate.RowMoves326337.m\
    266 v10822/EN.Certificate.RowMoves326337.m229;v09825/EN.Certificate.RowMoves326337.m199 v11086\
    /EN.Certificate.RowMoves326337.m300;v09958/EN.Certificate.RowMoves326337.m199 v11167/EN.Certif\
    icate.RowMoves326337.m300;v09874/EN.Certificate.RowMoves326337.m199 v11125/EN.Certificate.RowM\
    oves326337.m231;v09916/EN.Certificate.RowMoves326337.m199 v11132/EN.Certificate.RowMoves326337\
    .m300;v09972/EN.Certificate.RowMoves326337.m199 v11146/EN.Certificate.RowMoves326337.m300;v099\
    79/EN.Certificate.RowMoves326337.m199 v11153/EN.Certificate.RowMoves326337.m300;v10437/EN.Cert\
    ificate.RowMoves326337.m200 v11491/EN.Certificate.RowMoves326337.m301;v10598/EN.Certificate.Ro\
    wMoves326337.m200 v11574/EN.Certificate.RowMoves326337.m301;v10591/EN.Certificate.RowMoves3263\
    37.m200 v11509/EN.Certificate.RowMoves326337.m302;v10493/EN.Certificate.RowMoves326337.m200 v1\
    1535/EN.Certificate.RowMoves326337.m237;v10542/EN.Certificate.RowMoves326337.m200 v11542/EN.Ce\
    rtificate.RowMoves326337.m301;v10612/EN.Certificate.RowMoves326337.m200 v11554/EN.Certificate.\
    RowMoves326337.m301;v10619/EN.Certificate.RowMoves326337.m200 v11560/EN.Certificate.RowMoves32\
    6337.m301;v10082/EN.Certificate.RowMoves326337.m201 v11311/EN.Certificate.RowMoves326337.m303;\
    v10168/EN.Certificate.RowMoves326337.m202 v11392/EN.Certificate.RowMoves326337.m303;v10121/EN.\
    Certificate.RowMoves326337.m202 v11350/EN.Certificate.RowMoves326337.m240;v10148/EN.Certificat\
    e.RowMoves326337.m202 v11357/EN.Certificate.RowMoves326337.m303;v10074/EN.Certificate.RowMoves\
    326337.m202 v11272/EN.Certificate.RowMoves326337.m303;v10154/EN.Certificate.RowMoves326337.m20\
    2 v11371/EN.Certificate.RowMoves326337.m303;v10161/EN.Certificate.RowMoves326337.m202 v11378/E\
    N.Certificate.RowMoves326337.m303;v10757/EN.Certificate.RowMoves326337.m203 v11646/EN.Certific\
    ate.RowMoves326337.m304;v10862/EN.Certificate.RowMoves326337.m204 v11729/EN.Certificate.RowMov\
    es326337.m304;v10841/EN.Certificate.RowMoves326337.m204 v11664/EN.Certificate.RowMoves326337.m\
    305;v10803/EN.Certificate.RowMoves326337.m204 v11690/EN.Certificate.RowMoves326337.m246;v10835\
    /EN.Certificate.RowMoves326337.m204 v11697/EN.Certificate.RowMoves326337.m304;v10749/EN.Certif\
    icate.RowMoves326337.m204 v11621/EN.Certificate.RowMoves326337.m304;v10848/EN.Certificate.RowM\
    oves326337.m204 v11709/EN.Certificate.RowMoves326337.m304;v10855/EN.Certificate.RowMoves326337\
    .m204 v11715/EN.Certificate.RowMoves326337.m304;v01472/EN.Certificate.RowMoves326337.m9;v01609\
    /EN.Certificate.RowMoves326337.m9;v01548/EN.Certificate.RowMoves326337.m8;v01567/EN.Certificat\
    e.RowMoves326337.m9"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 116) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 89, Row027From000Claim (indexAfter (n := 116) 27 j) := by
  exact RowCheck326337.sound (fun j : Fin 89 => Row027From000Test (indexAfter (n := 116) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 116, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 116) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows024From000
end
end
end

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows024From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v00284;v01175;v00378;v01214;v00316;v01133;v00343;v01196;v0123\
      0;v02041;v02099;v02120;v02059;v02078;v02141;v01533;v01591;v01475;v01570;v01550;v01612;v0\
      2285;v02337;v02336;v02302;v02317;v02300;v02354;v00283;v01962;v00377;v01999;v00315;v01981\
      \x3bv00342;v01872;v01925;v02560;v02602;v02581;v02597;v02576;v02615;v02428;v02469;v02456;\
      v02442;v02442;v02485;v02796;v02893;v02872;v02851;v02830;v02812;v02914;v02728;v02746;v025\
      97;v02652;v02691;v02762;v03097;v03205;v03155;v03116;v03134;v03169;v03184;v02932;v03008;v\
      02851;v02951;v02827;v02966;v02987;v03343;v03451;v03401;v03362;v03380;v03294;v03415;v0343\
      0;v00282;v00376;v00314;v00341"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v00284/EN.Certificate.RowMoves326337.m0;v01175/EN.Certificate.RowM\
    oves326337.m10;v00378/EN.Certificate.RowMoves326337.m0;v01214/EN.Certificate.RowMoves326337.m1\
    0;v00316/EN.Certificate.RowMoves326337.m0;v01133/EN.Certificate.RowMoves326337.m10;v00343/EN.C\
    ertificate.RowMoves326337.m0;v01196/EN.Certificate.RowMoves326337.m10;v01230/EN.Certificate.Ro\
    wMoves326337.m10;v02041/EN.Certificate.RowMoves326337.m12;v02099/EN.Certificate.RowMoves326337\
    .m12;v02120/EN.Certificate.RowMoves326337.m12;v02059/EN.Certificate.RowMoves326337.m12;v02078/\
    EN.Certificate.RowMoves326337.m12;v02141/EN.Certificate.RowMoves326337.m12;v01533/EN.Certifica\
    te.RowMoves326337.m14;v01591/EN.Certificate.RowMoves326337.m14;v01475/EN.Certificate.RowMoves3\
    26337.m14;v01570/EN.Certificate.RowMoves326337.m14;v01550/EN.Certificate.RowMoves326337.m15;v0\
    1612/EN.Certificate.RowMoves326337.m14;v02285/EN.Certificate.RowMoves326337.m17;v02337/EN.Cert\
    ificate.RowMoves326337.m16;v02336/EN.Certificate.RowMoves326337.m17;v02302/EN.Certificate.RowM\
    oves326337.m16;v02317/EN.Certificate.RowMoves326337.m17;v02300/EN.Certificate.RowMoves326337.m\
    19;v02354/EN.Certificate.RowMoves326337.m17;v00283/EN.Certificate.RowMoves326337.m0;v01962/EN.\
    Certificate.RowMoves326337.m22;v00377/EN.Certificate.RowMoves326337.m0;v01999/EN.Certificate.R\
    owMoves326337.m22;v00315/EN.Certificate.RowMoves326337.m0;v01981/EN.Certificate.RowMoves326337\
    .m22;v00342/EN.Certificate.RowMoves326337.m0;v01872/EN.Certificate.RowMoves326337.m22;v01925/E\
    N.Certificate.RowMoves326337.m22;v02560/EN.Certificate.RowMoves326337.m25;v02602/EN.Certificat\
    e.RowMoves326337.m24;v02581/EN.Certificate.RowMoves326337.m24;v02597/EN.Certificate.RowMoves32\
    6337.m25;v02576/EN.Certificate.RowMoves326337.m25;v02615/EN.Certificate.RowMoves326337.m25;v02\
    428/EN.Certificate.RowMoves326337.m26;v02469/EN.Certificate.RowMoves326337.m26;v02456/EN.Certi\
    ficate.RowMoves326337.m26;v02442/EN.Certificate.RowMoves326337.m27;v02442/EN.Certificate.RowMo\
    ves326337.m28;v02485/EN.Certificate.RowMoves326337.m26;v02796/EN.Certificate.RowMoves326337.m3\
    3;v02893/EN.Certificate.RowMoves326337.m33;v02872/EN.Certificate.RowMoves326337.m33;v02851/EN.\
    Certificate.RowMoves326337.m33;v02830/EN.Certificate.RowMoves326337.m33;v02812/EN.Certificate.\
    RowMoves326337.m34;v02914/EN.Certificate.RowMoves326337.m33;v02728/EN.Certificate.RowMoves3263\
    37.m35;v02746/EN.Certificate.RowMoves326337.m35;v02597/EN.Certificate.RowMoves326337.m35;v0265\
    2/EN.Certificate.RowMoves326337.m35;v02691/EN.Certificate.RowMoves326337.m36;v02762/EN.Certifi\
    cate.RowMoves326337.m35;v03097/EN.Certificate.RowMoves326337.m37;v03205/EN.Certificate.RowMove\
    s326337.m37;v03155/EN.Certificate.RowMoves326337.m37;v03116/EN.Certificate.RowMoves326337.m37;\
    v03134/EN.Certificate.RowMoves326337.m37;v03169/EN.Certificate.RowMoves326337.m37;v03184/EN.Ce\
    rtificate.RowMoves326337.m37;v02932/EN.Certificate.RowMoves326337.m41;v03008/EN.Certificate.Ro\
    wMoves326337.m41;v02851/EN.Certificate.RowMoves326337.m42;v02951/EN.Certificate.RowMoves326337\
    .m41;v02827/EN.Certificate.RowMoves326337.m41;v02966/EN.Certificate.RowMoves326337.m41;v02987/\
    EN.Certificate.RowMoves326337.m41;v03343/EN.Certificate.RowMoves326337.m43;v03451/EN.Certifica\
    te.RowMoves326337.m43;v03401/EN.Certificate.RowMoves326337.m43;v03362/EN.Certificate.RowMoves3\
    26337.m43;v03380/EN.Certificate.RowMoves326337.m43;v03294/EN.Certificate.RowMoves326337.m43;v0\
    3415/EN.Certificate.RowMoves326337.m43;v03430/EN.Certificate.RowMoves326337.m43;v00282/EN.Cert\
    ificate.RowMoves326337.m0;v00376/EN.Certificate.RowMoves326337.m0;v00314/EN.Certificate.RowMov\
    es326337.m0;v00341/EN.Certificate.RowMoves326337.m0"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 116) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 88, Row028From000Claim (indexAfter (n := 116) 28 j) := by
  exact RowCheck326337.sound (fun j : Fin 88 => Row028From000Test (indexAfter (n := 116) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 116, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 116) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04053 v06108;v01214;v04014 v06127;v01133;v03989 v06077;v011\
      96;v04059 v06114;v04040 v06120;v05371 v08715;v05287 v08736;v05385 v08750;v05245 v08666;v\
      05378 v08722;v05322 v08729;v04276 v06510;v04295 v06538;v04263 v06419;v04289 v06517;v0428\
      2 v06468;v04299 v06524;v05909 v08973;v05928 v08991;v05945 v08991;v05892 v08924;v05922 v0\
      8979;v05915 v08924;v05932 v08985;v01169;v05209 v09575;v01209;v05139 v09582;v01127;v0510\
      4 v09521;v01190;v05188 v09542;v05202 v09594;v08299 v10376;v08251 v10389;v08306 v10296;v0\
      8249 v10362;v08304 v10383;v08311 v10343;v06191 v09668;v06127 v09701;v06096 v09632;v0617\
      7 v09674;v06177 v09626;v06197 v09687;v08841 v10659;v08736 v10673;v08855 v10505;v08687 v1\
      0631;v08848 v10666;v08813 v10449;v08862 v10596;v05667 v09733;v05604 v09701;v05527 v09646\
      \x3bv05653 v09714;v05569 v09661;v05674 v09727;v08441 v10708;v08407 v10673;v08455 v10519;\
      v08367 v10645;v08448 v10715;v08381 v10463;v08461 v10568;v06636 v10249;v06538 v10273;v064\
      47 v10234;v06622 v10255;v06601 v10228;v06496 v10243;v06643 v10266;v09051 v10894;v08991 v\
      10907;v09065 v10814;v08945 v10880;v09058 v10901;v09037 v10769;v08959 v10783;v09071 v1086\
      1;v01168;v01208;v01126;v01189"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04053/EN.Certificate.RowMoves326337.m250 v06108/EN.Certificate.R\
    owMoves326337.m287;v01214/EN.Certificate.RowMoves326337.m10;v04014/EN.Certificate.RowMoves3263\
    37.m250 v06127/EN.Certificate.RowMoves326337.m287;v01133/EN.Certificate.RowMoves326337.m10;v03\
    989/EN.Certificate.RowMoves326337.m250 v06077/EN.Certificate.RowMoves326337.m287;v01196/EN.Cer\
    tificate.RowMoves326337.m10;v04059/EN.Certificate.RowMoves326337.m250 v06114/EN.Certificate.Ro\
    wMoves326337.m287;v04040/EN.Certificate.RowMoves326337.m251 v06120/EN.Certificate.RowMoves3263\
    37.m288;v05371/EN.Certificate.RowMoves326337.m252 v08715/EN.Certificate.RowMoves326337.m289;v0\
    5287/EN.Certificate.RowMoves326337.m252 v08736/EN.Certificate.RowMoves326337.m289;v05385/EN.Ce\
    rtificate.RowMoves326337.m252 v08750/EN.Certificate.RowMoves326337.m289;v05245/EN.Certificate.\
    RowMoves326337.m252 v08666/EN.Certificate.RowMoves326337.m289;v05378/EN.Certificate.RowMoves32\
    6337.m252 v08722/EN.Certificate.RowMoves326337.m289;v05322/EN.Certificate.RowMoves326337.m252 \
    v08729/EN.Certificate.RowMoves326337.m289;v04276/EN.Certificate.RowMoves326337.m253 v06510/EN.\
    Certificate.RowMoves326337.m290;v04295/EN.Certificate.RowMoves326337.m253 v06538/EN.Certificat\
    e.RowMoves326337.m290;v04263/EN.Certificate.RowMoves326337.m253 v06419/EN.Certificate.RowMoves\
    326337.m290;v04289/EN.Certificate.RowMoves326337.m253 v06517/EN.Certificate.RowMoves326337.m29\
    0;v04282/EN.Certificate.RowMoves326337.m255 v06468/EN.Certificate.RowMoves326337.m290;v04299/E\
    N.Certificate.RowMoves326337.m256 v06524/EN.Certificate.RowMoves326337.m290;v05909/EN.Certific\
    ate.RowMoves326337.m257 v08973/EN.Certificate.RowMoves326337.m291;v05928/EN.Certificate.RowMov\
    es326337.m257 v08991/EN.Certificate.RowMoves326337.m291;v05945/EN.Certificate.RowMoves326337.m\
    257 v08991/EN.Certificate.RowMoves326337.m292;v05892/EN.Certificate.RowMoves326337.m257 v08924\
    /EN.Certificate.RowMoves326337.m291;v05922/EN.Certificate.RowMoves326337.m257 v08979/EN.Certif\
    icate.RowMoves326337.m291;v05915/EN.Certificate.RowMoves326337.m259 v08924/EN.Certificate.RowM\
    oves326337.m292;v05932/EN.Certificate.RowMoves326337.m260 v08985/EN.Certificate.RowMoves326337\
    .m291;v01169/EN.Certificate.RowMoves326337.m10;v05209/EN.Certificate.RowMoves326337.m267 v0957\
    5/EN.Certificate.RowMoves326337.m293;v01209/EN.Certificate.RowMoves326337.m10;v05139/EN.Certif\
    icate.RowMoves326337.m267 v09582/EN.Certificate.RowMoves326337.m293;v01127/EN.Certificate.RowM\
    oves326337.m10;v05104/EN.Certificate.RowMoves326337.m267 v09521/EN.Certificate.RowMoves326337.\
    m293;v01190/EN.Certificate.RowMoves326337.m10;v05188/EN.Certificate.RowMoves326337.m267 v09542\
    /EN.Certificate.RowMoves326337.m293;v05202/EN.Certificate.RowMoves326337.m267 v09594/EN.Certif\
    icate.RowMoves326337.m293;v08299/EN.Certificate.RowMoves326337.m269 v10376/EN.Certificate.RowM\
    oves326337.m295;v08251/EN.Certificate.RowMoves326337.m268 v10389/EN.Certificate.RowMoves326337\
    .m295;v08306/EN.Certificate.RowMoves326337.m268 v10296/EN.Certificate.RowMoves326337.m295;v082\
    49/EN.Certificate.RowMoves326337.m269 v10362/EN.Certificate.RowMoves326337.m295;v08304/EN.Cert\
    ificate.RowMoves326337.m269 v10383/EN.Certificate.RowMoves326337.m295;v08311/EN.Certificate.Ro\
    wMoves326337.m269 v10343/EN.Certificate.RowMoves326337.m296;v06191/EN.Certificate.RowMoves3263\
    37.m270 v09668/EN.Certificate.RowMoves326337.m297;v06127/EN.Certificate.RowMoves326337.m270 v0\
    9701/EN.Certificate.RowMoves326337.m297;v06096/EN.Certificate.RowMoves326337.m270 v09632/EN.Ce\
    rtificate.RowMoves326337.m298;v06177/EN.Certificate.RowMoves326337.m270 v09674/EN.Certificate.\
    RowMoves326337.m298;v06177/EN.Certificate.RowMoves326337.m271 v09626/EN.Certificate.RowMoves32\
    6337.m297;v06197/EN.Certificate.RowMoves326337.m270 v09687/EN.Certificate.RowMoves326337.m297;\
    v08841/EN.Certificate.RowMoves326337.m272 v10659/EN.Certificate.RowMoves326337.m299;v08736/EN.\
    Certificate.RowMoves326337.m272 v10673/EN.Certificate.RowMoves326337.m299;v08855/EN.Certificat\
    e.RowMoves326337.m272 v10505/EN.Certificate.RowMoves326337.m299;v08687/EN.Certificate.RowMoves\
    326337.m272 v10631/EN.Certificate.RowMoves326337.m299;v08848/EN.Certificate.RowMoves326337.m27\
    2 v10666/EN.Certificate.RowMoves326337.m299;v08813/EN.Certificate.RowMoves326337.m272 v10449/E\
    N.Certificate.RowMoves326337.m299;v08862/EN.Certificate.RowMoves326337.m272 v10596/EN.Certific\
    ate.RowMoves326337.m299;v05667/EN.Certificate.RowMoves326337.m273 v09733/EN.Certificate.RowMov\
    es326337.m307;v05604/EN.Certificate.RowMoves326337.m273 v09701/EN.Certificate.RowMoves326337.m\
    306;v05527/EN.Certificate.RowMoves326337.m273 v09646/EN.Certificate.RowMoves326337.m307;v05653\
    /EN.Certificate.RowMoves326337.m273 v09714/EN.Certificate.RowMoves326337.m307;v05569/EN.Certif\
    icate.RowMoves326337.m273 v09661/EN.Certificate.RowMoves326337.m306;v05674/EN.Certificate.RowM\
    oves326337.m273 v09727/EN.Certificate.RowMoves326337.m306;v08441/EN.Certificate.RowMoves326337\
    .m274 v10708/EN.Certificate.RowMoves326337.m308;v08407/EN.Certificate.RowMoves326337.m274 v106\
    73/EN.Certificate.RowMoves326337.m308;v08455/EN.Certificate.RowMoves326337.m274 v10519/EN.Cert\
    ificate.RowMoves326337.m308;v08367/EN.Certificate.RowMoves326337.m274 v10645/EN.Certificate.Ro\
    wMoves326337.m308;v08448/EN.Certificate.RowMoves326337.m274 v10715/EN.Certificate.RowMoves3263\
    37.m308;v08381/EN.Certificate.RowMoves326337.m275 v10463/EN.Certificate.RowMoves326337.m308;v0\
    8461/EN.Certificate.RowMoves326337.m274 v10568/EN.Certificate.RowMoves326337.m308;v06636/EN.Ce\
    rtificate.RowMoves326337.m276 v10249/EN.Certificate.RowMoves326337.m311;v06538/EN.Certificate.\
    RowMoves326337.m276 v10273/EN.Certificate.RowMoves326337.m311;v06447/EN.Certificate.RowMoves32\
    6337.m276 v10234/EN.Certificate.RowMoves326337.m313;v06622/EN.Certificate.RowMoves326337.m276 \
    v10255/EN.Certificate.RowMoves326337.m313;v06601/EN.Certificate.RowMoves326337.m276 v10228/EN.\
    Certificate.RowMoves326337.m311;v06496/EN.Certificate.RowMoves326337.m276 v10243/EN.Certificat\
    e.RowMoves326337.m310;v06643/EN.Certificate.RowMoves326337.m276 v10266/EN.Certificate.RowMoves\
    326337.m311;v09051/EN.Certificate.RowMoves326337.m277 v10894/EN.Certificate.RowMoves326337.m31\
    5;v08991/EN.Certificate.RowMoves326337.m277 v10907/EN.Certificate.RowMoves326337.m315;v09065/E\
    N.Certificate.RowMoves326337.m277 v10814/EN.Certificate.RowMoves326337.m315;v08945/EN.Certific\
    ate.RowMoves326337.m277 v10880/EN.Certificate.RowMoves326337.m315;v09058/EN.Certificate.RowMov\
    es326337.m277 v10901/EN.Certificate.RowMoves326337.m315;v09037/EN.Certificate.RowMoves326337.m\
    277 v10769/EN.Certificate.RowMoves326337.m315;v08959/EN.Certificate.RowMoves326337.m278 v10783\
    /EN.Certificate.RowMoves326337.m316;v09071/EN.Certificate.RowMoves326337.m277 v10861/EN.Certif\
    icate.RowMoves326337.m316;v01168/EN.Certificate.RowMoves326337.m10;v01208/EN.Certificate.RowMo\
    ves326337.m10;v01126/EN.Certificate.RowMoves326337.m10;v01189/EN.Certificate.RowMoves326337.m1\
    0"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 116) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 87, Row029From000Claim (indexAfter (n := 116) 29 j) := by
  exact RowCheck326337.sound (fun j : Fin 87 => Row029From000Test (indexAfter (n := 116) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 116, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 116) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows024From000
end
end
end

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows024From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00458;v01180;v00381;v01138;v00434;v01235;v01201;v02099;v02\
      212;v02231;v02099;v02175;v02231;v01591;v01670;v01512;v01649;v01611;v01687;v02337;v02398;\
      v02413;v02337;v02382;v02351;v02413;v00377;v01999;v00457;v02018;v00377;v01999;v00433;v018\
      91;v01944;v02602;v02733;v02657;v02746;v02686;v02767;v02469;v02500;v02469;v02483;v02483;v\
      02509;v02893;v03066;v03045;v03008;v02990;v02911;v03082;v02746;v02733;v02602;v02686;v0265\
      7;v02767;v03205;v03268;v03205;v03205;v03252;v03205;v03252;v03008;v03066;v02893;v02990;v0\
      2911;v03045;v03082;v03451;v03514;v03451;v03451;v03498;v03329;v03451;v03498;v00376;v00456\
      \x3bv00376;v00432"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00458/EN.Certificate.RowMoves326337.m0;v01180/EN.Certifica\
      te.RowMoves326337.m11;v00381/EN.Certificate.RowMoves326337.m1;v01138/EN.Certificate.RowM\
      oves326337.m11;v00434/EN.Certificate.RowMoves326337.m0;v01235/EN.Certificate.RowMoves326\
      337.m11;v01201/EN.Certificate.RowMoves326337.m11;v02099/EN.Certificate.RowMoves326337.m1\
      2;v02212/EN.Certificate.RowMoves326337.m12;v02231/EN.Certificate.RowMoves326337.m12;v020\
      99/EN.Certificate.RowMoves326337.m13;v02175/EN.Certificate.RowMoves326337.m12;v02231/EN.\
      Certificate.RowMoves326337.m13;v01591/EN.Certificate.RowMoves326337.m14;v01670/EN.Certif\
      icate.RowMoves326337.m14;v01512/EN.Certificate.RowMoves326337.m14;v01649/EN.Certificate.\
      RowMoves326337.m14;v01611/EN.Certificate.RowMoves326337.m15;v01687/EN.Certificate.RowMov\
      es326337.m15;v02337/EN.Certificate.RowMoves326337.m16;v02398/EN.Certificate.RowMoves3263\
      37.m16;v02413/EN.Certificate.RowMoves326337.m17;v02337/EN.Certificate.RowMoves326337.m18\
      \x3bv02382/EN.Certificate.RowMoves326337.m16;v02351/EN.Certificate.RowMoves326337.m19;v0\
      2413/EN.Certificate.RowMoves326337.m20;v00377/EN.Certificate.RowMoves326337.m0;v01999/EN\
      .Certificate.RowMoves326337.m22;v00457/EN.Certificate.RowMoves326337.m0;v02018/EN.Certif\
      icate.RowMoves326337.m22;v00377/EN.Certificate.RowMoves326337.m1;v01999/EN.Certificate.R\
      owMoves326337.m23;v00433/EN.Certificate.RowMoves326337.m0;v01891/EN.Certificate.RowMoves\
      326337.m22;v01944/EN.Certificate.RowMoves326337.m22;v02602/EN.Certificate.RowMoves326337\
      .m24;v02733/EN.Certificate.RowMoves326337.m24;v02657/EN.Certificate.RowMoves326337.m24;v\
      02746/EN.Certificate.RowMoves326337.m25;v02686/EN.Certificate.RowMoves326337.m25;v02767/\
      EN.Certificate.RowMoves326337.m24;v02469/EN.Certificate.RowMoves326337.m26;v02500/EN.Cer\
      tificate.RowMoves326337.m26;v02469/EN.Certificate.RowMoves326337.m31;v02483/EN.Certifica\
      te.RowMoves326337.m27;v02483/EN.Certificate.RowMoves326337.m28;v02509/EN.Certificate.Row\
      Moves326337.m27;v02893/EN.Certificate.RowMoves326337.m33;v03066/EN.Certificate.RowMoves3\
      26337.m33;v03045/EN.Certificate.RowMoves326337.m33;v03008/EN.Certificate.RowMoves326337.\
      m34;v02990/EN.Certificate.RowMoves326337.m33;v02911/EN.Certificate.RowMoves326337.m34;v0\
      3082/EN.Certificate.RowMoves326337.m34;v02746/EN.Certificate.RowMoves326337.m35;v02733/E\
      N.Certificate.RowMoves326337.m36;v02602/EN.Certificate.RowMoves326337.m36;v02686/EN.Cert\
      ificate.RowMoves326337.m35;v02657/EN.Certificate.RowMoves326337.m36;v02767/EN.Certificat\
      e.RowMoves326337.m36;v03205/EN.Certificate.RowMoves326337.m37;v03268/EN.Certificate.RowM\
      oves326337.m37;v03205/EN.Certificate.RowMoves326337.m38;v03205/EN.Certificate.RowMoves32\
      6337.m39;v03252/EN.Certificate.RowMoves326337.m37;v03205/EN.Certificate.RowMoves326337.m\
      40;v03252/EN.Certificate.RowMoves326337.m38;v03008/EN.Certificate.RowMoves326337.m41;v03\
      066/EN.Certificate.RowMoves326337.m42;v02893/EN.Certificate.RowMoves326337.m42;v02990/EN\
      .Certificate.RowMoves326337.m42;v02911/EN.Certificate.RowMoves326337.m41;v03045/EN.Certi\
      ficate.RowMoves326337.m42;v03082/EN.Certificate.RowMoves326337.m41;v03451/EN.Certificate\
      .RowMoves326337.m43;v03514/EN.Certificate.RowMoves326337.m43;v03451/EN.Certificate.RowMo\
      ves326337.m44;v03451/EN.Certificate.RowMoves326337.m45;v03498/EN.Certificate.RowMoves326\
      337.m43;v03329/EN.Certificate.RowMoves326337.m43;v03451/EN.Certificate.RowMoves326337.m4\
      6;v03498/EN.Certificate.RowMoves326337.m44;v00376/EN.Certificate.RowMoves326337.m0;v0045\
      6/EN.Certificate.RowMoves326337.m0;v00376/EN.Certificate.RowMoves326337.m1;v00432/EN.Cer\
      tificate.RowMoves326337.m0"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 116) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 86, Row030From000Claim (indexAfter (n := 116) 30 j) := by
  exact RowCheck326337.sound (fun j : Fin 86 => Row030From000Test (indexAfter (n := 116) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 116, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 116) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04001 v06191;v01138;v03976 v06096;v01235;v04020 v06152;v0\
      4008 v06177;v05287 v08736;v05266 v08841;v05301 v08855;v05224 v08687;v05294 v08778;v0527\
      3 v08813;v04295 v06538;v04276 v06636;v04263 v06447;v04305 v06573;v04299 v06496;v04282 v0\
      6601;v05928 v08991;v05909 v09051;v05945 v09065;v05892 v08945;v05938 v09017;v05932 v08959\
      \x3bv05915 v09037;v01209;v05139 v09582;v01170;v05111 v09575;v01128;v05076 v09521;v01225;\
      v05125 v09554;v05132 v09587;v08251 v10389;v08232 v10376;v08258 v10296;v08237 v10362;v082\
      65 v10395;v08272 v10329;v06127 v09701;v06108 v09733;v06077 v09646;v06120 v09686;v06120 v\
      09661;v06133 v09740;v08736 v10673;v08715 v10708;v08750 v10519;v08666 v10645;v08743 v1069\
      4;v08729 v10463;v08757 v10610;v05604 v09701;v05583 v09668;v05506 v09632;v05597 v09694;v0\
      5548 v09626;v05611 v09680;v08407 v10673;v08395 v10659;v08407 v10505;v08353 v10631;v0841\
      4 v10680;v08353 v10449;v08414 v10554;v06538 v10273;v06510 v10249;v06419 v10234;v06531 v1\
      0265;v06524 v10243;v06468 v10228;v06545 v10261;v08991 v10907;v08973 v10894;v08991 v10814\
      \x3bv08924 v10880;v08998 v10913;v08985 v10783;v08924 v10769;v08998 v10847;v01208;v01168;\
      v01126;v01223"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04001/EN.Certificate.RowMoves326337.m250 v06191/EN.Certificate\
    .RowMoves326337.m287;v01138/EN.Certificate.RowMoves326337.m11;v03976/EN.Certificate.RowMoves32\
    6337.m250 v06096/EN.Certificate.RowMoves326337.m287;v01235/EN.Certificate.RowMoves326337.m11;v\
    04020/EN.Certificate.RowMoves326337.m250 v06152/EN.Certificate.RowMoves326337.m287;v04008/EN.C\
    ertificate.RowMoves326337.m251 v06177/EN.Certificate.RowMoves326337.m288;v05287/EN.Certificate\
    .RowMoves326337.m252 v08736/EN.Certificate.RowMoves326337.m289;v05266/EN.Certificate.RowMoves3\
    26337.m252 v08841/EN.Certificate.RowMoves326337.m289;v05301/EN.Certificate.RowMoves326337.m25\
    2 v08855/EN.Certificate.RowMoves326337.m289;v05224/EN.Certificate.RowMoves326337.m252 v08687/E\
    N.Certificate.RowMoves326337.m289;v05294/EN.Certificate.RowMoves326337.m252 v08778/EN.Certific\
    ate.RowMoves326337.m289;v05273/EN.Certificate.RowMoves326337.m252 v08813/EN.Certificate.RowMov\
    es326337.m289;v04295/EN.Certificate.RowMoves326337.m253 v06538/EN.Certificate.RowMoves326337.m\
    290;v04276/EN.Certificate.RowMoves326337.m254 v06636/EN.Certificate.RowMoves326337.m290;v04263\
    /EN.Certificate.RowMoves326337.m254 v06447/EN.Certificate.RowMoves326337.m290;v04305/EN.Certif\
    icate.RowMoves326337.m254 v06573/EN.Certificate.RowMoves326337.m290;v04299/EN.Certificate.RowM\
    oves326337.m255 v06496/EN.Certificate.RowMoves326337.m290;v04282/EN.Certificate.RowMoves326337\
    .m256 v06601/EN.Certificate.RowMoves326337.m290;v05928/EN.Certificate.RowMoves326337.m257 v089\
    91/EN.Certificate.RowMoves326337.m291;v05909/EN.Certificate.RowMoves326337.m258 v09051/EN.Cert\
    ificate.RowMoves326337.m291;v05945/EN.Certificate.RowMoves326337.m258 v09065/EN.Certificate.Ro\
    wMoves326337.m291;v05892/EN.Certificate.RowMoves326337.m258 v08945/EN.Certificate.RowMoves3263\
    37.m291;v05938/EN.Certificate.RowMoves326337.m258 v09017/EN.Certificate.RowMoves326337.m291;v0\
    5932/EN.Certificate.RowMoves326337.m259 v08959/EN.Certificate.RowMoves326337.m292;v05915/EN.Ce\
    rtificate.RowMoves326337.m260 v09037/EN.Certificate.RowMoves326337.m291;v01209/EN.Certificate.\
    RowMoves326337.m10;v05139/EN.Certificate.RowMoves326337.m267 v09582/EN.Certificate.RowMoves326\
    337.m293;v01170/EN.Certificate.RowMoves326337.m11;v05111/EN.Certificate.RowMoves326337.m267 v0\
    9575/EN.Certificate.RowMoves326337.m294;v01128/EN.Certificate.RowMoves326337.m11;v05076/EN.Cer\
    tificate.RowMoves326337.m267 v09521/EN.Certificate.RowMoves326337.m294;v01225/EN.Certificate.R\
    owMoves326337.m11;v05125/EN.Certificate.RowMoves326337.m267 v09554/EN.Certificate.RowMoves3263\
    37.m293;v05132/EN.Certificate.RowMoves326337.m267 v09587/EN.Certificate.RowMoves326337.m294;v0\
    8251/EN.Certificate.RowMoves326337.m268 v10389/EN.Certificate.RowMoves326337.m295;v08232/EN.Ce\
    rtificate.RowMoves326337.m268 v10376/EN.Certificate.RowMoves326337.m296;v08258/EN.Certificate.\
    RowMoves326337.m268 v10296/EN.Certificate.RowMoves326337.m296;v08237/EN.Certificate.RowMoves32\
    6337.m269 v10362/EN.Certificate.RowMoves326337.m296;v08265/EN.Certificate.RowMoves326337.m268 \
    v10395/EN.Certificate.RowMoves326337.m296;v08272/EN.Certificate.RowMoves326337.m268 v10329/EN.\
    Certificate.RowMoves326337.m296;v06127/EN.Certificate.RowMoves326337.m270 v09701/EN.Certificat\
    e.RowMoves326337.m297;v06108/EN.Certificate.RowMoves326337.m270 v09733/EN.Certificate.RowMoves\
    326337.m298;v06077/EN.Certificate.RowMoves326337.m270 v09646/EN.Certificate.RowMoves326337.m29\
    8;v06120/EN.Certificate.RowMoves326337.m270 v09686/EN.Certificate.RowMoves326337.m298;v06120/E\
    N.Certificate.RowMoves326337.m271 v09661/EN.Certificate.RowMoves326337.m297;v06133/EN.Certific\
    ate.RowMoves326337.m270 v09740/EN.Certificate.RowMoves326337.m298;v08736/EN.Certificate.RowMov\
    es326337.m272 v10673/EN.Certificate.RowMoves326337.m299;v08715/EN.Certificate.RowMoves326337.m\
    272 v10708/EN.Certificate.RowMoves326337.m299;v08750/EN.Certificate.RowMoves326337.m272 v10519\
    /EN.Certificate.RowMoves326337.m299;v08666/EN.Certificate.RowMoves326337.m272 v10645/EN.Certif\
    icate.RowMoves326337.m299;v08743/EN.Certificate.RowMoves326337.m272 v10694/EN.Certificate.RowM\
    oves326337.m299;v08729/EN.Certificate.RowMoves326337.m272 v10463/EN.Certificate.RowMoves326337\
    .m299;v08757/EN.Certificate.RowMoves326337.m272 v10610/EN.Certificate.RowMoves326337.m299;v056\
    04/EN.Certificate.RowMoves326337.m273 v09701/EN.Certificate.RowMoves326337.m306;v05583/EN.Cert\
    ificate.RowMoves326337.m273 v09668/EN.Certificate.RowMoves326337.m306;v05506/EN.Certificate.Ro\
    wMoves326337.m273 v09632/EN.Certificate.RowMoves326337.m307;v05597/EN.Certificate.RowMoves3263\
    37.m273 v09694/EN.Certificate.RowMoves326337.m306;v05548/EN.Certificate.RowMoves326337.m273 v0\
    9626/EN.Certificate.RowMoves326337.m306;v05611/EN.Certificate.RowMoves326337.m273 v09680/EN.Ce\
    rtificate.RowMoves326337.m306;v08407/EN.Certificate.RowMoves326337.m274 v10673/EN.Certificate.\
    RowMoves326337.m308;v08395/EN.Certificate.RowMoves326337.m274 v10659/EN.Certificate.RowMoves32\
    6337.m308;v08407/EN.Certificate.RowMoves326337.m275 v10505/EN.Certificate.RowMoves326337.m308;\
    v08353/EN.Certificate.RowMoves326337.m274 v10631/EN.Certificate.RowMoves326337.m308;v08414/EN.\
    Certificate.RowMoves326337.m274 v10680/EN.Certificate.RowMoves326337.m308;v08353/EN.Certificat\
    e.RowMoves326337.m275 v10449/EN.Certificate.RowMoves326337.m308;v08414/EN.Certificate.RowMoves\
    326337.m275 v10554/EN.Certificate.RowMoves326337.m308;v06538/EN.Certificate.RowMoves326337.m27\
    6 v10273/EN.Certificate.RowMoves326337.m311;v06510/EN.Certificate.RowMoves326337.m276 v10249/E\
    N.Certificate.RowMoves326337.m312;v06419/EN.Certificate.RowMoves326337.m276 v10234/EN.Certific\
    ate.RowMoves326337.m314;v06531/EN.Certificate.RowMoves326337.m276 v10265/EN.Certificate.RowMov\
    es326337.m313;v06524/EN.Certificate.RowMoves326337.m276 v10243/EN.Certificate.RowMoves326337.m\
    309;v06468/EN.Certificate.RowMoves326337.m276 v10228/EN.Certificate.RowMoves326337.m312;v06545\
    /EN.Certificate.RowMoves326337.m276 v10261/EN.Certificate.RowMoves326337.m312;v08991/EN.Certif\
    icate.RowMoves326337.m277 v10907/EN.Certificate.RowMoves326337.m315;v08973/EN.Certificate.RowM\
    oves326337.m277 v10894/EN.Certificate.RowMoves326337.m316;v08991/EN.Certificate.RowMoves326337\
    .m278 v10814/EN.Certificate.RowMoves326337.m316;v08924/EN.Certificate.RowMoves326337.m277 v108\
    80/EN.Certificate.RowMoves326337.m316;v08998/EN.Certificate.RowMoves326337.m277 v10913/EN.Cert\
    ificate.RowMoves326337.m316;v08985/EN.Certificate.RowMoves326337.m277 v10783/EN.Certificate.Ro\
    wMoves326337.m315;v08924/EN.Certificate.RowMoves326337.m278 v10769/EN.Certificate.RowMoves3263\
    37.m316;v08998/EN.Certificate.RowMoves326337.m278 v10847/EN.Certificate.RowMoves326337.m316;v0\
    1208/EN.Certificate.RowMoves326337.m10;v01168/EN.Certificate.RowMoves326337.m11;v01126/EN.Cert\
    ificate.RowMoves326337.m11;v01223/EN.Certificate.RowMoves326337.m11"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 116) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 85, Row031From000Claim (indexAfter (n := 116) 31 j) := by
  exact RowCheck326337.sound (fun j : Fin 85 => Row031From000Test (indexAfter (n := 116) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 116, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 116) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows024From000
end
end
end
