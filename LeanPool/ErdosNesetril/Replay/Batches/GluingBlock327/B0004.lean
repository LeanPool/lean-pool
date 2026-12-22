/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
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
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P027

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock327.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows048From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04444 v06975;v06900 v09435;v06983 v09477\
      \x3bv07002 v09489;v06846 v09390;v06957 v09451;v06899 v09397;v06982 v09463;v01606;v07177 \
      v09954;v01682;v07197 v09989;v01503;v07117 v09828;v01640;v07143 v09919;v07203 v10003;v098\
      86 v11166;v09991 v11252;v10019 v11226;v09837 v11110;v09928 v11191;v10026 v11238;v07375 v\
      10166;v07392 v10186;v07315 v10085;v07344 v10151;v07344 v10100;v07397 v10198;v10134 v1139\
      1;v10188 v11477;v10200 v11451;v10094 v11335;v10160 v11416;v10108 v11296;v10213 v11463;v0\
      7697 v10594;v07686 v10664;v07638 v10447;v07666 v10552;v07655 v10629;v07701 v10678;v1051\
      2 v11573;v10666 v11603;v10694 v11573;v10456 v11520;v10561 v11590;v10638 v11520;v10701 v1\
      1590;v08010 v10860;v08049 v10899;v07899 v10767;v07969 v10845;v07937 v10782;v08029 v10878\
      \x3bv08055 v10911;v10821 v11728;v10901 v11758;v10913 v11728;v10776 v11675;v10854 v11745;\
      v10790 v11632;v10887 v11675;v10926 v11745;v01605;v01681;v01502;v01639"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04444/EN.Certificate.RowMoves326337.m382 v069\
    75/EN.Certificate.RowMoves326337.m403;v06900/EN.Certificate.RowMoves326337.m383 v09435/EN.Cert\
    ificate.RowMoves326337.m405;v06983/EN.Certificate.RowMoves326337.m383 v09477/EN.Certificate.Ro\
    wMoves326337.m407;v07002/EN.Certificate.RowMoves326337.m384 v09489/EN.Certificate.RowMoves3263\
    37.m407;v06846/EN.Certificate.RowMoves326337.m384 v09390/EN.Certificate.RowMoves326337.m407;v0\
    6957/EN.Certificate.RowMoves326337.m384 v09451/EN.Certificate.RowMoves326337.m407;v06899/EN.Ce\
    rtificate.RowMoves326337.m384 v09397/EN.Certificate.RowMoves326337.m408;v06982/EN.Certificate.\
    RowMoves326337.m384 v09463/EN.Certificate.RowMoves326337.m407;v01606/EN.Certificate.RowMoves32\
    6337.m14;v07177/EN.Certificate.RowMoves326337.m385 v09954/EN.Certificate.RowMoves326337.m409;v\
    01682/EN.Certificate.RowMoves326337.m15;v07197/EN.Certificate.RowMoves326337.m386 v09989/EN.Ce\
    rtificate.RowMoves326337.m409;v01503/EN.Certificate.RowMoves326337.m15;v07117/EN.Certificate.R\
    owMoves326337.m386 v09828/EN.Certificate.RowMoves326337.m409;v01640/EN.Certificate.RowMoves326\
    337.m15;v07143/EN.Certificate.RowMoves326337.m386 v09919/EN.Certificate.RowMoves326337.m409;v0\
    7203/EN.Certificate.RowMoves326337.m386 v10003/EN.Certificate.RowMoves326337.m409;v09886/EN.Ce\
    rtificate.RowMoves326337.m387 v11166/EN.Certificate.RowMoves326337.m410;v09991/EN.Certificate.\
    RowMoves326337.m387 v11252/EN.Certificate.RowMoves326337.m411;v10019/EN.Certificate.RowMoves32\
    6337.m387 v11226/EN.Certificate.RowMoves326337.m410;v09837/EN.Certificate.RowMoves326337.m387 \
    v11110/EN.Certificate.RowMoves326337.m411;v09928/EN.Certificate.RowMoves326337.m387 v11191/EN.\
    Certificate.RowMoves326337.m411;v10026/EN.Certificate.RowMoves326337.m387 v11238/EN.Certificat\
    e.RowMoves326337.m411;v07375/EN.Certificate.RowMoves326337.m388 v10166/EN.Certificate.RowMoves\
    326337.m412;v07392/EN.Certificate.RowMoves326337.m390 v10186/EN.Certificate.RowMoves326337.m41\
    3;v07315/EN.Certificate.RowMoves326337.m390 v10085/EN.Certificate.RowMoves326337.m413;v07344/E\
    N.Certificate.RowMoves326337.m390 v10151/EN.Certificate.RowMoves326337.m413;v07344/EN.Certific\
    ate.RowMoves326337.m391 v10100/EN.Certificate.RowMoves326337.m412;v07397/EN.Certificate.RowMov\
    es326337.m390 v10198/EN.Certificate.RowMoves326337.m413;v10134/EN.Certificate.RowMoves326337.m\
    392 v11391/EN.Certificate.RowMoves326337.m414;v10188/EN.Certificate.RowMoves326337.m392 v11477\
    /EN.Certificate.RowMoves326337.m415;v10200/EN.Certificate.RowMoves326337.m393 v11451/EN.Certif\
    icate.RowMoves326337.m414;v10094/EN.Certificate.RowMoves326337.m392 v11335/EN.Certificate.RowM\
    oves326337.m415;v10160/EN.Certificate.RowMoves326337.m392 v11416/EN.Certificate.RowMoves326337\
    .m415;v10108/EN.Certificate.RowMoves326337.m393 v11296/EN.Certificate.RowMoves326337.m415;v102\
    13/EN.Certificate.RowMoves326337.m392 v11463/EN.Certificate.RowMoves326337.m415;v07697/EN.Cert\
    ificate.RowMoves326337.m397 v10594/EN.Certificate.RowMoves326337.m416;v07686/EN.Certificate.Ro\
    wMoves326337.m397 v10664/EN.Certificate.RowMoves326337.m416;v07638/EN.Certificate.RowMoves3263\
    37.m397 v10447/EN.Certificate.RowMoves326337.m416;v07666/EN.Certificate.RowMoves326337.m396 v1\
    0552/EN.Certificate.RowMoves326337.m416;v07655/EN.Certificate.RowMoves326337.m397 v10629/EN.Ce\
    rtificate.RowMoves326337.m416;v07701/EN.Certificate.RowMoves326337.m397 v10678/EN.Certificate.\
    RowMoves326337.m416;v10512/EN.Certificate.RowMoves326337.m398 v11573/EN.Certificate.RowMoves32\
    6337.m417;v10666/EN.Certificate.RowMoves326337.m398 v11603/EN.Certificate.RowMoves326337.m419;\
    v10694/EN.Certificate.RowMoves326337.m398 v11573/EN.Certificate.RowMoves326337.m418;v10456/EN.\
    Certificate.RowMoves326337.m398 v11520/EN.Certificate.RowMoves326337.m419;v10561/EN.Certificat\
    e.RowMoves326337.m398 v11590/EN.Certificate.RowMoves326337.m419;v10638/EN.Certificate.RowMoves\
    326337.m398 v11520/EN.Certificate.RowMoves326337.m420;v10701/EN.Certificate.RowMoves326337.m39\
    8 v11590/EN.Certificate.RowMoves326337.m420;v08010/EN.Certificate.RowMoves326337.m399 v10860/E\
    N.Certificate.RowMoves326337.m421;v08049/EN.Certificate.RowMoves326337.m400 v10899/EN.Certific\
    ate.RowMoves326337.m422;v07899/EN.Certificate.RowMoves326337.m400 v10767/EN.Certificate.RowMov\
    es326337.m422;v07969/EN.Certificate.RowMoves326337.m400 v10845/EN.Certificate.RowMoves326337.m\
    422;v07937/EN.Certificate.RowMoves326337.m400 v10782/EN.Certificate.RowMoves326337.m421;v08029\
    /EN.Certificate.RowMoves326337.m400 v10878/EN.Certificate.RowMoves326337.m422;v08055/EN.Certif\
    icate.RowMoves326337.m400 v10911/EN.Certificate.RowMoves326337.m422;v10821/EN.Certificate.RowM\
    oves326337.m401 v11728/EN.Certificate.RowMoves326337.m423;v10901/EN.Certificate.RowMoves326337\
    .m401 v11758/EN.Certificate.RowMoves326337.m425;v10913/EN.Certificate.RowMoves326337.m402 v117\
    28/EN.Certificate.RowMoves326337.m424;v10776/EN.Certificate.RowMoves326337.m401 v11675/EN.Cert\
    ificate.RowMoves326337.m425;v10854/EN.Certificate.RowMoves326337.m401 v11745/EN.Certificate.Ro\
    wMoves326337.m425;v10790/EN.Certificate.RowMoves326337.m402 v11632/EN.Certificate.RowMoves3263\
    37.m425;v10887/EN.Certificate.RowMoves326337.m401 v11675/EN.Certificate.RowMoves326337.m426;v1\
    0926/EN.Certificate.RowMoves326337.m401 v11745/EN.Certificate.RowMoves326337.m426;v01605/EN.Ce\
    rtificate.RowMoves326337.m14;v01681/EN.Certificate.RowMoves326337.m15;v01502/EN.Certificate.Ro\
    wMoves326337.m15;v01639/EN.Certificate.RowMoves326337.m15"

/-- The block column at an offset from column 000 in row 048. -/
noncomputable def Row048From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 048 from column 000. -/
def Row048From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 48) (Row048From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row048From000Witnesses[j.val]?.getD []) (Row048From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 048 from column 000. -/
abbrev Row048From000Claim (j : Fin 116) : Prop := Row048From000Test j = true

theorem Row048From000Tail : ∀ j : Fin 68, Row048From000Claim (indexAfter (n := 116) 48 j) := by
  exact RowCheck326337.sound (fun j : Fin 68 => Row048From000Test (indexAfter (n := 116) 48 j))
    (by checked_rfl)

theorem Row048From000Check : ∀ j : Fin 116, 48 ≤ j.val + 0 → Row048From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 48) Row048From000Tail j hupper


theorem Row048From000OK (j : Fin 116) (hupper : 48 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 48).val] = some F ∧
      decodeFlag root block.flags[(Row048From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row048From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row048From000Check j hupper)



/-- The pattern keys and flag relabelings for row 049 starting at column 000. -/
noncomputable def Row049From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09362 v12238;v09386 v12254;v09393 v1225\
      4;v09367 v12243;v09380 v12248;v09374 v12243;v09400 v12260;v02284;v11985 v13058;v02335;v1\
      1998 v13101;v02299;v11991 v13064;v02316;v11956 v13071;v11973 v13085;v13033 v13830;v1304\
      0 v13885;v13046 v13857;v13038 v13843;v13044 v13850;v13050 v13871;v12474 v13236;v12490 v1\
      3284;v12479 v13242;v12453 v13249;v12453 v13154;v12484 v13263;v13192 v14106;v13224 v14161\
      \x3bv13211 v14133;v13199 v14119;v13205 v14126;v13148 v14061;v13217 v14147;v13058 v13897;\
      v13092 v13928;v13037 v13841;v13071 v13903;v13078 v13909;v13085 v13916;v13830 v14330;v138\
      78 v14365;v13857 v14348;v13836 v14336;v13850 v14342;v13864 v14353;v13871 v14358;v13236 v\
      14173;v13270 v14204;v13198 v14117;v13249 v14179;v13154 v14066;v13256 v14185;v13263 v1419\
      2;v14106 v14422;v14154 v14457;v14133 v14440;v14112 v14428;v14126 v14434;v14061 v14406;v1\
      4140 v14445;v14147 v14450;v02283;v02334;v02298;v02315"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09362/EN.Certificate.RowMoves326337.m427 v12\
    238/EN.Certificate.RowMoves326337.m464;v09386/EN.Certificate.RowMoves326337.m427 v12254/EN.Cer\
    tificate.RowMoves326337.m464;v09393/EN.Certificate.RowMoves326337.m428 v12254/EN.Certificate.R\
    owMoves326337.m466;v09367/EN.Certificate.RowMoves326337.m429 v12243/EN.Certificate.RowMoves326\
    337.m468;v09380/EN.Certificate.RowMoves326337.m427 v12248/EN.Certificate.RowMoves326337.m464;v\
    09374/EN.Certificate.RowMoves326337.m428 v12243/EN.Certificate.RowMoves326337.m470;v09400/EN.C\
    ertificate.RowMoves326337.m428 v12260/EN.Certificate.RowMoves326337.m465;v02284/EN.Certificate\
    .RowMoves326337.m16;v11985/EN.Certificate.RowMoves326337.m431 v13058/EN.Certificate.RowMoves32\
    6337.m479;v02335/EN.Certificate.RowMoves326337.m16;v11998/EN.Certificate.RowMoves326337.m431 v\
    13101/EN.Certificate.RowMoves326337.m479;v02299/EN.Certificate.RowMoves326337.m18;v11991/EN.Ce\
    rtificate.RowMoves326337.m433 v13064/EN.Certificate.RowMoves326337.m481;v02316/EN.Certificate.\
    RowMoves326337.m16;v11956/EN.Certificate.RowMoves326337.m431 v13071/EN.Certificate.RowMoves326\
    337.m479;v11973/EN.Certificate.RowMoves326337.m431 v13085/EN.Certificate.RowMoves326337.m479;v\
    13033/EN.Certificate.RowMoves326337.m439 v13830/EN.Certificate.RowMoves326337.m483;v13040/EN.C\
    ertificate.RowMoves326337.m437 v13885/EN.Certificate.RowMoves326337.m483;v13046/EN.Certificate\
    .RowMoves326337.m437 v13857/EN.Certificate.RowMoves326337.m483;v13038/EN.Certificate.RowMoves3\
    26337.m439 v13843/EN.Certificate.RowMoves326337.m483;v13044/EN.Certificate.RowMoves326337.m43\
    9 v13850/EN.Certificate.RowMoves326337.m483;v13050/EN.Certificate.RowMoves326337.m439 v13871/E\
    N.Certificate.RowMoves326337.m483;v12474/EN.Certificate.RowMoves326337.m441 v13236/EN.Certific\
    ate.RowMoves326337.m485;v12490/EN.Certificate.RowMoves326337.m441 v13284/EN.Certificate.RowMov\
    es326337.m485;v12479/EN.Certificate.RowMoves326337.m444 v13242/EN.Certificate.RowMoves326337.m\
    486;v12453/EN.Certificate.RowMoves326337.m441 v13249/EN.Certificate.RowMoves326337.m485;v12453\
    /EN.Certificate.RowMoves326337.m442 v13154/EN.Certificate.RowMoves326337.m485;v12484/EN.Certif\
    icate.RowMoves326337.m441 v13263/EN.Certificate.RowMoves326337.m485;v13192/EN.Certificate.RowM\
    oves326337.m452 v14106/EN.Certificate.RowMoves326337.m487;v13224/EN.Certificate.RowMoves326337\
    .m452 v14161/EN.Certificate.RowMoves326337.m487;v13211/EN.Certificate.RowMoves326337.m452 v141\
    33/EN.Certificate.RowMoves326337.m487;v13199/EN.Certificate.RowMoves326337.m452 v14119/EN.Cert\
    ificate.RowMoves326337.m487;v13205/EN.Certificate.RowMoves326337.m452 v14126/EN.Certificate.Ro\
    wMoves326337.m487;v13148/EN.Certificate.RowMoves326337.m452 v14061/EN.Certificate.RowMoves3263\
    37.m487;v13217/EN.Certificate.RowMoves326337.m452 v14147/EN.Certificate.RowMoves326337.m487;v1\
    3058/EN.Certificate.RowMoves326337.m454 v13897/EN.Certificate.RowMoves326337.m489;v13092/EN.Ce\
    rtificate.RowMoves326337.m455 v13928/EN.Certificate.RowMoves326337.m489;v13037/EN.Certificate.\
    RowMoves326337.m454 v13841/EN.Certificate.RowMoves326337.m489;v13071/EN.Certificate.RowMoves32\
    6337.m454 v13903/EN.Certificate.RowMoves326337.m489;v13078/EN.Certificate.RowMoves326337.m454 \
    v13909/EN.Certificate.RowMoves326337.m489;v13085/EN.Certificate.RowMoves326337.m454 v13916/EN.\
    Certificate.RowMoves326337.m489;v13830/EN.Certificate.RowMoves326337.m458 v14330/EN.Certificat\
    e.RowMoves326337.m491;v13878/EN.Certificate.RowMoves326337.m458 v14365/EN.Certificate.RowMoves\
    326337.m491;v13857/EN.Certificate.RowMoves326337.m458 v14348/EN.Certificate.RowMoves326337.m49\
    1;v13836/EN.Certificate.RowMoves326337.m459 v14336/EN.Certificate.RowMoves326337.m495;v13850/E\
    N.Certificate.RowMoves326337.m458 v14342/EN.Certificate.RowMoves326337.m491;v13864/EN.Certific\
    ate.RowMoves326337.m458 v14353/EN.Certificate.RowMoves326337.m497;v13871/EN.Certificate.RowMov\
    es326337.m458 v14358/EN.Certificate.RowMoves326337.m491;v13236/EN.Certificate.RowMoves326337.m\
    460 v14173/EN.Certificate.RowMoves326337.m503;v13270/EN.Certificate.RowMoves326337.m460 v14204\
    /EN.Certificate.RowMoves326337.m503;v13198/EN.Certificate.RowMoves326337.m460 v14117/EN.Certif\
    icate.RowMoves326337.m503;v13249/EN.Certificate.RowMoves326337.m460 v14179/EN.Certificate.RowM\
    oves326337.m503;v13154/EN.Certificate.RowMoves326337.m460 v14066/EN.Certificate.RowMoves326337\
    .m503;v13256/EN.Certificate.RowMoves326337.m460 v14185/EN.Certificate.RowMoves326337.m503;v132\
    63/EN.Certificate.RowMoves326337.m460 v14192/EN.Certificate.RowMoves326337.m503;v14106/EN.Cert\
    ificate.RowMoves326337.m462 v14422/EN.Certificate.RowMoves326337.m505;v14154/EN.Certificate.Ro\
    wMoves326337.m462 v14457/EN.Certificate.RowMoves326337.m505;v14133/EN.Certificate.RowMoves3263\
    37.m462 v14440/EN.Certificate.RowMoves326337.m505;v14112/EN.Certificate.RowMoves326337.m463 v1\
    4428/EN.Certificate.RowMoves326337.m509;v14126/EN.Certificate.RowMoves326337.m462 v14434/EN.Ce\
    rtificate.RowMoves326337.m505;v14061/EN.Certificate.RowMoves326337.m462 v14406/EN.Certificate.\
    RowMoves326337.m505;v14140/EN.Certificate.RowMoves326337.m462 v14445/EN.Certificate.RowMoves32\
    6337.m511;v14147/EN.Certificate.RowMoves326337.m462 v14450/EN.Certificate.RowMoves326337.m505;\
    v02283/EN.Certificate.RowMoves326337.m16;v02334/EN.Certificate.RowMoves326337.m16;v02298/EN.Ce\
    rtificate.RowMoves326337.m18;v02315/EN.Certificate.RowMoves326337.m16"

/-- The block column at an offset from column 000 in row 049. -/
noncomputable def Row049From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 049 from column 000. -/
def Row049From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 49) (Row049From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row049From000Witnesses[j.val]?.getD []) (Row049From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 049 from column 000. -/
abbrev Row049From000Claim (j : Fin 116) : Prop := Row049From000Test j = true

theorem Row049From000Tail : ∀ j : Fin 67, Row049From000Claim (indexAfter (n := 116) 49 j) := by
  exact RowCheck326337.sound (fun j : Fin 67 => Row049From000Test (indexAfter (n := 116) 49 j))
    (by checked_rfl)

theorem Row049From000Check : ∀ j : Fin 116, 49 ≤ j.val + 0 → Row049From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 49) Row049From000Tail j hupper


theorem Row049From000OK (j : Fin 116) (hupper : 49 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 49).val] = some F ∧
      decodeFlag root block.flags[(Row049From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row049From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row049From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows048From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09459 v12274;v09466 v12280;v09385 v12253;v0\
    9447 v12269;v09423 v12259;v09465 v12279;v02335;v11998 v13101;v02395;v12010 v13137;v02331;v1199\
    7 v13100;v02379;v11962 v13123;v11979 v13133;v13040 v13885;v13061 v14042;v13074 v13996;v13093 v\
    13930;v13081 v13962;v13088 v14022;v12490 v13284;v12509 v13385;v12489 v13283;v12468 v13315;v124\
    68 v13185;v12504 v13359;v13224 v14161;v13367 v14318;v13335 v14272;v13271 v14206;v13310 v14238;\
    v13180 v14099;v13354 v14298;v13092 v13928;v13058 v14040;v13037 v13883;v13078 v13960;v13071 v13\
    994;v13085 v14020;v13878 v14365;v14028 v14392;v13989 v14365;v13877 v14364;v13955 v14386;v1398\
    8 v14364;v14015 v14386;v13270 v14204;v13366 v14316;v13223 v14159;v13309 v14236;v13179 v14097;v\
    13334 v14270;v13353 v14296;v14154 v14457;v14304 v14484;v14265 v14457;v14153 v14456;v14231 v144\
    78;v14092 v14417;v14264 v14456;v14291 v14478;v02334;v02394;v02330;v02378"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09459/EN.Certificate.RowMoves326337.m429 v1\
    2274/EN.Certificate.RowMoves326337.m468;v09466/EN.Certificate.RowMoves326337.m428 v12280/EN.Ce\
    rtificate.RowMoves326337.m465;v09385/EN.Certificate.RowMoves326337.m429 v12253/EN.Certificate.\
    RowMoves326337.m468;v09447/EN.Certificate.RowMoves326337.m429 v12269/EN.Certificate.RowMoves32\
    6337.m468;v09423/EN.Certificate.RowMoves326337.m430 v12259/EN.Certificate.RowMoves326337.m473;\
    v09465/EN.Certificate.RowMoves326337.m430 v12279/EN.Certificate.RowMoves326337.m472;v02335/EN.\
    Certificate.RowMoves326337.m16;v11998/EN.Certificate.RowMoves326337.m431 v13101/EN.Certificate\
    .RowMoves326337.m479;v02395/EN.Certificate.RowMoves326337.m18;v12010/EN.Certificate.RowMoves32\
    6337.m433 v13137/EN.Certificate.RowMoves326337.m482;v02331/EN.Certificate.RowMoves326337.m18;v\
    11997/EN.Certificate.RowMoves326337.m433 v13100/EN.Certificate.RowMoves326337.m481;v02379/EN.C\
    ertificate.RowMoves326337.m18;v11962/EN.Certificate.RowMoves326337.m433 v13123/EN.Certificate.\
    RowMoves326337.m481;v11979/EN.Certificate.RowMoves326337.m433 v13133/EN.Certificate.RowMoves32\
    6337.m482;v13040/EN.Certificate.RowMoves326337.m437 v13885/EN.Certificate.RowMoves326337.m483;\
    v13061/EN.Certificate.RowMoves326337.m437 v14042/EN.Certificate.RowMoves326337.m483;v13074/EN.\
    Certificate.RowMoves326337.m437 v13996/EN.Certificate.RowMoves326337.m483;v13093/EN.Certificat\
    e.RowMoves326337.m439 v13930/EN.Certificate.RowMoves326337.m483;v13081/EN.Certificate.RowMoves\
    326337.m437 v13962/EN.Certificate.RowMoves326337.m483;v13088/EN.Certificate.RowMoves326337.m43\
    7 v14022/EN.Certificate.RowMoves326337.m483;v12490/EN.Certificate.RowMoves326337.m441 v13284/E\
    N.Certificate.RowMoves326337.m485;v12509/EN.Certificate.RowMoves326337.m444 v13385/EN.Certific\
    ate.RowMoves326337.m486;v12489/EN.Certificate.RowMoves326337.m444 v13283/EN.Certificate.RowMov\
    es326337.m486;v12468/EN.Certificate.RowMoves326337.m444 v13315/EN.Certificate.RowMoves326337.m\
    486;v12468/EN.Certificate.RowMoves326337.m445 v13185/EN.Certificate.RowMoves326337.m486;v12504\
    /EN.Certificate.RowMoves326337.m444 v13359/EN.Certificate.RowMoves326337.m486;v13224/EN.Certif\
    icate.RowMoves326337.m452 v14161/EN.Certificate.RowMoves326337.m487;v13367/EN.Certificate.RowM\
    oves326337.m452 v14318/EN.Certificate.RowMoves326337.m487;v13335/EN.Certificate.RowMoves326337\
    .m452 v14272/EN.Certificate.RowMoves326337.m487;v13271/EN.Certificate.RowMoves326337.m452 v142\
    06/EN.Certificate.RowMoves326337.m487;v13310/EN.Certificate.RowMoves326337.m452 v14238/EN.Cert\
    ificate.RowMoves326337.m487;v13180/EN.Certificate.RowMoves326337.m452 v14099/EN.Certificate.Ro\
    wMoves326337.m487;v13354/EN.Certificate.RowMoves326337.m452 v14298/EN.Certificate.RowMoves3263\
    37.m487;v13092/EN.Certificate.RowMoves326337.m455 v13928/EN.Certificate.RowMoves326337.m489;v1\
    3058/EN.Certificate.RowMoves326337.m455 v14040/EN.Certificate.RowMoves326337.m489;v13037/EN.Ce\
    rtificate.RowMoves326337.m455 v13883/EN.Certificate.RowMoves326337.m489;v13078/EN.Certificate.\
    RowMoves326337.m455 v13960/EN.Certificate.RowMoves326337.m489;v13071/EN.Certificate.RowMoves32\
    6337.m455 v13994/EN.Certificate.RowMoves326337.m489;v13085/EN.Certificate.RowMoves326337.m455 \
    v14020/EN.Certificate.RowMoves326337.m489;v13878/EN.Certificate.RowMoves326337.m458 v14365/EN.\
    Certificate.RowMoves326337.m491;v14028/EN.Certificate.RowMoves326337.m459 v14392/EN.Certificat\
    e.RowMoves326337.m495;v13989/EN.Certificate.RowMoves326337.m458 v14365/EN.Certificate.RowMoves\
    326337.m493;v13877/EN.Certificate.RowMoves326337.m459 v14364/EN.Certificate.RowMoves326337.m49\
    5;v13955/EN.Certificate.RowMoves326337.m459 v14386/EN.Certificate.RowMoves326337.m495;v13988/E\
    N.Certificate.RowMoves326337.m459 v14364/EN.Certificate.RowMoves326337.m497;v14015/EN.Certific\
    ate.RowMoves326337.m459 v14386/EN.Certificate.RowMoves326337.m497;v13270/EN.Certificate.RowMov\
    es326337.m460 v14204/EN.Certificate.RowMoves326337.m503;v13366/EN.Certificate.RowMoves326337.m\
    460 v14316/EN.Certificate.RowMoves326337.m503;v13223/EN.Certificate.RowMoves326337.m460 v14159\
    /EN.Certificate.RowMoves326337.m503;v13309/EN.Certificate.RowMoves326337.m460 v14236/EN.Certif\
    icate.RowMoves326337.m503;v13179/EN.Certificate.RowMoves326337.m460 v14097/EN.Certificate.RowM\
    oves326337.m503;v13334/EN.Certificate.RowMoves326337.m460 v14270/EN.Certificate.RowMoves326337\
    .m503;v13353/EN.Certificate.RowMoves326337.m460 v14296/EN.Certificate.RowMoves326337.m503;v141\
    54/EN.Certificate.RowMoves326337.m462 v14457/EN.Certificate.RowMoves326337.m505;v14304/EN.Cert\
    ificate.RowMoves326337.m463 v14484/EN.Certificate.RowMoves326337.m509;v14265/EN.Certificate.Ro\
    wMoves326337.m462 v14457/EN.Certificate.RowMoves326337.m507;v14153/EN.Certificate.RowMoves3263\
    37.m463 v14456/EN.Certificate.RowMoves326337.m509;v14231/EN.Certificate.RowMoves326337.m463 v1\
    4478/EN.Certificate.RowMoves326337.m509;v14092/EN.Certificate.RowMoves326337.m463 v14417/EN.Ce\
    rtificate.RowMoves326337.m509;v14264/EN.Certificate.RowMoves326337.m463 v14456/EN.Certificate.\
    RowMoves326337.m511;v14291/EN.Certificate.RowMoves326337.m463 v14478/EN.Certificate.RowMoves32\
    6337.m511;v02334/EN.Certificate.RowMoves326337.m16;v02394/EN.Certificate.RowMoves326337.m18;v0\
    2330/EN.Certificate.RowMoves326337.m18;v02378/EN.Certificate.RowMoves326337.m18"

/-- The block column at an offset from column 000 in row 050. -/
noncomputable def Row050From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 050 from column 000. -/
def Row050From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 50) (Row050From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row050From000Witnesses[j.val]?.getD []) (Row050From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 050 from column 000. -/
abbrev Row050From000Claim (j : Fin 116) : Prop := Row050From000Test j = true

theorem Row050From000Tail : ∀ j : Fin 66, Row050From000Claim (indexAfter (n := 116) 50 j) := by
  exact RowCheck326337.sound (fun j : Fin 66 => Row050From000Test (indexAfter (n := 116) 50 j))
    (by checked_rfl)

theorem Row050From000Check : ∀ j : Fin 116, 50 ≤ j.val + 0 → Row050From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 50) Row050From000Tail j hupper


theorem Row050From000OK (j : Fin 116) (hupper : 50 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 50).val] = some F ∧
      decodeFlag root block.flags[(Row050From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row050From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row050From000Check j hupper)



/-- The pattern keys and flag relabelings for row 051 starting at column 000. -/
noncomputable def Row051From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09479 v12280;v09399 v12259;v09454 v12\
      269;v09437 v12259;v09490 v12284;v02335;v11998 v13092;v02412;v12016 v13101;v02349;v12003 \
      v13096;v02379;v11962 v13078;v11979 v13085;v13040 v13878;v13067 v14035;v13074 v13989;v130\
      97 v13923;v13081 v13955;v13088 v14015;v12490 v13270;v12514 v13379;v12494 v13276;v12468 v\
      13309;v12468 v13179;v12504 v13353;v13224 v14154;v13373 v14311;v13335 v14265;v13278 v1419\
      9;v13310 v14231;v13180 v14092;v13354 v14291;v13101 v13928;v13101 v14047;v13053 v13890;v1\
      3123 v13960;v13123 v14001;v13133 v14020;v13885 v14365;v14035 v14397;v13996 v14365;v1389\
      1 v14370;v13962 v14386;v14002 v14370;v14022 v14386;v13284 v14204;v13379 v14323;v13229 v1\
      4166;v13315 v14236;v13185 v14097;v13340 v14277;v13359 v14296;v14161 v14457;v14311 v14489\
      \x3bv14272 v14457;v14167 v14462;v14238 v14478;v14099 v14417;v14278 v14462;v14298 v14478;\
      v02334;v02411;v02348;v02378"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09479/EN.Certificate.RowMoves326337.m\
      427 v12280/EN.Certificate.RowMoves326337.m467;v09399/EN.Certificate.RowMoves326337.m429 \
      v12259/EN.Certificate.RowMoves326337.m471;v09454/EN.Certificate.RowMoves326337.m427 v122\
      69/EN.Certificate.RowMoves326337.m469;v09437/EN.Certificate.RowMoves326337.m428 v12259/E\
      N.Certificate.RowMoves326337.m474;v09490/EN.Certificate.RowMoves326337.m430 v12284/EN.Ce\
      rtificate.RowMoves326337.m477;v02335/EN.Certificate.RowMoves326337.m17;v11998/EN.Certifi\
      cate.RowMoves326337.m432 v13092/EN.Certificate.RowMoves326337.m480;v02412/EN.Certificate\
      .RowMoves326337.m16;v12016/EN.Certificate.RowMoves326337.m431 v13101/EN.Certificate.RowM\
      oves326337.m480;v02349/EN.Certificate.RowMoves326337.m20;v12003/EN.Certificate.RowMoves3\
      26337.m435 v13096/EN.Certificate.RowMoves326337.m481;v02379/EN.Certificate.RowMoves32633\
      7.m19;v11962/EN.Certificate.RowMoves326337.m434 v13078/EN.Certificate.RowMoves326337.m48\
      0;v11979/EN.Certificate.RowMoves326337.m434 v13085/EN.Certificate.RowMoves326337.m480;v1\
      3040/EN.Certificate.RowMoves326337.m438 v13878/EN.Certificate.RowMoves326337.m483;v13067\
      /EN.Certificate.RowMoves326337.m437 v14035/EN.Certificate.RowMoves326337.m483;v13074/EN.\
      Certificate.RowMoves326337.m438 v13989/EN.Certificate.RowMoves326337.m483;v13097/EN.Cert\
      ificate.RowMoves326337.m439 v13923/EN.Certificate.RowMoves326337.m484;v13081/EN.Certific\
      ate.RowMoves326337.m438 v13955/EN.Certificate.RowMoves326337.m484;v13088/EN.Certificate.\
      RowMoves326337.m438 v14015/EN.Certificate.RowMoves326337.m484;v12490/EN.Certificate.RowM\
      oves326337.m443 v13270/EN.Certificate.RowMoves326337.m485;v12514/EN.Certificate.RowMoves\
      326337.m441 v13379/EN.Certificate.RowMoves326337.m485;v12494/EN.Certificate.RowMoves3263\
      37.m448 v13276/EN.Certificate.RowMoves326337.m486;v12468/EN.Certificate.RowMoves326337.m\
      446 v13309/EN.Certificate.RowMoves326337.m485;v12468/EN.Certificate.RowMoves326337.m447 \
      v13179/EN.Certificate.RowMoves326337.m485;v12504/EN.Certificate.RowMoves326337.m446 v133\
      53/EN.Certificate.RowMoves326337.m485;v13224/EN.Certificate.RowMoves326337.m453 v14154/E\
      N.Certificate.RowMoves326337.m487;v13373/EN.Certificate.RowMoves326337.m452 v14311/EN.Ce\
      rtificate.RowMoves326337.m487;v13335/EN.Certificate.RowMoves326337.m453 v14265/EN.Certif\
      icate.RowMoves326337.m487;v13278/EN.Certificate.RowMoves326337.m452 v14199/EN.Certificat\
      e.RowMoves326337.m488;v13310/EN.Certificate.RowMoves326337.m453 v14231/EN.Certificate.Ro\
      wMoves326337.m488;v13180/EN.Certificate.RowMoves326337.m453 v14092/EN.Certificate.RowMov\
      es326337.m488;v13354/EN.Certificate.RowMoves326337.m453 v14291/EN.Certificate.RowMoves32\
      6337.m488;v13101/EN.Certificate.RowMoves326337.m454 v13928/EN.Certificate.RowMoves326337\
      .m490;v13101/EN.Certificate.RowMoves326337.m455 v14047/EN.Certificate.RowMoves326337.m48\
      9;v13053/EN.Certificate.RowMoves326337.m457 v13890/EN.Certificate.RowMoves326337.m489;v1\
      3123/EN.Certificate.RowMoves326337.m456 v13960/EN.Certificate.RowMoves326337.m490;v13123\
      /EN.Certificate.RowMoves326337.m457 v14001/EN.Certificate.RowMoves326337.m489;v13133/EN.\
      Certificate.RowMoves326337.m457 v14020/EN.Certificate.RowMoves326337.m490;v13885/EN.Cert\
      ificate.RowMoves326337.m458 v14365/EN.Certificate.RowMoves326337.m492;v14035/EN.Certific\
      ate.RowMoves326337.m458 v14397/EN.Certificate.RowMoves326337.m491;v13996/EN.Certificate.\
      RowMoves326337.m458 v14365/EN.Certificate.RowMoves326337.m494;v13891/EN.Certificate.RowM\
      oves326337.m459 v14370/EN.Certificate.RowMoves326337.m499;v13962/EN.Certificate.RowMoves\
      326337.m458 v14386/EN.Certificate.RowMoves326337.m496;v14002/EN.Certificate.RowMoves3263\
      37.m459 v14370/EN.Certificate.RowMoves326337.m501;v14022/EN.Certificate.RowMoves326337.m\
      458 v14386/EN.Certificate.RowMoves326337.m498;v13284/EN.Certificate.RowMoves326337.m460 \
      v14204/EN.Certificate.RowMoves326337.m504;v13379/EN.Certificate.RowMoves326337.m460 v143\
      23/EN.Certificate.RowMoves326337.m503;v13229/EN.Certificate.RowMoves326337.m461 v14166/E\
      N.Certificate.RowMoves326337.m503;v13315/EN.Certificate.RowMoves326337.m461 v14236/EN.Ce\
      rtificate.RowMoves326337.m504;v13185/EN.Certificate.RowMoves326337.m461 v14097/EN.Certif\
      icate.RowMoves326337.m504;v13340/EN.Certificate.RowMoves326337.m461 v14277/EN.Certificat\
      e.RowMoves326337.m503;v13359/EN.Certificate.RowMoves326337.m461 v14296/EN.Certificate.Ro\
      wMoves326337.m504;v14161/EN.Certificate.RowMoves326337.m462 v14457/EN.Certificate.RowMov\
      es326337.m506;v14311/EN.Certificate.RowMoves326337.m462 v14489/EN.Certificate.RowMoves32\
      6337.m505;v14272/EN.Certificate.RowMoves326337.m462 v14457/EN.Certificate.RowMoves326337\
      .m508;v14167/EN.Certificate.RowMoves326337.m463 v14462/EN.Certificate.RowMoves326337.m51\
      3;v14238/EN.Certificate.RowMoves326337.m462 v14478/EN.Certificate.RowMoves326337.m510;v1\
      4099/EN.Certificate.RowMoves326337.m462 v14417/EN.Certificate.RowMoves326337.m510;v14278\
      /EN.Certificate.RowMoves326337.m463 v14462/EN.Certificate.RowMoves326337.m515;v14298/EN.\
      Certificate.RowMoves326337.m462 v14478/EN.Certificate.RowMoves326337.m512;v02334/EN.Cert\
      ificate.RowMoves326337.m17;v02411/EN.Certificate.RowMoves326337.m16;v02348/EN.Certificat\
      e.RowMoves326337.m20;v02378/EN.Certificate.RowMoves326337.m19"

/-- The block column at an offset from column 000 in row 051. -/
noncomputable def Row051From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 051 from column 000. -/
def Row051From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 51) (Row051From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row051From000Witnesses[j.val]?.getD []) (Row051From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 051 from column 000. -/
abbrev Row051From000Claim (j : Fin 116) : Prop := Row051From000Test j = true

theorem Row051From000Tail : ∀ j : Fin 65, Row051From000Claim (indexAfter (n := 116) 51 j) := by
  exact RowCheck326337.sound (fun j : Fin 65 => Row051From000Test (indexAfter (n := 116) 51 j))
    (by checked_rfl)

theorem Row051From000Check : ∀ j : Fin 116, 51 ≤ j.val + 0 → Row051From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 51) Row051From000Tail j hupper


theorem Row051From000OK (j : Fin 116) (hupper : 51 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 51).val] = some F ∧
      decodeFlag root block.flags[(Row051From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row051From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row051From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows048From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09361 v12237;v09379 v12247;v09373 v1\
      2242;v09392 v12252;v02299;v11991 v13064;v02331;v11997 v13100;v02280;v11984 v13057;v02312\
      \x3bv11955 v13070;v11972 v13084;v13038 v13843;v13093 v13930;v13079 v13911;v13059 v13898;\
      v13072 v13904;v13086 v13917;v12479 v13242;v12489 v13283;v12473 v13235;v12452 v13248;v124\
      52 v13153;v12483 v13262;v13199 v14119;v13271 v14206;v13257 v14187;v13237 v14174;v13250 v\
      14180;v13155 v14067;v13264 v14193;v13037 v13841;v13037 v13883;v13032 v13828;v13043 v1384\
      8;v13043 v13855;v13049 v13869;v13836 v14336;v13877 v14364;v13863 v14353;v13829 v14329;v1\
      3849 v14341;v13856 v14347;v13870 v14357;v13198 v14117;v13223 v14159;v13191 v14104;v1320\
      4 v14124;v13147 v14059;v13210 v14131;v13216 v14145;v14112 v14428;v14153 v14456;v14139 v1\
      4445;v14105 v14421;v14125 v14433;v14060 v14405;v14132 v14439;v14146 v14449;v02298;v02330\
      \x3bv02279;v02311"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09361/EN.Certificate.RowMoves326337.m429 \
    v12237/EN.Certificate.RowMoves326337.m475;v09379/EN.Certificate.RowMoves326337.m429 v12247/EN.\
    Certificate.RowMoves326337.m475;v09373/EN.Certificate.RowMoves326337.m430 v12242/EN.Certificat\
    e.RowMoves326337.m477;v09392/EN.Certificate.RowMoves326337.m430 v12252/EN.Certificate.RowMoves\
    326337.m475;v02299/EN.Certificate.RowMoves326337.m18;v11991/EN.Certificate.RowMoves326337.m43\
    3 v13064/EN.Certificate.RowMoves326337.m481;v02331/EN.Certificate.RowMoves326337.m18;v11997/EN\
    .Certificate.RowMoves326337.m433 v13100/EN.Certificate.RowMoves326337.m481;v02280/EN.Certifica\
    te.RowMoves326337.m20;v11984/EN.Certificate.RowMoves326337.m435 v13057/EN.Certificate.RowMoves\
    326337.m481;v02312/EN.Certificate.RowMoves326337.m20;v11955/EN.Certificate.RowMoves326337.m43\
    5 v13070/EN.Certificate.RowMoves326337.m481;v11972/EN.Certificate.RowMoves326337.m435 v13084/E\
    N.Certificate.RowMoves326337.m481;v13038/EN.Certificate.RowMoves326337.m439 v13843/EN.Certific\
    ate.RowMoves326337.m483;v13093/EN.Certificate.RowMoves326337.m439 v13930/EN.Certificate.RowMov\
    es326337.m483;v13079/EN.Certificate.RowMoves326337.m439 v13911/EN.Certificate.RowMoves326337.m\
    483;v13059/EN.Certificate.RowMoves326337.m439 v13898/EN.Certificate.RowMoves326337.m484;v13072\
    /EN.Certificate.RowMoves326337.m439 v13904/EN.Certificate.RowMoves326337.m484;v13086/EN.Certif\
    icate.RowMoves326337.m439 v13917/EN.Certificate.RowMoves326337.m484;v12479/EN.Certificate.RowM\
    oves326337.m444 v13242/EN.Certificate.RowMoves326337.m486;v12489/EN.Certificate.RowMoves326337\
    .m444 v13283/EN.Certificate.RowMoves326337.m486;v12473/EN.Certificate.RowMoves326337.m448 v132\
    35/EN.Certificate.RowMoves326337.m486;v12452/EN.Certificate.RowMoves326337.m448 v13248/EN.Cert\
    ificate.RowMoves326337.m486;v12452/EN.Certificate.RowMoves326337.m449 v13153/EN.Certificate.Ro\
    wMoves326337.m486;v12483/EN.Certificate.RowMoves326337.m448 v13262/EN.Certificate.RowMoves3263\
    37.m486;v13199/EN.Certificate.RowMoves326337.m452 v14119/EN.Certificate.RowMoves326337.m487;v1\
    3271/EN.Certificate.RowMoves326337.m452 v14206/EN.Certificate.RowMoves326337.m487;v13257/EN.Ce\
    rtificate.RowMoves326337.m452 v14187/EN.Certificate.RowMoves326337.m487;v13237/EN.Certificate.\
    RowMoves326337.m452 v14174/EN.Certificate.RowMoves326337.m488;v13250/EN.Certificate.RowMoves32\
    6337.m452 v14180/EN.Certificate.RowMoves326337.m488;v13155/EN.Certificate.RowMoves326337.m452 \
    v14067/EN.Certificate.RowMoves326337.m488;v13264/EN.Certificate.RowMoves326337.m452 v14193/EN.\
    Certificate.RowMoves326337.m488;v13037/EN.Certificate.RowMoves326337.m454 v13841/EN.Certificat\
    e.RowMoves326337.m489;v13037/EN.Certificate.RowMoves326337.m455 v13883/EN.Certificate.RowMoves\
    326337.m489;v13032/EN.Certificate.RowMoves326337.m457 v13828/EN.Certificate.RowMoves326337.m48\
    9;v13043/EN.Certificate.RowMoves326337.m456 v13848/EN.Certificate.RowMoves326337.m489;v13043/E\
    N.Certificate.RowMoves326337.m457 v13855/EN.Certificate.RowMoves326337.m489;v13049/EN.Certific\
    ate.RowMoves326337.m457 v13869/EN.Certificate.RowMoves326337.m489;v13836/EN.Certificate.RowMov\
    es326337.m459 v14336/EN.Certificate.RowMoves326337.m495;v13877/EN.Certificate.RowMoves326337.m\
    459 v14364/EN.Certificate.RowMoves326337.m495;v13863/EN.Certificate.RowMoves326337.m459 v14353\
    /EN.Certificate.RowMoves326337.m495;v13829/EN.Certificate.RowMoves326337.m459 v14329/EN.Certif\
    icate.RowMoves326337.m499;v13849/EN.Certificate.RowMoves326337.m459 v14341/EN.Certificate.RowM\
    oves326337.m499;v13856/EN.Certificate.RowMoves326337.m459 v14347/EN.Certificate.RowMoves326337\
    .m499;v13870/EN.Certificate.RowMoves326337.m459 v14357/EN.Certificate.RowMoves326337.m499;v131\
    98/EN.Certificate.RowMoves326337.m460 v14117/EN.Certificate.RowMoves326337.m503;v13223/EN.Cert\
    ificate.RowMoves326337.m460 v14159/EN.Certificate.RowMoves326337.m503;v13191/EN.Certificate.Ro\
    wMoves326337.m461 v14104/EN.Certificate.RowMoves326337.m503;v13204/EN.Certificate.RowMoves3263\
    37.m461 v14124/EN.Certificate.RowMoves326337.m503;v13147/EN.Certificate.RowMoves326337.m461 v1\
    4059/EN.Certificate.RowMoves326337.m503;v13210/EN.Certificate.RowMoves326337.m461 v14131/EN.Ce\
    rtificate.RowMoves326337.m503;v13216/EN.Certificate.RowMoves326337.m461 v14145/EN.Certificate.\
    RowMoves326337.m503;v14112/EN.Certificate.RowMoves326337.m463 v14428/EN.Certificate.RowMoves32\
    6337.m509;v14153/EN.Certificate.RowMoves326337.m463 v14456/EN.Certificate.RowMoves326337.m509;\
    v14139/EN.Certificate.RowMoves326337.m463 v14445/EN.Certificate.RowMoves326337.m509;v14105/EN.\
    Certificate.RowMoves326337.m463 v14421/EN.Certificate.RowMoves326337.m513;v14125/EN.Certificat\
    e.RowMoves326337.m463 v14433/EN.Certificate.RowMoves326337.m513;v14060/EN.Certificate.RowMoves\
    326337.m463 v14405/EN.Certificate.RowMoves326337.m513;v14132/EN.Certificate.RowMoves326337.m46\
    3 v14439/EN.Certificate.RowMoves326337.m513;v14146/EN.Certificate.RowMoves326337.m463 v14449/E\
    N.Certificate.RowMoves326337.m513;v02298/EN.Certificate.RowMoves326337.m18;v02330/EN.Certifica\
    te.RowMoves326337.m18;v02279/EN.Certificate.RowMoves326337.m20;v02311/EN.Certificate.RowMoves3\
    26337.m20"

/-- The block column at an offset from column 000 in row 052. -/
noncomputable def Row052From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 052 from column 000. -/
def Row052From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 52) (Row052From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row052From000Witnesses[j.val]?.getD []) (Row052From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 052 from column 000. -/
abbrev Row052From000Claim (j : Fin 116) : Prop := Row052From000Test j = true

theorem Row052From000Tail : ∀ j : Fin 64, Row052From000Claim (indexAfter (n := 116) 52 j) := by
  exact RowCheck326337.sound (fun j : Fin 64 => Row052From000Test (indexAfter (n := 116) 52 j))
    (by checked_rfl)

theorem Row052From000Check : ∀ j : Fin 116, 52 ≤ j.val + 0 → Row052From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 52) Row052From000Tail j hupper


theorem Row052From000OK (j : Fin 116) (hupper : 52 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 52).val] = some F ∧
      decodeFlag root block.flags[(Row052From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row052From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row052From000Check j hupper)



/-- The pattern keys and flag relabelings for row 053 starting at column 000. -/
noncomputable def Row053From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09442 v12264;v09417 v12247;v09453 v\
      12268;v02316;v11956 v13071;v02379;v11962 v13123;v02312;v11955 v13070;v02365;v11945 v1310\
      7;v11950 v13117;v13044 v13850;v13081 v13962;v13114 v13943;v13072 v13904;v13108 v13936;v1\
      3118 v13949;v12453 v13249;v12468 v13315;v12452 v13248;v12447 v13290;v12458 v13160;v1246\
      2 v13302;v13205 v14126;v13310 v14238;v13297 v14219;v13250 v14180;v13291 v14212;v13161 v1\
      4073;v13303 v14225;v13071 v13903;v13078 v13960;v13043 v13848;v13107 v13935;v13113 v13941\
      \x3bv13117 v13948;v13850 v14342;v13955 v14386;v13943 v14358;v13849 v14341;v13936 v14376;\
      v13942 v14357;v13949 v14381;v13249 v14179;v13309 v14236;v13204 v14124;v13290 v14211;v131\
      60 v14072;v13296 v14217;v13302 v14224;v14126 v14434;v14231 v14478;v14219 v14450;v14125 v\
      14433;v14212 v14468;v14073 v14411;v14218 v14449;v14225 v14473;v02315;v02378;v02311;v0236\
      4"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09442/EN.Certificate.RowMoves326337.m42\
    9 v12264/EN.Certificate.RowMoves326337.m477;v09417/EN.Certificate.RowMoves326337.m430 v12247/E\
    N.Certificate.RowMoves326337.m477;v09453/EN.Certificate.RowMoves326337.m430 v12268/EN.Certific\
    ate.RowMoves326337.m477;v02316/EN.Certificate.RowMoves326337.m16;v11956/EN.Certificate.RowMove\
    s326337.m431 v13071/EN.Certificate.RowMoves326337.m479;v02379/EN.Certificate.RowMoves326337.m1\
    8;v11962/EN.Certificate.RowMoves326337.m433 v13123/EN.Certificate.RowMoves326337.m481;v02312/E\
    N.Certificate.RowMoves326337.m20;v11955/EN.Certificate.RowMoves326337.m435 v13070/EN.Certifica\
    te.RowMoves326337.m481;v02365/EN.Certificate.RowMoves326337.m21;v11945/EN.Certificate.RowMoves\
    326337.m436 v13107/EN.Certificate.RowMoves326337.m481;v11950/EN.Certificate.RowMoves326337.m43\
    6 v13117/EN.Certificate.RowMoves326337.m481;v13044/EN.Certificate.RowMoves326337.m439 v13850/E\
    N.Certificate.RowMoves326337.m483;v13081/EN.Certificate.RowMoves326337.m437 v13962/EN.Certific\
    ate.RowMoves326337.m483;v13114/EN.Certificate.RowMoves326337.m439 v13943/EN.Certificate.RowMov\
    es326337.m483;v13072/EN.Certificate.RowMoves326337.m439 v13904/EN.Certificate.RowMoves326337.m\
    484;v13108/EN.Certificate.RowMoves326337.m439 v13936/EN.Certificate.RowMoves326337.m484;v13118\
    /EN.Certificate.RowMoves326337.m439 v13949/EN.Certificate.RowMoves326337.m484;v12453/EN.Certif\
    icate.RowMoves326337.m441 v13249/EN.Certificate.RowMoves326337.m485;v12468/EN.Certificate.RowM\
    oves326337.m444 v13315/EN.Certificate.RowMoves326337.m486;v12452/EN.Certificate.RowMoves326337\
    .m448 v13248/EN.Certificate.RowMoves326337.m486;v12447/EN.Certificate.RowMoves326337.m450 v132\
    90/EN.Certificate.RowMoves326337.m486;v12458/EN.Certificate.RowMoves326337.m450 v13160/EN.Cert\
    ificate.RowMoves326337.m486;v12462/EN.Certificate.RowMoves326337.m450 v13302/EN.Certificate.Ro\
    wMoves326337.m486;v13205/EN.Certificate.RowMoves326337.m452 v14126/EN.Certificate.RowMoves3263\
    37.m487;v13310/EN.Certificate.RowMoves326337.m452 v14238/EN.Certificate.RowMoves326337.m487;v1\
    3297/EN.Certificate.RowMoves326337.m452 v14219/EN.Certificate.RowMoves326337.m487;v13250/EN.Ce\
    rtificate.RowMoves326337.m452 v14180/EN.Certificate.RowMoves326337.m488;v13291/EN.Certificate.\
    RowMoves326337.m452 v14212/EN.Certificate.RowMoves326337.m488;v13161/EN.Certificate.RowMoves32\
    6337.m452 v14073/EN.Certificate.RowMoves326337.m488;v13303/EN.Certificate.RowMoves326337.m452 \
    v14225/EN.Certificate.RowMoves326337.m488;v13071/EN.Certificate.RowMoves326337.m454 v13903/EN.\
    Certificate.RowMoves326337.m489;v13078/EN.Certificate.RowMoves326337.m455 v13960/EN.Certificat\
    e.RowMoves326337.m489;v13043/EN.Certificate.RowMoves326337.m456 v13848/EN.Certificate.RowMoves\
    326337.m489;v13107/EN.Certificate.RowMoves326337.m456 v13935/EN.Certificate.RowMoves326337.m48\
    9;v13113/EN.Certificate.RowMoves326337.m457 v13941/EN.Certificate.RowMoves326337.m489;v13117/E\
    N.Certificate.RowMoves326337.m456 v13948/EN.Certificate.RowMoves326337.m489;v13850/EN.Certific\
    ate.RowMoves326337.m458 v14342/EN.Certificate.RowMoves326337.m491;v13955/EN.Certificate.RowMov\
    es326337.m459 v14386/EN.Certificate.RowMoves326337.m495;v13943/EN.Certificate.RowMoves326337.m\
    458 v14358/EN.Certificate.RowMoves326337.m493;v13849/EN.Certificate.RowMoves326337.m459 v14341\
    /EN.Certificate.RowMoves326337.m499;v13936/EN.Certificate.RowMoves326337.m459 v14376/EN.Certif\
    icate.RowMoves326337.m500;v13942/EN.Certificate.RowMoves326337.m459 v14357/EN.Certificate.RowM\
    oves326337.m501;v13949/EN.Certificate.RowMoves326337.m459 v14381/EN.Certificate.RowMoves326337\
    .m500;v13249/EN.Certificate.RowMoves326337.m460 v14179/EN.Certificate.RowMoves326337.m503;v133\
    09/EN.Certificate.RowMoves326337.m460 v14236/EN.Certificate.RowMoves326337.m503;v13204/EN.Cert\
    ificate.RowMoves326337.m461 v14124/EN.Certificate.RowMoves326337.m503;v13290/EN.Certificate.Ro\
    wMoves326337.m461 v14211/EN.Certificate.RowMoves326337.m503;v13160/EN.Certificate.RowMoves3263\
    37.m461 v14072/EN.Certificate.RowMoves326337.m503;v13296/EN.Certificate.RowMoves326337.m461 v1\
    4217/EN.Certificate.RowMoves326337.m503;v13302/EN.Certificate.RowMoves326337.m461 v14224/EN.Ce\
    rtificate.RowMoves326337.m503;v14126/EN.Certificate.RowMoves326337.m462 v14434/EN.Certificate.\
    RowMoves326337.m505;v14231/EN.Certificate.RowMoves326337.m463 v14478/EN.Certificate.RowMoves32\
    6337.m509;v14219/EN.Certificate.RowMoves326337.m462 v14450/EN.Certificate.RowMoves326337.m507;\
    v14125/EN.Certificate.RowMoves326337.m463 v14433/EN.Certificate.RowMoves326337.m513;v14212/EN.\
    Certificate.RowMoves326337.m463 v14468/EN.Certificate.RowMoves326337.m514;v14073/EN.Certificat\
    e.RowMoves326337.m463 v14411/EN.Certificate.RowMoves326337.m514;v14218/EN.Certificate.RowMoves\
    326337.m463 v14449/EN.Certificate.RowMoves326337.m515;v14225/EN.Certificate.RowMoves326337.m46\
    3 v14473/EN.Certificate.RowMoves326337.m514;v02315/EN.Certificate.RowMoves326337.m16;v02378/EN\
    .Certificate.RowMoves326337.m18;v02311/EN.Certificate.RowMoves326337.m20;v02364/EN.Certificate\
    .RowMoves326337.m21"

/-- The block column at an offset from column 000 in row 053. -/
noncomputable def Row053From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 053 from column 000. -/
def Row053From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 53) (Row053From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row053From000Witnesses[j.val]?.getD []) (Row053From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 053 from column 000. -/
abbrev Row053From000Claim (j : Fin 116) : Prop := Row053From000Test j = true

theorem Row053From000Tail : ∀ j : Fin 63, Row053From000Claim (indexAfter (n := 116) 53 j) := by
  exact RowCheck326337.sound (fun j : Fin 63 => Row053From000Test (indexAfter (n := 116) 53 j))
    (by checked_rfl)

theorem Row053From000Check : ∀ j : Fin 116, 53 ≤ j.val + 0 → Row053From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 53) Row053From000Tail j hupper


theorem Row053From000OK (j : Fin 116) (hupper : 53 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 53).val] = some F ∧
      decodeFlag root block.flags[(Row053From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row053From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row053From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows048From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09411 v12242;v09436 v12258;v02299;v1199\
    1 v13037;v02349;v12003 v13053;v02296;v11990 v13036;v02312;v11955 v13043;v11972 v13049;v13038 v\
    13836;v13097 v13891;v13079 v13863;v13065 v13842;v13072 v13849;v13086 v13870;v12479 v13198;v124\
    94 v13229;v12478 v13197;v12452 v13204;v12452 v13147;v12483 v13216;v13199 v14112;v13278 v14167;\
    v13257 v14139;v13243 v14118;v13250 v14125;v13155 v14060;v13264 v14146;v13064 v13841;v13096 v13\
    890;v13036 v13835;v13070 v13848;v13077 v13862;v13084 v13869;v13843 v14336;v13923 v14370;v1391\
    1 v14353;v13842 v14335;v13904 v14341;v13910 v14352;v13917 v14357;v13242 v14117;v13276 v14166;v\
    13197 v14111;v13248 v14124;v13153 v14059;v13255 v14138;v13262 v14145;v14119 v14428;v14199 v144\
    62;v14187 v14445;v14118 v14427;v14180 v14433;v14067 v14405;v14186 v14444;v14193 v14449;v02298;\
    v02348;v02295;v02311"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09411/EN.Certificate.RowMoves32633\
      7.m429 v12242/EN.Certificate.RowMoves326337.m478;v09436/EN.Certificate.RowMoves326337.m4\
      29 v12258/EN.Certificate.RowMoves326337.m476;v02299/EN.Certificate.RowMoves326337.m19;v1\
      1991/EN.Certificate.RowMoves326337.m434 v13037/EN.Certificate.RowMoves326337.m479;v02349\
      /EN.Certificate.RowMoves326337.m21;v12003/EN.Certificate.RowMoves326337.m436 v13053/EN.C\
      ertificate.RowMoves326337.m482;v02296/EN.Certificate.RowMoves326337.m21;v11990/EN.Certif\
      icate.RowMoves326337.m436 v13036/EN.Certificate.RowMoves326337.m481;v02312/EN.Certificat\
      e.RowMoves326337.m21;v11955/EN.Certificate.RowMoves326337.m436 v13043/EN.Certificate.Row\
      Moves326337.m481;v11972/EN.Certificate.RowMoves326337.m436 v13049/EN.Certificate.RowMove\
      s326337.m482;v13038/EN.Certificate.RowMoves326337.m440 v13836/EN.Certificate.RowMoves326\
      337.m484;v13097/EN.Certificate.RowMoves326337.m440 v13891/EN.Certificate.RowMoves326337.\
      m484;v13079/EN.Certificate.RowMoves326337.m440 v13863/EN.Certificate.RowMoves326337.m484\
      \x3bv13065/EN.Certificate.RowMoves326337.m439 v13842/EN.Certificate.RowMoves326337.m484;\
      v13072/EN.Certificate.RowMoves326337.m440 v13849/EN.Certificate.RowMoves326337.m484;v130\
      86/EN.Certificate.RowMoves326337.m440 v13870/EN.Certificate.RowMoves326337.m484;v12479/E\
      N.Certificate.RowMoves326337.m446 v13198/EN.Certificate.RowMoves326337.m485;v12494/EN.Ce\
      rtificate.RowMoves326337.m450 v13229/EN.Certificate.RowMoves326337.m486;v12478/EN.Certif\
      icate.RowMoves326337.m450 v13197/EN.Certificate.RowMoves326337.m486;v12452/EN.Certificat\
      e.RowMoves326337.m450 v13204/EN.Certificate.RowMoves326337.m486;v12452/EN.Certificate.Ro\
      wMoves326337.m451 v13147/EN.Certificate.RowMoves326337.m486;v12483/EN.Certificate.RowMov\
      es326337.m450 v13216/EN.Certificate.RowMoves326337.m486;v13199/EN.Certificate.RowMoves32\
      6337.m453 v14112/EN.Certificate.RowMoves326337.m488;v13278/EN.Certificate.RowMoves326337\
      .m453 v14167/EN.Certificate.RowMoves326337.m488;v13257/EN.Certificate.RowMoves326337.m45\
      3 v14139/EN.Certificate.RowMoves326337.m488;v13243/EN.Certificate.RowMoves326337.m452 v1\
      4118/EN.Certificate.RowMoves326337.m488;v13250/EN.Certificate.RowMoves326337.m453 v14125\
      /EN.Certificate.RowMoves326337.m488;v13155/EN.Certificate.RowMoves326337.m453 v14060/EN.\
      Certificate.RowMoves326337.m488;v13264/EN.Certificate.RowMoves326337.m453 v14146/EN.Cert\
      ificate.RowMoves326337.m488;v13064/EN.Certificate.RowMoves326337.m456 v13841/EN.Certific\
      ate.RowMoves326337.m490;v13096/EN.Certificate.RowMoves326337.m456 v13890/EN.Certificate.\
      RowMoves326337.m490;v13036/EN.Certificate.RowMoves326337.m456 v13835/EN.Certificate.RowM\
      oves326337.m489;v13070/EN.Certificate.RowMoves326337.m456 v13848/EN.Certificate.RowMoves\
      326337.m490;v13077/EN.Certificate.RowMoves326337.m456 v13862/EN.Certificate.RowMoves3263\
      37.m490;v13084/EN.Certificate.RowMoves326337.m456 v13869/EN.Certificate.RowMoves326337.m\
      490;v13843/EN.Certificate.RowMoves326337.m458 v14336/EN.Certificate.RowMoves326337.m496;\
      v13923/EN.Certificate.RowMoves326337.m459 v14370/EN.Certificate.RowMoves326337.m500;v139\
      11/EN.Certificate.RowMoves326337.m458 v14353/EN.Certificate.RowMoves326337.m496;v13842/E\
      N.Certificate.RowMoves326337.m459 v14335/EN.Certificate.RowMoves326337.m500;v13904/EN.Ce\
      rtificate.RowMoves326337.m459 v14341/EN.Certificate.RowMoves326337.m500;v13910/EN.Certif\
      icate.RowMoves326337.m459 v14352/EN.Certificate.RowMoves326337.m500;v13917/EN.Certificat\
      e.RowMoves326337.m459 v14357/EN.Certificate.RowMoves326337.m500;v13242/EN.Certificate.Ro\
      wMoves326337.m461 v14117/EN.Certificate.RowMoves326337.m504;v13276/EN.Certificate.RowMov\
      es326337.m461 v14166/EN.Certificate.RowMoves326337.m504;v13197/EN.Certificate.RowMoves32\
      6337.m461 v14111/EN.Certificate.RowMoves326337.m503;v13248/EN.Certificate.RowMoves326337\
      .m461 v14124/EN.Certificate.RowMoves326337.m504;v13153/EN.Certificate.RowMoves326337.m46\
      1 v14059/EN.Certificate.RowMoves326337.m504;v13255/EN.Certificate.RowMoves326337.m461 v1\
      4138/EN.Certificate.RowMoves326337.m504;v13262/EN.Certificate.RowMoves326337.m461 v14145\
      /EN.Certificate.RowMoves326337.m504;v14119/EN.Certificate.RowMoves326337.m462 v14428/EN.\
      Certificate.RowMoves326337.m510;v14199/EN.Certificate.RowMoves326337.m463 v14462/EN.Cert\
      ificate.RowMoves326337.m514;v14187/EN.Certificate.RowMoves326337.m462 v14445/EN.Certific\
      ate.RowMoves326337.m510;v14118/EN.Certificate.RowMoves326337.m463 v14427/EN.Certificate.\
      RowMoves326337.m514;v14180/EN.Certificate.RowMoves326337.m463 v14433/EN.Certificate.RowM\
      oves326337.m514;v14067/EN.Certificate.RowMoves326337.m463 v14405/EN.Certificate.RowMoves\
      326337.m514;v14186/EN.Certificate.RowMoves326337.m463 v14444/EN.Certificate.RowMoves3263\
      37.m514;v14193/EN.Certificate.RowMoves326337.m463 v14449/EN.Certificate.RowMoves326337.m\
      514;v02298/EN.Certificate.RowMoves326337.m19;v02348/EN.Certificate.RowMoves326337.m21;v0\
      2295/EN.Certificate.RowMoves326337.m21;v02311/EN.Certificate.RowMoves326337.m21"

/-- The block column at an offset from column 000 in row 054. -/
noncomputable def Row054From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 054 from column 000. -/
def Row054From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 54) (Row054From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row054From000Witnesses[j.val]?.getD []) (Row054From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 054 from column 000. -/
abbrev Row054From000Claim (j : Fin 116) : Prop := Row054From000Test j = true

theorem Row054From000Tail : ∀ j : Fin 62, Row054From000Claim (indexAfter (n := 116) 54 j) := by
  exact RowCheck326337.sound (fun j : Fin 62 => Row054From000Test (indexAfter (n := 116) 54 j))
    (by checked_rfl)

theorem Row054From000Check : ∀ j : Fin 116, 54 ≤ j.val + 0 → Row054From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 54) Row054From000Tail j hupper


theorem Row054From000OK (j : Fin 116) (hupper : 54 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 54).val] = some F ∧
      decodeFlag root block.flags[(Row054From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row054From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row054From000Check j hupper)



/-- The pattern keys and flag relabelings for row 055 starting at column 000. -/
noncomputable def Row055From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09478 v12278;v02353;v12004 v13096\
      \x3bv02408;v12015 v13100;v02328;v11996 v13091;v02376;v11961 v13077;v11978 v13084;v13054 \
      v13892;v13104 v14048;v13126 v14003;v13102 v13929;v13124 v13961;v13134 v14021;v12495 v132\
      77;v12513 v13378;v12488 v13269;v12467 v13308;v12467 v13178;v12503 v13352;v13230 v14168;v\
      13380 v14324;v13341 v14279;v13285 v14205;v13316 v14237;v13186 v14098;v13360 v14297;v1309\
      6 v13922;v13064 v14033;v13036 v13876;v13077 v13954;v13070 v13987;v13084 v14014;v13892 v1\
      4371;v14034 v14396;v14003 v14371;v13884 v14363;v13961 v14385;v13995 v14363;v14021 v14385\
      \x3bv13277 v14198;v13372 v14309;v13222 v14152;v13308 v14230;v13178 v14091;v13333 v14263;\
      v13352 v14290;v14168 v14463;v14310 v14488;v14279 v14463;v14160 v14455;v14237 v14477;v140\
      98 v14416;v14271 v14455;v14297 v14477;v02352;v02407;v02327;v02375"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09478/EN.Certificate.RowMoves3263\
      37.m429 v12278/EN.Certificate.RowMoves326337.m475;v02353/EN.Certificate.RowMoves326337.m\
      16;v12004/EN.Certificate.RowMoves326337.m431 v13096/EN.Certificate.RowMoves326337.m482;v\
      02408/EN.Certificate.RowMoves326337.m20;v12015/EN.Certificate.RowMoves326337.m435 v13100\
      /EN.Certificate.RowMoves326337.m482;v02328/EN.Certificate.RowMoves326337.m20;v11996/EN.C\
      ertificate.RowMoves326337.m435 v13091/EN.Certificate.RowMoves326337.m482;v02376/EN.Certi\
      ficate.RowMoves326337.m21;v11961/EN.Certificate.RowMoves326337.m436 v13077/EN.Certificat\
      e.RowMoves326337.m482;v11978/EN.Certificate.RowMoves326337.m436 v13084/EN.Certificate.Ro\
      wMoves326337.m482;v13054/EN.Certificate.RowMoves326337.m439 v13892/EN.Certificate.RowMov\
      es326337.m483;v13104/EN.Certificate.RowMoves326337.m437 v14048/EN.Certificate.RowMoves32\
      6337.m484;v13126/EN.Certificate.RowMoves326337.m437 v14003/EN.Certificate.RowMoves326337\
      .m483;v13102/EN.Certificate.RowMoves326337.m439 v13929/EN.Certificate.RowMoves326337.m48\
      4;v13124/EN.Certificate.RowMoves326337.m439 v13961/EN.Certificate.RowMoves326337.m484;v1\
      3134/EN.Certificate.RowMoves326337.m439 v14021/EN.Certificate.RowMoves326337.m484;v12495\
      /EN.Certificate.RowMoves326337.m441 v13277/EN.Certificate.RowMoves326337.m485;v12513/EN.\
      Certificate.RowMoves326337.m448 v13378/EN.Certificate.RowMoves326337.m486;v12488/EN.Cert\
      ificate.RowMoves326337.m448 v13269/EN.Certificate.RowMoves326337.m486;v12467/EN.Certific\
      ate.RowMoves326337.m450 v13308/EN.Certificate.RowMoves326337.m486;v12467/EN.Certificate.\
      RowMoves326337.m451 v13178/EN.Certificate.RowMoves326337.m486;v12503/EN.Certificate.RowM\
      oves326337.m450 v13352/EN.Certificate.RowMoves326337.m486;v13230/EN.Certificate.RowMoves\
      326337.m452 v14168/EN.Certificate.RowMoves326337.m487;v13380/EN.Certificate.RowMoves3263\
      37.m452 v14324/EN.Certificate.RowMoves326337.m488;v13341/EN.Certificate.RowMoves326337.m\
      452 v14279/EN.Certificate.RowMoves326337.m487;v13285/EN.Certificate.RowMoves326337.m452 \
      v14205/EN.Certificate.RowMoves326337.m488;v13316/EN.Certificate.RowMoves326337.m452 v142\
      37/EN.Certificate.RowMoves326337.m488;v13186/EN.Certificate.RowMoves326337.m452 v14098/E\
      N.Certificate.RowMoves326337.m488;v13360/EN.Certificate.RowMoves326337.m452 v14297/EN.Ce\
      rtificate.RowMoves326337.m488;v13096/EN.Certificate.RowMoves326337.m457 v13922/EN.Certif\
      icate.RowMoves326337.m489;v13064/EN.Certificate.RowMoves326337.m457 v14033/EN.Certificat\
      e.RowMoves326337.m489;v13036/EN.Certificate.RowMoves326337.m457 v13876/EN.Certificate.Ro\
      wMoves326337.m489;v13077/EN.Certificate.RowMoves326337.m457 v13954/EN.Certificate.RowMov\
      es326337.m489;v13070/EN.Certificate.RowMoves326337.m457 v13987/EN.Certificate.RowMoves32\
      6337.m489;v13084/EN.Certificate.RowMoves326337.m457 v14014/EN.Certificate.RowMoves326337\
      .m489;v13892/EN.Certificate.RowMoves326337.m458 v14371/EN.Certificate.RowMoves326337.m49\
      1;v14034/EN.Certificate.RowMoves326337.m459 v14396/EN.Certificate.RowMoves326337.m499;v1\
      4003/EN.Certificate.RowMoves326337.m458 v14371/EN.Certificate.RowMoves326337.m493;v13884\
      /EN.Certificate.RowMoves326337.m459 v14363/EN.Certificate.RowMoves326337.m499;v13961/EN.\
      Certificate.RowMoves326337.m459 v14385/EN.Certificate.RowMoves326337.m500;v13995/EN.Cert\
      ificate.RowMoves326337.m459 v14363/EN.Certificate.RowMoves326337.m501;v14021/EN.Certific\
      ate.RowMoves326337.m459 v14385/EN.Certificate.RowMoves326337.m502;v13277/EN.Certificate.\
      RowMoves326337.m460 v14198/EN.Certificate.RowMoves326337.m503;v13372/EN.Certificate.RowM\
      oves326337.m461 v14309/EN.Certificate.RowMoves326337.m503;v13222/EN.Certificate.RowMoves\
      326337.m461 v14152/EN.Certificate.RowMoves326337.m503;v13308/EN.Certificate.RowMoves3263\
      37.m461 v14230/EN.Certificate.RowMoves326337.m503;v13178/EN.Certificate.RowMoves326337.m\
      461 v14091/EN.Certificate.RowMoves326337.m503;v13333/EN.Certificate.RowMoves326337.m461 \
      v14263/EN.Certificate.RowMoves326337.m503;v13352/EN.Certificate.RowMoves326337.m461 v142\
      90/EN.Certificate.RowMoves326337.m503;v14168/EN.Certificate.RowMoves326337.m462 v14463/E\
      N.Certificate.RowMoves326337.m505;v14310/EN.Certificate.RowMoves326337.m463 v14488/EN.Ce\
      rtificate.RowMoves326337.m513;v14279/EN.Certificate.RowMoves326337.m462 v14463/EN.Certif\
      icate.RowMoves326337.m507;v14160/EN.Certificate.RowMoves326337.m463 v14455/EN.Certificat\
      e.RowMoves326337.m513;v14237/EN.Certificate.RowMoves326337.m463 v14477/EN.Certificate.Ro\
      wMoves326337.m514;v14098/EN.Certificate.RowMoves326337.m463 v14416/EN.Certificate.RowMov\
      es326337.m514;v14271/EN.Certificate.RowMoves326337.m463 v14455/EN.Certificate.RowMoves32\
      6337.m515;v14297/EN.Certificate.RowMoves326337.m463 v14477/EN.Certificate.RowMoves326337\
      .m516;v02352/EN.Certificate.RowMoves326337.m16;v02407/EN.Certificate.RowMoves326337.m20;\
      v02327/EN.Certificate.RowMoves326337.m20;v02375/EN.Certificate.RowMoves326337.m21"

/-- The block column at an offset from column 000 in row 055. -/
noncomputable def Row055From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 055 from column 000. -/
def Row055From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 55) (Row055From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row055From000Witnesses[j.val]?.getD []) (Row055From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 055 from column 000. -/
abbrev Row055From000Claim (j : Fin 116) : Prop := Row055From000Test j = true

theorem Row055From000Tail : ∀ j : Fin 61, Row055From000Claim (indexAfter (n := 116) 55 j) := by
  exact RowCheck326337.sound (fun j : Fin 61 => Row055From000Test (indexAfter (n := 116) 55 j))
    (by checked_rfl)

theorem Row055From000Check : ∀ j : Fin 116, 55 ≤ j.val + 0 → Row055From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 55) Row055From000Tail j hupper


theorem Row055From000OK (j : Fin 116) (hupper : 55 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 55).val] = some F ∧
      decodeFlag root block.flags[(Row055From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row055From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row055From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows056From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00281;v01972;v00375;v02009;v0031\
      0;v01988;v00340;v01882;v01935;v02561;v02604;v02583;v02598;v02577;v02616;v02429;v02470;v0\
      2453;v02444;v02441;v02486;v02797;v02894;v02873;v02852;v02831;v02811;v02915;v02721;v02742\
      \x3bv02590;v02645;v02682;v02755;v03096;v03204;v03154;v03114;v03133;v03167;v03183;v02928;\
      v03004;v02844;v02948;v02823;v02962;v02983;v03342;v03450;v03400;v03360;v03379;v03293;v034\
      13;v03429;v00280;v00374;v00309;v00339"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00281/EN.Certificate.RowMoves326\
      337.m0;v01972/EN.Certificate.RowMoves326337.m22;v00375/EN.Certificate.RowMoves326337.m0;\
      v02009/EN.Certificate.RowMoves326337.m22;v00310/EN.Certificate.RowMoves326337.m1;v01988/\
      EN.Certificate.RowMoves326337.m23;v00340/EN.Certificate.RowMoves326337.m0;v01882/EN.Cert\
      ificate.RowMoves326337.m22;v01935/EN.Certificate.RowMoves326337.m22;v02561/EN.Certificat\
      e.RowMoves326337.m25;v02604/EN.Certificate.RowMoves326337.m24;v02583/EN.Certificate.RowM\
      oves326337.m24;v02598/EN.Certificate.RowMoves326337.m25;v02577/EN.Certificate.RowMoves32\
      6337.m25;v02616/EN.Certificate.RowMoves326337.m25;v02429/EN.Certificate.RowMoves326337.m\
      517;v02470/EN.Certificate.RowMoves326337.m517;v02453/EN.Certificate.RowMoves326337.m32;v\
      02444/EN.Certificate.RowMoves326337.m27;v02441/EN.Certificate.RowMoves326337.m28;v02486/\
      EN.Certificate.RowMoves326337.m517;v02797/EN.Certificate.RowMoves326337.m33;v02894/EN.Ce\
      rtificate.RowMoves326337.m33;v02873/EN.Certificate.RowMoves326337.m33;v02852/EN.Certific\
      ate.RowMoves326337.m33;v02831/EN.Certificate.RowMoves326337.m33;v02811/EN.Certificate.Ro\
      wMoves326337.m34;v02915/EN.Certificate.RowMoves326337.m33;v02721/EN.Certificate.RowMoves\
      326337.m35;v02742/EN.Certificate.RowMoves326337.m35;v02590/EN.Certificate.RowMoves326337\
      .m35;v02645/EN.Certificate.RowMoves326337.m35;v02682/EN.Certificate.RowMoves326337.m36;v\
      02755/EN.Certificate.RowMoves326337.m35;v03096/EN.Certificate.RowMoves326337.m37;v03204/\
      EN.Certificate.RowMoves326337.m37;v03154/EN.Certificate.RowMoves326337.m37;v03114/EN.Cer\
      tificate.RowMoves326337.m39;v03133/EN.Certificate.RowMoves326337.m37;v03167/EN.Certifica\
      te.RowMoves326337.m40;v03183/EN.Certificate.RowMoves326337.m37;v02928/EN.Certificate.Row\
      Moves326337.m41;v03004/EN.Certificate.RowMoves326337.m41;v02844/EN.Certificate.RowMoves3\
      26337.m42;v02948/EN.Certificate.RowMoves326337.m42;v02823/EN.Certificate.RowMoves326337.\
      m41;v02962/EN.Certificate.RowMoves326337.m41;v02983/EN.Certificate.RowMoves326337.m41;v0\
      3342/EN.Certificate.RowMoves326337.m43;v03450/EN.Certificate.RowMoves326337.m43;v03400/E\
      N.Certificate.RowMoves326337.m43;v03360/EN.Certificate.RowMoves326337.m45;v03379/EN.Cert\
      ificate.RowMoves326337.m43;v03293/EN.Certificate.RowMoves326337.m43;v03413/EN.Certificat\
      e.RowMoves326337.m46;v03429/EN.Certificate.RowMoves326337.m43;v00280/EN.Certificate.RowM\
      oves326337.m0;v00374/EN.Certificate.RowMoves326337.m0;v00309/EN.Certificate.RowMoves3263\
      37.m1;v00339/EN.Certificate.RowMoves326337.m0"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 056 from column 000. -/
def Row056From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 56) (Row056From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row056From000Witnesses[j.val]?.getD []) (Row056From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 056 from column 000. -/
abbrev Row056From000Claim (j : Fin 116) : Prop := Row056From000Test j = true

theorem Row056From000Tail : ∀ j : Fin 60, Row056From000Claim (indexAfter (n := 116) 56 j) := by
  exact RowCheck326337.sound (fun j : Fin 60 => Row056From000Test (indexAfter (n := 116) 56 j))
    (by checked_rfl)

theorem Row056From000Check : ∀ j : Fin 116, 56 ≤ j.val + 0 → Row056From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 56) Row056From000Tail j hupper


theorem Row056From000OK (j : Fin 116) (hupper : 56 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 56).val] = some F ∧
      decodeFlag root block.flags[(Row056From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row056From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04541 v12290;v02009;v04552 v12307;v0\
    1988;v04546 v12299;v01882;v04506 v12296;v04529 v12311;v06338 v12520;v06345 v12534;v06352 v1252\
    7;v06359 v12533;v06233 v12526;v06275 v12537;v06166 v12339;v06186 v12357;v06172 v12349;v06091 v\
    12346;v06179 v12346;v06122 v12363;v08807 v12591;v08835 v12626;v08828 v12619;v08821 v12612;v086\
    81 v12605;v08814 v12598;v08730 v12630;v06399 v12567;v06378 v12574;v06357 v12529;v06252 v12550;\
    v06392 v12560;v06294 v12540;v09159 v13007;v09152 v13020;v09165 v12911;v09171 v13013;v09116 v12\
    975;v09176 v12917;v09123 v12864;v08868 v12711;v08882 v12718;v08819 v12608;v08693 v12679;v0884\
    7 v12658;v08875 v12698;v08742 v12634;v12104 v13366;v12128 v13379;v12117 v13270;v12110 v13372;v\
    12045 v13334;v12092 v13223;v12122 v13276;v12052 v13179;v01960;v01997;v01978;v01870"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04541/EN.Certificate.RowMoves326337.\
    m518 v12290/EN.Certificate.RowMoves326337.m536;v02009/EN.Certificate.RowMoves326337.m22;v04552\
    /EN.Certificate.RowMoves326337.m518 v12307/EN.Certificate.RowMoves326337.m536;v01988/EN.Certif\
    icate.RowMoves326337.m23;v04546/EN.Certificate.RowMoves326337.m520 v12299/EN.Certificate.RowMo\
    ves326337.m539;v01882/EN.Certificate.RowMoves326337.m22;v04506/EN.Certificate.RowMoves326337.m\
    518 v12296/EN.Certificate.RowMoves326337.m536;v04529/EN.Certificate.RowMoves326337.m519 v12311\
    /EN.Certificate.RowMoves326337.m537;v06338/EN.Certificate.RowMoves326337.m522 v12520/EN.Certif\
    icate.RowMoves326337.m542;v06345/EN.Certificate.RowMoves326337.m522 v12534/EN.Certificate.RowM\
    oves326337.m541;v06352/EN.Certificate.RowMoves326337.m522 v12527/EN.Certificate.RowMoves326337\
    .m541;v06359/EN.Certificate.RowMoves326337.m522 v12533/EN.Certificate.RowMoves326337.m542;v062\
    33/EN.Certificate.RowMoves326337.m522 v12526/EN.Certificate.RowMoves326337.m542;v06275/EN.Cert\
    ificate.RowMoves326337.m522 v12537/EN.Certificate.RowMoves326337.m544;v06166/EN.Certificate.Ro\
    wMoves326337.m523 v12339/EN.Certificate.RowMoves326337.m545;v06186/EN.Certificate.RowMoves3263\
    37.m523 v12357/EN.Certificate.RowMoves326337.m545;v06172/EN.Certificate.RowMoves326337.m524 v1\
    2349/EN.Certificate.RowMoves326337.m547;v06091/EN.Certificate.RowMoves326337.m523 v12346/EN.Ce\
    rtificate.RowMoves326337.m545;v06179/EN.Certificate.RowMoves326337.m523 v12346/EN.Certificate.\
    RowMoves326337.m546;v06122/EN.Certificate.RowMoves326337.m523 v12363/EN.Certificate.RowMoves32\
    6337.m545;v08807/EN.Certificate.RowMoves326337.m525 v12591/EN.Certificate.RowMoves326337.m549;\
    v08835/EN.Certificate.RowMoves326337.m525 v12626/EN.Certificate.RowMoves326337.m549;v08828/EN.\
    Certificate.RowMoves326337.m525 v12619/EN.Certificate.RowMoves326337.m549;v08821/EN.Certificat\
    e.RowMoves326337.m525 v12612/EN.Certificate.RowMoves326337.m549;v08681/EN.Certificate.RowMoves\
    326337.m525 v12605/EN.Certificate.RowMoves326337.m549;v08814/EN.Certificate.RowMoves326337.m52\
    5 v12598/EN.Certificate.RowMoves326337.m549;v08730/EN.Certificate.RowMoves326337.m525 v12630/E\
    N.Certificate.RowMoves326337.m550;v06399/EN.Certificate.RowMoves326337.m526 v12567/EN.Certific\
    ate.RowMoves326337.m553;v06378/EN.Certificate.RowMoves326337.m526 v12574/EN.Certificate.RowMov\
    es326337.m554;v06357/EN.Certificate.RowMoves326337.m526 v12529/EN.Certificate.RowMoves326337.m\
    553;v06252/EN.Certificate.RowMoves326337.m526 v12550/EN.Certificate.RowMoves326337.m553;v06392\
    /EN.Certificate.RowMoves326337.m526 v12560/EN.Certificate.RowMoves326337.m554;v06294/EN.Certif\
    icate.RowMoves326337.m526 v12540/EN.Certificate.RowMoves326337.m551;v09159/EN.Certificate.RowM\
    oves326337.m527 v13007/EN.Certificate.RowMoves326337.m555;v09152/EN.Certificate.RowMoves326337\
    .m527 v13020/EN.Certificate.RowMoves326337.m555;v09165/EN.Certificate.RowMoves326337.m527 v129\
    11/EN.Certificate.RowMoves326337.m555;v09171/EN.Certificate.RowMoves326337.m529 v13013/EN.Cert\
    ificate.RowMoves326337.m556;v09116/EN.Certificate.RowMoves326337.m527 v12975/EN.Certificate.Ro\
    wMoves326337.m555;v09176/EN.Certificate.RowMoves326337.m530 v12917/EN.Certificate.RowMoves3263\
    37.m556;v09123/EN.Certificate.RowMoves326337.m528 v12864/EN.Certificate.RowMoves326337.m555;v0\
    8868/EN.Certificate.RowMoves326337.m531 v12711/EN.Certificate.RowMoves326337.m558;v08882/EN.Ce\
    rtificate.RowMoves326337.m531 v12718/EN.Certificate.RowMoves326337.m558;v08819/EN.Certificate.\
    RowMoves326337.m531 v12608/EN.Certificate.RowMoves326337.m558;v08693/EN.Certificate.RowMoves32\
    6337.m531 v12679/EN.Certificate.RowMoves326337.m558;v08847/EN.Certificate.RowMoves326337.m531 \
    v12658/EN.Certificate.RowMoves326337.m558;v08875/EN.Certificate.RowMoves326337.m531 v12698/EN.\
    Certificate.RowMoves326337.m557;v08742/EN.Certificate.RowMoves326337.m531 v12634/EN.Certificat\
    e.RowMoves326337.m557;v12104/EN.Certificate.RowMoves326337.m532 v13366/EN.Certificate.RowMoves\
    326337.m559;v12128/EN.Certificate.RowMoves326337.m532 v13379/EN.Certificate.RowMoves326337.m55\
    9;v12117/EN.Certificate.RowMoves326337.m532 v13270/EN.Certificate.RowMoves326337.m559;v12110/E\
    N.Certificate.RowMoves326337.m534 v13372/EN.Certificate.RowMoves326337.m560;v12045/EN.Certific\
    ate.RowMoves326337.m532 v13334/EN.Certificate.RowMoves326337.m559;v12092/EN.Certificate.RowMov\
    es326337.m532 v13223/EN.Certificate.RowMoves326337.m559;v12122/EN.Certificate.RowMoves326337.m\
    535 v13276/EN.Certificate.RowMoves326337.m560;v12052/EN.Certificate.RowMoves326337.m533 v13179\
    /EN.Certificate.RowMoves326337.m559;v01960/EN.Certificate.RowMoves326337.m22;v01997/EN.Certifi\
    cate.RowMoves326337.m22;v01978/EN.Certificate.RowMoves326337.m23;v01870/EN.Certificate.RowMove\
    s326337.m22"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 057 from column 000. -/
def Row057From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 57) (Row057From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row057From000Witnesses[j.val]?.getD []) (Row057From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 057 from column 000. -/
abbrev Row057From000Claim (j : Fin 116) : Prop := Row057From000Test j = true

theorem Row057From000Tail : ∀ j : Fin 59, Row057From000Claim (indexAfter (n := 116) 57 j) := by
  exact RowCheck326337.sound (fun j : Fin 59 => Row057From000Test (indexAfter (n := 116) 57 j))
    (by checked_rfl)

theorem Row057From000Check : ∀ j : Fin 116, 57 ≤ j.val + 0 → Row057From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 57) Row057From000Tail j hupper


theorem Row057From000OK (j : Fin 116) (hupper : 57 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 57).val] = some F ∧
      decodeFlag root block.flags[(Row057From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row057From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows056From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 058 starting at column 000. -/
noncomputable def Row058From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00452;v02025;v00369;v02008;v00428;v\
    01898;v01951;v02604;v02735;v02659;v02747;v02687;v02769;v02470;v02497;v02465;v02486;v02481;v025\
    08;v02894;v03067;v03046;v03007;v02991;v02910;v03081;v02742;v02724;v02593;v02679;v02648;v02758;\
    v03204;v03266;v03204;v03201;v03250;v03201;v03250;v03004;v03059;v02886;v02983;v02907;v03038;v03\
    079;v03450;v03512;v03450;v03447;v03496;v03327;v03447;v03496;v00374;v00451;v00368;v00427"

/-- The serialization and relabeling witnesses for row 058 from column 000. -/
noncomputable def Row058From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00452/EN.Certificate.RowMoves3\
      26337.m1;v02025/EN.Certificate.RowMoves326337.m23;v00369/EN.Certificate.RowMoves326337.m\
      1;v02008/EN.Certificate.RowMoves326337.m23;v00428/EN.Certificate.RowMoves326337.m1;v0189\
      8/EN.Certificate.RowMoves326337.m23;v01951/EN.Certificate.RowMoves326337.m23;v02604/EN.C\
      ertificate.RowMoves326337.m24;v02735/EN.Certificate.RowMoves326337.m24;v02659/EN.Certifi\
      cate.RowMoves326337.m24;v02747/EN.Certificate.RowMoves326337.m25;v02687/EN.Certificate.R\
      owMoves326337.m25;v02769/EN.Certificate.RowMoves326337.m24;v02470/EN.Certificate.RowMove\
      s326337.m517;v02497/EN.Certificate.RowMoves326337.m32;v02465/EN.Certificate.RowMoves3263\
      37.m32;v02486/EN.Certificate.RowMoves326337.m29;v02481/EN.Certificate.RowMoves326337.m30\
      \x3bv02508/EN.Certificate.RowMoves326337.m32;v02894/EN.Certificate.RowMoves326337.m33;v0\
      3067/EN.Certificate.RowMoves326337.m33;v03046/EN.Certificate.RowMoves326337.m33;v03007/E\
      N.Certificate.RowMoves326337.m34;v02991/EN.Certificate.RowMoves326337.m33;v02910/EN.Cert\
      ificate.RowMoves326337.m34;v03081/EN.Certificate.RowMoves326337.m34;v02742/EN.Certificat\
      e.RowMoves326337.m35;v02724/EN.Certificate.RowMoves326337.m36;v02593/EN.Certificate.RowM\
      oves326337.m36;v02679/EN.Certificate.RowMoves326337.m35;v02648/EN.Certificate.RowMoves32\
      6337.m36;v02758/EN.Certificate.RowMoves326337.m36;v03204/EN.Certificate.RowMoves326337.m\
      37;v03266/EN.Certificate.RowMoves326337.m39;v03204/EN.Certificate.RowMoves326337.m38;v03\
      201/EN.Certificate.RowMoves326337.m39;v03250/EN.Certificate.RowMoves326337.m39;v03201/EN\
      .Certificate.RowMoves326337.m40;v03250/EN.Certificate.RowMoves326337.m40;v03004/EN.Certi\
      ficate.RowMoves326337.m41;v03059/EN.Certificate.RowMoves326337.m42;v02886/EN.Certificate\
      .RowMoves326337.m42;v02983/EN.Certificate.RowMoves326337.m42;v02907/EN.Certificate.RowMo\
      ves326337.m41;v03038/EN.Certificate.RowMoves326337.m42;v03079/EN.Certificate.RowMoves326\
      337.m42;v03450/EN.Certificate.RowMoves326337.m43;v03512/EN.Certificate.RowMoves326337.m4\
      5;v03450/EN.Certificate.RowMoves326337.m44;v03447/EN.Certificate.RowMoves326337.m45;v034\
      96/EN.Certificate.RowMoves326337.m45;v03327/EN.Certificate.RowMoves326337.m45;v03447/EN.\
      Certificate.RowMoves326337.m46;v03496/EN.Certificate.RowMoves326337.m46;v00374/EN.Certif\
      icate.RowMoves326337.m0;v00451/EN.Certificate.RowMoves326337.m1;v00368/EN.Certificate.Ro\
      wMoves326337.m1;v00427/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 058. -/
noncomputable def Row058From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 058 from column 000. -/
def Row058From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 58) (Row058From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row058From000Witnesses[j.val]?.getD []) (Row058From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 058 from column 000. -/
abbrev Row058From000Claim (j : Fin 116) : Prop := Row058From000Test j = true

theorem Row058From000Tail : ∀ j : Fin 58, Row058From000Claim (indexAfter (n := 116) 58 j) := by
  exact RowCheck326337.sound (fun j : Fin 58 => Row058From000Test (indexAfter (n := 116) 58 j))
    (by checked_rfl)

theorem Row058From000Check : ∀ j : Fin 116, 58 ≤ j.val + 0 → Row058From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 58) Row058From000Tail j hupper


theorem Row058From000OK (j : Fin 116) (hupper : 58 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 58).val] = some F ∧
      decodeFlag root block.flags[(Row058From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row058From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row058From000Check j hupper)



/-- The pattern keys and flag relabelings for row 059 starting at column 000. -/
noncomputable def Row059From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04557 v12328;v02008;v04551 v1\
      2304;v01898;v04511 v12323;v04535 v12315;v06345 v12534;v06366 v12572;v06373 v12555;v0638\
      0 v12577;v06240 v12564;v06282 v12542;v06186 v12357;v06204 v12408;v06185 v12354;v06103 v1\
      2384;v06198 v12384;v06134 v12413;v08835 v12626;v08905 v12740;v08898 v12706;v08884 v12722\
      \x3bv08709 v12694;v08863 v12669;v08758 v12642;v06378 v12574;v06364 v12567;v06343 v12529;\
      v06238 v12560;v06371 v12550;v06280 v12540;v09152 v13020;v09145 v13026;v09152 v12925;v091\
      51 v13019;v09109 v12981;v09151 v12924;v09109 v12870;v08882 v12718;v08903 v12736;v08833 v\
      12622;v08707 v12690;v08861 v12665;v08896 v12705;v08756 v12641;v12128 v13379;v12134 v1338\
      5;v12128 v13284;v12127 v13378;v12058 v13340;v12098 v13229;v12127 v13283;v12058 v13185;v0\
      1997;v02015;v01994;v01888"

/-- The serialization and relabeling witnesses for row 059 from column 000. -/
noncomputable def Row059From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04557/EN.Certificate.RowMoves\
      326337.m520 v12328/EN.Certificate.RowMoves326337.m539;v02008/EN.Certificate.RowMoves3263\
      37.m23;v04551/EN.Certificate.RowMoves326337.m520 v12304/EN.Certificate.RowMoves326337.m5\
      39;v01898/EN.Certificate.RowMoves326337.m23;v04511/EN.Certificate.RowMoves326337.m520 v1\
      2323/EN.Certificate.RowMoves326337.m539;v04535/EN.Certificate.RowMoves326337.m521 v12315\
      /EN.Certificate.RowMoves326337.m538;v06345/EN.Certificate.RowMoves326337.m522 v12534/EN.\
      Certificate.RowMoves326337.m541;v06366/EN.Certificate.RowMoves326337.m522 v12572/EN.Cert\
      ificate.RowMoves326337.m541;v06373/EN.Certificate.RowMoves326337.m522 v12555/EN.Certific\
      ate.RowMoves326337.m541;v06380/EN.Certificate.RowMoves326337.m522 v12577/EN.Certificate.\
      RowMoves326337.m542;v06240/EN.Certificate.RowMoves326337.m522 v12564/EN.Certificate.RowM\
      oves326337.m542;v06282/EN.Certificate.RowMoves326337.m522 v12542/EN.Certificate.RowMoves\
      326337.m543;v06186/EN.Certificate.RowMoves326337.m523 v12357/EN.Certificate.RowMoves3263\
      37.m545;v06204/EN.Certificate.RowMoves326337.m524 v12408/EN.Certificate.RowMoves326337.m\
      547;v06185/EN.Certificate.RowMoves326337.m524 v12354/EN.Certificate.RowMoves326337.m547;\
      v06103/EN.Certificate.RowMoves326337.m524 v12384/EN.Certificate.RowMoves326337.m547;v061\
      98/EN.Certificate.RowMoves326337.m524 v12384/EN.Certificate.RowMoves326337.m548;v06134/E\
      N.Certificate.RowMoves326337.m524 v12413/EN.Certificate.RowMoves326337.m547;v08835/EN.Ce\
      rtificate.RowMoves326337.m525 v12626/EN.Certificate.RowMoves326337.m549;v08905/EN.Certif\
      icate.RowMoves326337.m525 v12740/EN.Certificate.RowMoves326337.m549;v08898/EN.Certificat\
      e.RowMoves326337.m525 v12706/EN.Certificate.RowMoves326337.m550;v08884/EN.Certificate.Ro\
      wMoves326337.m525 v12722/EN.Certificate.RowMoves326337.m549;v08709/EN.Certificate.RowMov\
      es326337.m525 v12694/EN.Certificate.RowMoves326337.m549;v08863/EN.Certificate.RowMoves32\
      6337.m525 v12669/EN.Certificate.RowMoves326337.m549;v08758/EN.Certificate.RowMoves326337\
      .m525 v12642/EN.Certificate.RowMoves326337.m550;v06378/EN.Certificate.RowMoves326337.m52\
      6 v12574/EN.Certificate.RowMoves326337.m554;v06364/EN.Certificate.RowMoves326337.m526 v1\
      2567/EN.Certificate.RowMoves326337.m554;v06343/EN.Certificate.RowMoves326337.m526 v12529\
      /EN.Certificate.RowMoves326337.m554;v06238/EN.Certificate.RowMoves326337.m526 v12560/EN.\
      Certificate.RowMoves326337.m553;v06371/EN.Certificate.RowMoves326337.m526 v12550/EN.Cert\
      ificate.RowMoves326337.m554;v06280/EN.Certificate.RowMoves326337.m526 v12540/EN.Certific\
      ate.RowMoves326337.m552;v09152/EN.Certificate.RowMoves326337.m527 v13020/EN.Certificate.\
      RowMoves326337.m555;v09145/EN.Certificate.RowMoves326337.m529 v13026/EN.Certificate.RowM\
      oves326337.m556;v09152/EN.Certificate.RowMoves326337.m528 v12925/EN.Certificate.RowMoves\
      326337.m555;v09151/EN.Certificate.RowMoves326337.m529 v13019/EN.Certificate.RowMoves3263\
      37.m556;v09109/EN.Certificate.RowMoves326337.m529 v12981/EN.Certificate.RowMoves326337.m\
      556;v09151/EN.Certificate.RowMoves326337.m530 v12924/EN.Certificate.RowMoves326337.m556;\
      v09109/EN.Certificate.RowMoves326337.m530 v12870/EN.Certificate.RowMoves326337.m556;v088\
      82/EN.Certificate.RowMoves326337.m531 v12718/EN.Certificate.RowMoves326337.m558;v08903/E\
      N.Certificate.RowMoves326337.m531 v12736/EN.Certificate.RowMoves326337.m558;v08833/EN.Ce\
      rtificate.RowMoves326337.m531 v12622/EN.Certificate.RowMoves326337.m558;v08707/EN.Certif\
      icate.RowMoves326337.m531 v12690/EN.Certificate.RowMoves326337.m558;v08861/EN.Certificat\
      e.RowMoves326337.m531 v12665/EN.Certificate.RowMoves326337.m558;v08896/EN.Certificate.Ro\
      wMoves326337.m531 v12705/EN.Certificate.RowMoves326337.m557;v08756/EN.Certificate.RowMov\
      es326337.m531 v12641/EN.Certificate.RowMoves326337.m557;v12128/EN.Certificate.RowMoves32\
      6337.m532 v13379/EN.Certificate.RowMoves326337.m559;v12134/EN.Certificate.RowMoves326337\
      .m534 v13385/EN.Certificate.RowMoves326337.m560;v12128/EN.Certificate.RowMoves326337.m53\
      3 v13284/EN.Certificate.RowMoves326337.m559;v12127/EN.Certificate.RowMoves326337.m534 v1\
      3378/EN.Certificate.RowMoves326337.m560;v12058/EN.Certificate.RowMoves326337.m534 v13340\
      /EN.Certificate.RowMoves326337.m560;v12098/EN.Certificate.RowMoves326337.m534 v13229/EN.\
      Certificate.RowMoves326337.m560;v12127/EN.Certificate.RowMoves326337.m535 v13283/EN.Cert\
      ificate.RowMoves326337.m560;v12058/EN.Certificate.RowMoves326337.m535 v13185/EN.Certific\
      ate.RowMoves326337.m560;v01997/EN.Certificate.RowMoves326337.m22;v02015/EN.Certificate.R\
      owMoves326337.m23;v01994/EN.Certificate.RowMoves326337.m23;v01888/EN.Certificate.RowMove\
      s326337.m23"

/-- The block column at an offset from column 000 in row 059. -/
noncomputable def Row059From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 059 from column 000. -/
def Row059From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 59) (Row059From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row059From000Witnesses[j.val]?.getD []) (Row059From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 059 from column 000. -/
abbrev Row059From000Claim (j : Fin 116) : Prop := Row059From000Test j = true

theorem Row059From000Tail : ∀ j : Fin 57, Row059From000Claim (indexAfter (n := 116) 59 j) := by
  exact RowCheck326337.sound (fun j : Fin 57 => Row059From000Test (indexAfter (n := 116) 59 j))
    (by checked_rfl)

theorem Row059From000Check : ∀ j : Fin 116, 59 ≤ j.val + 0 → Row059From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 59) Row059From000Tail j hupper


theorem Row059From000OK (j : Fin 116) (hupper : 59 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 59).val] = some F ∧
      decodeFlag root block.flags[(Row059From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row059From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row059From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows056From000
end
end
end

/- ENReplay.Batches.GluingBlock327.B0005 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows056From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 060 starting at column 000. -/
noncomputable def Row060From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00275;v01971;v00334;v01881;v\
      01934;v02598;v02747;v02693;v02729;v02653;v02763;v02453;v02465;v02424;v02441;v02439;v0248\
      1;v02852;v03007;v02965;v02931;v02950;v02826;v02986;v02590;v02593;v02556;v02569;v02572;v0\
      2611;v03114;v03201;v03167;v03093;v03130;v03151;v03180;v02844;v02886;v02789;v02823;v02809\
      \x3bv02865;v02907;v03360;v03447;v03413;v03339;v03376;v03290;v03397;v03426;v00309;v00368;\
      v00274;v00333"

/-- The serialization and relabeling witnesses for row 060 from column 000. -/
noncomputable def Row060From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00275/EN.Certificate.RowMove\
      s326337.m1;v01971/EN.Certificate.RowMoves326337.m23;v00334/EN.Certificate.RowMoves326337\
      .m1;v01881/EN.Certificate.RowMoves326337.m23;v01934/EN.Certificate.RowMoves326337.m23;v0\
      2598/EN.Certificate.RowMoves326337.m25;v02747/EN.Certificate.RowMoves326337.m25;v02693/E\
      N.Certificate.RowMoves326337.m24;v02729/EN.Certificate.RowMoves326337.m25;v02653/EN.Cert\
      ificate.RowMoves326337.m25;v02763/EN.Certificate.RowMoves326337.m25;v02453/EN.Certificat\
      e.RowMoves326337.m32;v02465/EN.Certificate.RowMoves326337.m32;v02424/EN.Certificate.RowM\
      oves326337.m32;v02441/EN.Certificate.RowMoves326337.m31;v02439/EN.Certificate.RowMoves32\
      6337.m32;v02481/EN.Certificate.RowMoves326337.m32;v02852/EN.Certificate.RowMoves326337.m\
      33;v03007/EN.Certificate.RowMoves326337.m34;v02965/EN.Certificate.RowMoves326337.m34;v02\
      931/EN.Certificate.RowMoves326337.m34;v02950/EN.Certificate.RowMoves326337.m34;v02826/EN\
      .Certificate.RowMoves326337.m34;v02986/EN.Certificate.RowMoves326337.m34;v02590/EN.Certi\
      ficate.RowMoves326337.m35;v02593/EN.Certificate.RowMoves326337.m36;v02556/EN.Certificate\
      .RowMoves326337.m35;v02569/EN.Certificate.RowMoves326337.m35;v02572/EN.Certificate.RowMo\
      ves326337.m36;v02611/EN.Certificate.RowMoves326337.m35;v03114/EN.Certificate.RowMoves326\
      337.m39;v03201/EN.Certificate.RowMoves326337.m39;v03167/EN.Certificate.RowMoves326337.m3\
      9;v03093/EN.Certificate.RowMoves326337.m39;v03130/EN.Certificate.RowMoves326337.m39;v031\
      51/EN.Certificate.RowMoves326337.m39;v03180/EN.Certificate.RowMoves326337.m39;v02844/EN.\
      Certificate.RowMoves326337.m42;v02886/EN.Certificate.RowMoves326337.m42;v02789/EN.Certif\
      icate.RowMoves326337.m42;v02823/EN.Certificate.RowMoves326337.m42;v02809/EN.Certificate.\
      RowMoves326337.m42;v02865/EN.Certificate.RowMoves326337.m42;v02907/EN.Certificate.RowMov\
      es326337.m42;v03360/EN.Certificate.RowMoves326337.m45;v03447/EN.Certificate.RowMoves3263\
      37.m45;v03413/EN.Certificate.RowMoves326337.m45;v03339/EN.Certificate.RowMoves326337.m45\
      \x3bv03376/EN.Certificate.RowMoves326337.m45;v03290/EN.Certificate.RowMoves326337.m45;v0\
      3397/EN.Certificate.RowMoves326337.m45;v03426/EN.Certificate.RowMoves326337.m45;v00309/E\
      N.Certificate.RowMoves326337.m1;v00368/EN.Certificate.RowMoves326337.m1;v00274/EN.Certif\
      icate.RowMoves326337.m1;v00333/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 060. -/
noncomputable def Row060From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 060 from column 000. -/
def Row060From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 60) (Row060From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row060From000Witnesses[j.val]?.getD []) (Row060From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 060 from column 000. -/
abbrev Row060From000Claim (j : Fin 116) : Prop := Row060From000Test j = true

theorem Row060From000Tail : ∀ j : Fin 56, Row060From000Claim (indexAfter (n := 116) 60 j) := by
  exact RowCheck326337.sound (fun j : Fin 56 => Row060From000Test (indexAfter (n := 116) 60 j))
    (by checked_rfl)

theorem Row060From000Check : ∀ j : Fin 116, 60 ≤ j.val + 0 → Row060From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 60) Row060From000Tail j hupper


theorem Row060From000OK (j : Fin 116) (hupper : 60 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 60).val] = some F ∧
      decodeFlag root block.flags[(Row060From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row060From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row060From000Check j hupper)



/-- The pattern keys and flag relabelings for row 061 starting at column 000. -/
noncomputable def Row061From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04540 v12287;v01881;v04505 v1229\
    3;v04528 v12310;v06359 v12533;v06380 v12577;v06394 v12565;v06401 v12571;v06254 v12554;v06296 v\
    12541;v06172 v12349;v06185 v12354;v06165 v12336;v06090 v12342;v06178 v12342;v06121 v12360;v088\
    21 v12612;v08884 v12722;v08877 v12699;v08870 v12715;v08695 v12683;v08849 v12662;v08744 v12635;\
    v06357 v12529;v06343 v12529;v06336 v12517;v06231 v12522;v06350 v12522;v06273 v12536;v09171 v13\
    013;v09151 v13019;v09176 v12918;v09158 v13006;v09115 v12974;v09164 v12910;v09122 v12863;v0881\
    9 v12608;v08833 v12622;v08805 v12587;v08679 v12601;v08812 v12594;v08826 v12615;v08728 v12629;v\
    12110 v13372;v12127 v13378;v12122 v13277;v12103 v13365;v12044 v13333;v12091 v13222;v12116 v132\
    69;v12051 v13178;v01978;v01994;v01957;v01867"

/-- The serialization and relabeling witnesses for row 061 from column 000. -/
noncomputable def Row061From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04540/EN.Certificate.RowMoves326\
    337.m520 v12287/EN.Certificate.RowMoves326337.m539;v01881/EN.Certificate.RowMoves326337.m23;v0\
    4505/EN.Certificate.RowMoves326337.m520 v12293/EN.Certificate.RowMoves326337.m539;v04528/EN.Ce\
    rtificate.RowMoves326337.m521 v12310/EN.Certificate.RowMoves326337.m540;v06359/EN.Certificate.\
    RowMoves326337.m522 v12533/EN.Certificate.RowMoves326337.m542;v06380/EN.Certificate.RowMoves32\
    6337.m522 v12577/EN.Certificate.RowMoves326337.m542;v06394/EN.Certificate.RowMoves326337.m522 \
    v12565/EN.Certificate.RowMoves326337.m541;v06401/EN.Certificate.RowMoves326337.m522 v12571/EN.\
    Certificate.RowMoves326337.m542;v06254/EN.Certificate.RowMoves326337.m522 v12554/EN.Certificat\
    e.RowMoves326337.m542;v06296/EN.Certificate.RowMoves326337.m522 v12541/EN.Certificate.RowMoves\
    326337.m544;v06172/EN.Certificate.RowMoves326337.m524 v12349/EN.Certificate.RowMoves326337.m54\
    7;v06185/EN.Certificate.RowMoves326337.m524 v12354/EN.Certificate.RowMoves326337.m547;v06165/E\
    N.Certificate.RowMoves326337.m524 v12336/EN.Certificate.RowMoves326337.m547;v06090/EN.Certific\
    ate.RowMoves326337.m524 v12342/EN.Certificate.RowMoves326337.m547;v06178/EN.Certificate.RowMov\
    es326337.m524 v12342/EN.Certificate.RowMoves326337.m548;v06121/EN.Certificate.RowMoves326337.m\
    524 v12360/EN.Certificate.RowMoves326337.m547;v08821/EN.Certificate.RowMoves326337.m525 v12612\
    /EN.Certificate.RowMoves326337.m549;v08884/EN.Certificate.RowMoves326337.m525 v12722/EN.Certif\
    icate.RowMoves326337.m549;v08877/EN.Certificate.RowMoves326337.m525 v12699/EN.Certificate.RowM\
    oves326337.m550;v08870/EN.Certificate.RowMoves326337.m525 v12715/EN.Certificate.RowMoves326337\
    .m549;v08695/EN.Certificate.RowMoves326337.m525 v12683/EN.Certificate.RowMoves326337.m549;v088\
    49/EN.Certificate.RowMoves326337.m525 v12662/EN.Certificate.RowMoves326337.m549;v08744/EN.Cert\
    ificate.RowMoves326337.m525 v12635/EN.Certificate.RowMoves326337.m550;v06357/EN.Certificate.Ro\
    wMoves326337.m526 v12529/EN.Certificate.RowMoves326337.m553;v06343/EN.Certificate.RowMoves3263\
    37.m526 v12529/EN.Certificate.RowMoves326337.m554;v06336/EN.Certificate.RowMoves326337.m526 v1\
    2517/EN.Certificate.RowMoves326337.m554;v06231/EN.Certificate.RowMoves326337.m526 v12522/EN.Ce\
    rtificate.RowMoves326337.m553;v06350/EN.Certificate.RowMoves326337.m526 v12522/EN.Certificate.\
    RowMoves326337.m554;v06273/EN.Certificate.RowMoves326337.m526 v12536/EN.Certificate.RowMoves32\
    6337.m554;v09171/EN.Certificate.RowMoves326337.m529 v13013/EN.Certificate.RowMoves326337.m556;\
    v09151/EN.Certificate.RowMoves326337.m529 v13019/EN.Certificate.RowMoves326337.m556;v09176/EN.\
    Certificate.RowMoves326337.m529 v12918/EN.Certificate.RowMoves326337.m555;v09158/EN.Certificat\
    e.RowMoves326337.m529 v13006/EN.Certificate.RowMoves326337.m556;v09115/EN.Certificate.RowMoves\
    326337.m529 v12974/EN.Certificate.RowMoves326337.m556;v09164/EN.Certificate.RowMoves326337.m52\
    9 v12910/EN.Certificate.RowMoves326337.m556;v09122/EN.Certificate.RowMoves326337.m530 v12863/E\
    N.Certificate.RowMoves326337.m556;v08819/EN.Certificate.RowMoves326337.m531 v12608/EN.Certific\
    ate.RowMoves326337.m558;v08833/EN.Certificate.RowMoves326337.m531 v12622/EN.Certificate.RowMov\
    es326337.m558;v08805/EN.Certificate.RowMoves326337.m531 v12587/EN.Certificate.RowMoves326337.m\
    558;v08679/EN.Certificate.RowMoves326337.m531 v12601/EN.Certificate.RowMoves326337.m558;v08812\
    /EN.Certificate.RowMoves326337.m531 v12594/EN.Certificate.RowMoves326337.m558;v08826/EN.Certif\
    icate.RowMoves326337.m531 v12615/EN.Certificate.RowMoves326337.m558;v08728/EN.Certificate.RowM\
    oves326337.m531 v12629/EN.Certificate.RowMoves326337.m558;v12110/EN.Certificate.RowMoves326337\
    .m534 v13372/EN.Certificate.RowMoves326337.m560;v12127/EN.Certificate.RowMoves326337.m534 v133\
    78/EN.Certificate.RowMoves326337.m560;v12122/EN.Certificate.RowMoves326337.m534 v13277/EN.Cert\
    ificate.RowMoves326337.m559;v12103/EN.Certificate.RowMoves326337.m534 v13365/EN.Certificate.Ro\
    wMoves326337.m560;v12044/EN.Certificate.RowMoves326337.m534 v13333/EN.Certificate.RowMoves3263\
    37.m560;v12091/EN.Certificate.RowMoves326337.m534 v13222/EN.Certificate.RowMoves326337.m560;v1\
    2116/EN.Certificate.RowMoves326337.m534 v13269/EN.Certificate.RowMoves326337.m560;v12051/EN.Ce\
    rtificate.RowMoves326337.m535 v13178/EN.Certificate.RowMoves326337.m560;v01978/EN.Certificate.\
    RowMoves326337.m23;v01994/EN.Certificate.RowMoves326337.m23;v01957/EN.Certificate.RowMoves3263\
    37.m23;v01867/EN.Certificate.RowMoves326337.m23"

/-- The block column at an offset from column 000 in row 061. -/
noncomputable def Row061From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 061 from column 000. -/
def Row061From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 61) (Row061From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row061From000Witnesses[j.val]?.getD []) (Row061From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 061 from column 000. -/
abbrev Row061From000Claim (j : Fin 116) : Prop := Row061From000Test j = true

theorem Row061From000Tail : ∀ j : Fin 55, Row061From000Claim (indexAfter (n := 116) 61 j) := by
  exact RowCheck326337.sound (fun j : Fin 55 => Row061From000Test (indexAfter (n := 116) 61 j))
    (by checked_rfl)

theorem Row061From000Check : ∀ j : Fin 116, 61 ≤ j.val + 0 → Row061From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 61) Row061From000Tail j hupper


theorem Row061From000OK (j : Fin 116) (hupper : 61 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 61).val] = some F ∧
      decodeFlag root block.flags[(Row061From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row061From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row061From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows056From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 062 starting at column 000. -/
noncomputable def Row062From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00404;v01845;v01861;v02577\
      \x3bv02687;v02671;v02653;v02632;v02708;v02444;v02486;v02441;v02429;v02453;v02470;v02831;\
      v02991;v02970;v02950;v02936;v02847;v03012;v02645;v02679;v02569;v02624;v02666;v02700;v031\
      33;v03250;v03183;v03130;v03222;v03180;v03238;v02948;v02983;v02823;v02928;v02844;v02962;v\
      03004;v03379;v03496;v03429;v03376;v03468;v03311;v03426;v03484;v00339;v00427;v00333;v0040\
      3"

/-- The serialization and relabeling witnesses for row 062 from column 000. -/
noncomputable def Row062From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00404/EN.Certificate.RowMo\
      ves326337.m1;v01845/EN.Certificate.RowMoves326337.m23;v01861/EN.Certificate.RowMoves3263\
      37.m23;v02577/EN.Certificate.RowMoves326337.m25;v02687/EN.Certificate.RowMoves326337.m25\
      \x3bv02671/EN.Certificate.RowMoves326337.m25;v02653/EN.Certificate.RowMoves326337.m25;v0\
      2632/EN.Certificate.RowMoves326337.m25;v02708/EN.Certificate.RowMoves326337.m25;v02444/E\
      N.Certificate.RowMoves326337.m27;v02486/EN.Certificate.RowMoves326337.m29;v02441/EN.Cert\
      ificate.RowMoves326337.m31;v02429/EN.Certificate.RowMoves326337.m29;v02453/EN.Certificat\
      e.RowMoves326337.m30;v02470/EN.Certificate.RowMoves326337.m29;v02831/EN.Certificate.RowM\
      oves326337.m33;v02991/EN.Certificate.RowMoves326337.m33;v02970/EN.Certificate.RowMoves32\
      6337.m33;v02950/EN.Certificate.RowMoves326337.m34;v02936/EN.Certificate.RowMoves326337.m\
      33;v02847/EN.Certificate.RowMoves326337.m34;v03012/EN.Certificate.RowMoves326337.m33;v02\
      645/EN.Certificate.RowMoves326337.m35;v02679/EN.Certificate.RowMoves326337.m35;v02569/EN\
      .Certificate.RowMoves326337.m35;v02624/EN.Certificate.RowMoves326337.m35;v02666/EN.Certi\
      ficate.RowMoves326337.m35;v02700/EN.Certificate.RowMoves326337.m35;v03133/EN.Certificate\
      .RowMoves326337.m37;v03250/EN.Certificate.RowMoves326337.m39;v03183/EN.Certificate.RowMo\
      ves326337.m38;v03130/EN.Certificate.RowMoves326337.m39;v03222/EN.Certificate.RowMoves326\
      337.m39;v03180/EN.Certificate.RowMoves326337.m40;v03238/EN.Certificate.RowMoves326337.m3\
      9;v02948/EN.Certificate.RowMoves326337.m42;v02983/EN.Certificate.RowMoves326337.m42;v028\
      23/EN.Certificate.RowMoves326337.m42;v02928/EN.Certificate.RowMoves326337.m42;v02844/EN.\
      Certificate.RowMoves326337.m41;v02962/EN.Certificate.RowMoves326337.m42;v03004/EN.Certif\
      icate.RowMoves326337.m42;v03379/EN.Certificate.RowMoves326337.m43;v03496/EN.Certificate.\
      RowMoves326337.m45;v03429/EN.Certificate.RowMoves326337.m44;v03376/EN.Certificate.RowMov\
      es326337.m45;v03468/EN.Certificate.RowMoves326337.m45;v03311/EN.Certificate.RowMoves3263\
      37.m45;v03426/EN.Certificate.RowMoves326337.m46;v03484/EN.Certificate.RowMoves326337.m45\
      \x3bv00339/EN.Certificate.RowMoves326337.m0;v00427/EN.Certificate.RowMoves326337.m1;v003\
      33/EN.Certificate.RowMoves326337.m1;v00403/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 062. -/
noncomputable def Row062From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 062 from column 000. -/
def Row062From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 62) (Row062From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row062From000Witnesses[j.val]?.getD []) (Row062From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 062 from column 000. -/
abbrev Row062From000Claim (j : Fin 116) : Prop := Row062From000Test j = true

theorem Row062From000Tail : ∀ j : Fin 54, Row062From000Claim (indexAfter (n := 116) 62 j) := by
  exact RowCheck326337.sound (fun j : Fin 54 => Row062From000Test (indexAfter (n := 116) 62 j))
    (by checked_rfl)

theorem Row062From000Check : ∀ j : Fin 116, 62 ≤ j.val + 0 → Row062From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 62) Row062From000Tail j hupper


theorem Row062From000OK (j : Fin 116) (hupper : 62 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 62).val] = some F ∧
      decodeFlag root block.flags[(Row062From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row062From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row062From000Check j hupper)



/-- The pattern keys and flag relabelings for row 063 starting at column 000. -/
noncomputable def Row063From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04494 v12320;v04500 v1229\
      4;v06233 v12526;v06240 v12564;v06247 v12558;v06254 v12554;v06212 v12548;v06219 v12525;v0\
      6091 v12346;v06103 v12384;v06090 v12342;v06072 v12373;v06097 v12379;v06078 v12390;v0868\
      1 v12605;v08709 v12694;v08702 v12687;v08695 v12683;v08660 v12676;v08688 v12655;v08667 v1\
      2617;v06252 v12550;v06238 v12560;v06231 v12522;v06210 v12546;v06245 v12557;v06217 v12523\
      \x3bv09116 v12975;v09109 v12981;v09123 v12897;v09115 v12974;v09092 v12962;v09122 v12896;\
      v09097 v12851;v08693 v12679;v08707 v12690;v08679 v12601;v08658 v12672;v08686 v12651;v087\
      00 v12686;v08665 v12616;v12045 v13334;v12058 v13340;v12052 v13256;v12044 v13333;v12021 v\
      13321;v12038 v13210;v12051 v13255;v12027 v13166;v01870;v01888;v01867;v01835"

/-- The serialization and relabeling witnesses for row 063 from column 000. -/
noncomputable def Row063From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04494/EN.Certificate.RowMoves3\
    26337.m520 v12320/EN.Certificate.RowMoves326337.m539;v04500/EN.Certificate.RowMoves326337.m52\
    1 v12294/EN.Certificate.RowMoves326337.m538;v06233/EN.Certificate.RowMoves326337.m522 v12526/E\
    N.Certificate.RowMoves326337.m542;v06240/EN.Certificate.RowMoves326337.m522 v12564/EN.Certific\
    ate.RowMoves326337.m542;v06247/EN.Certificate.RowMoves326337.m522 v12558/EN.Certificate.RowMov\
    es326337.m544;v06254/EN.Certificate.RowMoves326337.m522 v12554/EN.Certificate.RowMoves326337.m\
    542;v06212/EN.Certificate.RowMoves326337.m522 v12548/EN.Certificate.RowMoves326337.m543;v06219\
    /EN.Certificate.RowMoves326337.m522 v12525/EN.Certificate.RowMoves326337.m543;v06091/EN.Certif\
    icate.RowMoves326337.m523 v12346/EN.Certificate.RowMoves326337.m545;v06103/EN.Certificate.RowM\
    oves326337.m524 v12384/EN.Certificate.RowMoves326337.m547;v06090/EN.Certificate.RowMoves326337\
    .m524 v12342/EN.Certificate.RowMoves326337.m547;v06072/EN.Certificate.RowMoves326337.m524 v123\
    73/EN.Certificate.RowMoves326337.m547;v06097/EN.Certificate.RowMoves326337.m524 v12379/EN.Cert\
    ificate.RowMoves326337.m547;v06078/EN.Certificate.RowMoves326337.m524 v12390/EN.Certificate.Ro\
    wMoves326337.m547;v08681/EN.Certificate.RowMoves326337.m525 v12605/EN.Certificate.RowMoves3263\
    37.m549;v08709/EN.Certificate.RowMoves326337.m525 v12694/EN.Certificate.RowMoves326337.m549;v0\
    8702/EN.Certificate.RowMoves326337.m525 v12687/EN.Certificate.RowMoves326337.m550;v08695/EN.Ce\
    rtificate.RowMoves326337.m525 v12683/EN.Certificate.RowMoves326337.m549;v08660/EN.Certificate.\
    RowMoves326337.m525 v12676/EN.Certificate.RowMoves326337.m549;v08688/EN.Certificate.RowMoves32\
    6337.m525 v12655/EN.Certificate.RowMoves326337.m549;v08667/EN.Certificate.RowMoves326337.m525 \
    v12617/EN.Certificate.RowMoves326337.m550;v06252/EN.Certificate.RowMoves326337.m526 v12550/EN.\
    Certificate.RowMoves326337.m553;v06238/EN.Certificate.RowMoves326337.m526 v12560/EN.Certificat\
    e.RowMoves326337.m553;v06231/EN.Certificate.RowMoves326337.m526 v12522/EN.Certificate.RowMoves\
    326337.m553;v06210/EN.Certificate.RowMoves326337.m526 v12546/EN.Certificate.RowMoves326337.m55\
    3;v06245/EN.Certificate.RowMoves326337.m526 v12557/EN.Certificate.RowMoves326337.m554;v06217/E\
    N.Certificate.RowMoves326337.m526 v12523/EN.Certificate.RowMoves326337.m552;v09116/EN.Certific\
    ate.RowMoves326337.m527 v12975/EN.Certificate.RowMoves326337.m555;v09109/EN.Certificate.RowMov\
    es326337.m529 v12981/EN.Certificate.RowMoves326337.m556;v09123/EN.Certificate.RowMoves326337.m\
    527 v12897/EN.Certificate.RowMoves326337.m555;v09115/EN.Certificate.RowMoves326337.m529 v12974\
    /EN.Certificate.RowMoves326337.m556;v09092/EN.Certificate.RowMoves326337.m529 v12962/EN.Certif\
    icate.RowMoves326337.m556;v09122/EN.Certificate.RowMoves326337.m529 v12896/EN.Certificate.RowM\
    oves326337.m556;v09097/EN.Certificate.RowMoves326337.m529 v12851/EN.Certificate.RowMoves326337\
    .m556;v08693/EN.Certificate.RowMoves326337.m531 v12679/EN.Certificate.RowMoves326337.m558;v087\
    07/EN.Certificate.RowMoves326337.m531 v12690/EN.Certificate.RowMoves326337.m558;v08679/EN.Cert\
    ificate.RowMoves326337.m531 v12601/EN.Certificate.RowMoves326337.m558;v08658/EN.Certificate.Ro\
    wMoves326337.m531 v12672/EN.Certificate.RowMoves326337.m558;v08686/EN.Certificate.RowMoves3263\
    37.m531 v12651/EN.Certificate.RowMoves326337.m558;v08700/EN.Certificate.RowMoves326337.m531 v1\
    2686/EN.Certificate.RowMoves326337.m558;v08665/EN.Certificate.RowMoves326337.m531 v12616/EN.Ce\
    rtificate.RowMoves326337.m557;v12045/EN.Certificate.RowMoves326337.m532 v13334/EN.Certificate.\
    RowMoves326337.m559;v12058/EN.Certificate.RowMoves326337.m534 v13340/EN.Certificate.RowMoves32\
    6337.m560;v12052/EN.Certificate.RowMoves326337.m532 v13256/EN.Certificate.RowMoves326337.m559;\
    v12044/EN.Certificate.RowMoves326337.m534 v13333/EN.Certificate.RowMoves326337.m560;v12021/EN.\
    Certificate.RowMoves326337.m534 v13321/EN.Certificate.RowMoves326337.m560;v12038/EN.Certificat\
    e.RowMoves326337.m534 v13210/EN.Certificate.RowMoves326337.m560;v12051/EN.Certificate.RowMoves\
    326337.m534 v13255/EN.Certificate.RowMoves326337.m560;v12027/EN.Certificate.RowMoves326337.m53\
    4 v13166/EN.Certificate.RowMoves326337.m560;v01870/EN.Certificate.RowMoves326337.m22;v01888/EN\
    .Certificate.RowMoves326337.m23;v01867/EN.Certificate.RowMoves326337.m23;v01835/EN.Certificate\
    .RowMoves326337.m23"

/-- The block column at an offset from column 000 in row 063. -/
noncomputable def Row063From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 063 from column 000. -/
def Row063From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 63) (Row063From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row063From000Witnesses[j.val]?.getD []) (Row063From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 063 from column 000. -/
abbrev Row063From000Claim (j : Fin 116) : Prop := Row063From000Test j = true

theorem Row063From000Tail : ∀ j : Fin 53, Row063From000Claim (indexAfter (n := 116) 63 j) := by
  exact RowCheck326337.sound (fun j : Fin 53 => Row063From000Test (indexAfter (n := 116) 63 j))
    (by checked_rfl)

theorem Row063From000Check : ∀ j : Fin 116, 63 ≤ j.val + 0 → Row063From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 63) Row063From000Tail j hupper


theorem Row063From000OK (j : Fin 116) (hupper : 63 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 63).val] = some F ∧
      decodeFlag root block.flags[(Row063From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row063From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row063From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows064From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 064 starting at column 000. -/
noncomputable def Row064From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04522 v12300;v06310 v12544;v0\
    6317 v12581;v06324 v12562;v06331 v12585;v06226 v12553;v06268 v12532;v06147 v12370;v06159 v1241\
    8;v06146 v12366;v06084 v12396;v06153 v12402;v06115 v12429;v08772 v12644;v08800 v12744;v08793 v\
    12692;v08786 v12733;v08674 v12708;v08779 v12667;v08723 v12624;v06329 v12583;v06315 v12579;v063\
    08 v12539;v06224 v12551;v06322 v12561;v06266 v12530;v09140 v12994;v09133 v13000;v09140 v12904;\
    v09139 v12993;v09103 v12968;v09139 v12903;v09103 v12857;v08784 v12729;v08798 v12743;v08770 v12\
    640;v08672 v12704;v08777 v12666;v08791 v12691;v08721 v12623;v12075 v13353;v12081 v13359;v1207\
    5 v13263;v12074 v13352;v12032 v13327;v12069 v13216;v12074 v13262;v12032 v13172;v01923;v01941;v\
    01920;v01851"

/-- The serialization and relabeling witnesses for row 064 from column 000. -/
noncomputable def Row064From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04522/EN.Certificate.Row\
      Moves326337.m520 v12300/EN.Certificate.RowMoves326337.m587;v06310/EN.Certificate.RowMove\
      s326337.m522 v12544/EN.Certificate.RowMoves326337.m541;v06317/EN.Certificate.RowMoves326\
      337.m522 v12581/EN.Certificate.RowMoves326337.m543;v06324/EN.Certificate.RowMoves326337.\
      m522 v12562/EN.Certificate.RowMoves326337.m544;v06331/EN.Certificate.RowMoves326337.m52\
      2 v12585/EN.Certificate.RowMoves326337.m543;v06226/EN.Certificate.RowMoves326337.m522 v1\
      2553/EN.Certificate.RowMoves326337.m543;v06268/EN.Certificate.RowMoves326337.m522 v12532\
      /EN.Certificate.RowMoves326337.m543;v06147/EN.Certificate.RowMoves326337.m523 v12370/EN.\
      Certificate.RowMoves326337.m545;v06159/EN.Certificate.RowMoves326337.m524 v12418/EN.Cert\
      ificate.RowMoves326337.m547;v06146/EN.Certificate.RowMoves326337.m524 v12366/EN.Certific\
      ate.RowMoves326337.m547;v06084/EN.Certificate.RowMoves326337.m524 v12396/EN.Certificate.\
      RowMoves326337.m547;v06153/EN.Certificate.RowMoves326337.m524 v12402/EN.Certificate.RowM\
      oves326337.m548;v06115/EN.Certificate.RowMoves326337.m524 v12429/EN.Certificate.RowMoves\
      326337.m547;v08772/EN.Certificate.RowMoves326337.m525 v12644/EN.Certificate.RowMoves3263\
      37.m549;v08800/EN.Certificate.RowMoves326337.m525 v12744/EN.Certificate.RowMoves326337.m\
      550;v08793/EN.Certificate.RowMoves326337.m525 v12692/EN.Certificate.RowMoves326337.m550;\
      v08786/EN.Certificate.RowMoves326337.m525 v12733/EN.Certificate.RowMoves326337.m549;v086\
      74/EN.Certificate.RowMoves326337.m525 v12708/EN.Certificate.RowMoves326337.m549;v08779/E\
      N.Certificate.RowMoves326337.m525 v12667/EN.Certificate.RowMoves326337.m550;v08723/EN.Ce\
      rtificate.RowMoves326337.m525 v12624/EN.Certificate.RowMoves326337.m550;v06329/EN.Certif\
      icate.RowMoves326337.m526 v12583/EN.Certificate.RowMoves326337.m553;v06315/EN.Certificat\
      e.RowMoves326337.m526 v12579/EN.Certificate.RowMoves326337.m554;v06308/EN.Certificate.Ro\
      wMoves326337.m526 v12539/EN.Certificate.RowMoves326337.m554;v06224/EN.Certificate.RowMov\
      es326337.m526 v12551/EN.Certificate.RowMoves326337.m552;v06322/EN.Certificate.RowMoves32\
      6337.m526 v12561/EN.Certificate.RowMoves326337.m551;v06266/EN.Certificate.RowMoves326337\
      .m526 v12530/EN.Certificate.RowMoves326337.m552;v09140/EN.Certificate.RowMoves326337.m52\
      7 v12994/EN.Certificate.RowMoves326337.m555;v09133/EN.Certificate.RowMoves326337.m529 v1\
      3000/EN.Certificate.RowMoves326337.m556;v09140/EN.Certificate.RowMoves326337.m528 v12904\
      /EN.Certificate.RowMoves326337.m555;v09139/EN.Certificate.RowMoves326337.m529 v12993/EN.\
      Certificate.RowMoves326337.m556;v09103/EN.Certificate.RowMoves326337.m529 v12968/EN.Cert\
      ificate.RowMoves326337.m556;v09139/EN.Certificate.RowMoves326337.m530 v12903/EN.Certific\
      ate.RowMoves326337.m556;v09103/EN.Certificate.RowMoves326337.m530 v12857/EN.Certificate.\
      RowMoves326337.m556;v08784/EN.Certificate.RowMoves326337.m531 v12729/EN.Certificate.RowM\
      oves326337.m558;v08798/EN.Certificate.RowMoves326337.m531 v12743/EN.Certificate.RowMoves\
      326337.m558;v08770/EN.Certificate.RowMoves326337.m531 v12640/EN.Certificate.RowMoves3263\
      37.m558;v08672/EN.Certificate.RowMoves326337.m531 v12704/EN.Certificate.RowMoves326337.m\
      558;v08777/EN.Certificate.RowMoves326337.m531 v12666/EN.Certificate.RowMoves326337.m557;\
      v08791/EN.Certificate.RowMoves326337.m531 v12691/EN.Certificate.RowMoves326337.m557;v087\
      21/EN.Certificate.RowMoves326337.m531 v12623/EN.Certificate.RowMoves326337.m557;v12075/E\
      N.Certificate.RowMoves326337.m532 v13353/EN.Certificate.RowMoves326337.m559;v12081/EN.Ce\
      rtificate.RowMoves326337.m534 v13359/EN.Certificate.RowMoves326337.m560;v12075/EN.Certif\
      icate.RowMoves326337.m533 v13263/EN.Certificate.RowMoves326337.m559;v12074/EN.Certificat\
      e.RowMoves326337.m534 v13352/EN.Certificate.RowMoves326337.m560;v12032/EN.Certificate.Ro\
      wMoves326337.m534 v13327/EN.Certificate.RowMoves326337.m560;v12069/EN.Certificate.RowMov\
      es326337.m534 v13216/EN.Certificate.RowMoves326337.m560;v12074/EN.Certificate.RowMoves32\
      6337.m535 v13262/EN.Certificate.RowMoves326337.m560;v12032/EN.Certificate.RowMoves326337\
      .m535 v13172/EN.Certificate.RowMoves326337.m560;v01923/EN.Certificate.RowMoves326337.m22\
      \x3bv01941/EN.Certificate.RowMoves326337.m23;v01920/EN.Certificate.RowMoves326337.m23;v0\
      1851/EN.Certificate.RowMoves326337.m23"

/-- The block column at an offset from column 000 in row 064. -/
noncomputable def Row064From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 064 from column 000. -/
def Row064From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 64) (Row064From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row064From000Witnesses[j.val]?.getD []) (Row064From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 064 from column 000. -/
abbrev Row064From000Claim (j : Fin 116) : Prop := Row064From000Test j = true

theorem Row064From000Tail : ∀ j : Fin 52, Row064From000Claim (indexAfter (n := 116) 64 j) := by
  exact RowCheck326337.sound (fun j : Fin 52 => Row064From000Test (indexAfter (n := 116) 64 j))
    (by checked_rfl)

theorem Row064From000Check : ∀ j : Fin 116, 64 ≤ j.val + 0 → Row064From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 64) Row064From000Tail j hupper


theorem Row064From000OK (j : Fin 116) (hupper : 64 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 64).val] = some F ∧
      decodeFlag root block.flags[(Row064From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row064From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row064From000Check j hupper)



/-- The pattern keys and flag relabelings for row 065 starting at column 000. -/
noncomputable def Row065From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07716 v12835;v07722 v12\
      848;v07729 v12842;v07748 v12860;v07735 v12854;v07742 v12867;v09617 v12834;v09650 v12859;\
      v09636 v12847;v09622 v12841;v09629 v12841;v09664 v12872;v10417 v13627;v10438 v13648;v104\
      24 v13634;v10459 v13647;v10445 v13640;v10452 v13633;v10466 v13655;v10378 v14652;v10364 v\
      14658;v10390 v14656;v10298 v14662;v10397 v14673;v10331 v14669;v11121 v14726;v11088 v1473\
      3;v11127 v14694;v11162 v14779;v11141 v14765;v11169 v14751;v11148 v14744;v13464 v14723;v1\
      3471 v14776;v13511 v14730;v13483 v14737;v13504 v14691;v13518 v14748;v13490 v14755;v1383\
      2 v15048;v13845 v15062;v13838 v14918;v13887 v15061;v13859 v15054;v13880 v14917;v13894 v1\
      5024;v13866 v14979;v02559;v02601;v02596;v02575"

/-- The serialization and relabeling witnesses for row 065 from column 000. -/
noncomputable def Row065From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07716/EN.Certificate.Ro\
      wMoves326337.m561 v12835/EN.Certificate.RowMoves326337.m588;v07722/EN.Certificate.RowMov\
      es326337.m561 v12848/EN.Certificate.RowMoves326337.m588;v07729/EN.Certificate.RowMoves32\
      6337.m562 v12842/EN.Certificate.RowMoves326337.m589;v07748/EN.Certificate.RowMoves326337\
      .m561 v12860/EN.Certificate.RowMoves326337.m588;v07735/EN.Certificate.RowMoves326337.m56\
      1 v12854/EN.Certificate.RowMoves326337.m588;v07742/EN.Certificate.RowMoves326337.m562 v1\
      2867/EN.Certificate.RowMoves326337.m589;v09617/EN.Certificate.RowMoves326337.m563 v12834\
      /EN.Certificate.RowMoves326337.m590;v09650/EN.Certificate.RowMoves326337.m563 v12859/EN.\
      Certificate.RowMoves326337.m590;v09636/EN.Certificate.RowMoves326337.m563 v12847/EN.Cert\
      ificate.RowMoves326337.m590;v09622/EN.Certificate.RowMoves326337.m564 v12841/EN.Certific\
      ate.RowMoves326337.m590;v09629/EN.Certificate.RowMoves326337.m563 v12841/EN.Certificate.\
      RowMoves326337.m591;v09664/EN.Certificate.RowMoves326337.m563 v12872/EN.Certificate.RowM\
      oves326337.m590;v10417/EN.Certificate.RowMoves326337.m565 v13627/EN.Certificate.RowMoves\
      326337.m593;v10438/EN.Certificate.RowMoves326337.m565 v13648/EN.Certificate.RowMoves3263\
      37.m592;v10424/EN.Certificate.RowMoves326337.m565 v13634/EN.Certificate.RowMoves326337.m\
      592;v10459/EN.Certificate.RowMoves326337.m565 v13647/EN.Certificate.RowMoves326337.m593;\
      v10445/EN.Certificate.RowMoves326337.m565 v13640/EN.Certificate.RowMoves326337.m593;v104\
      52/EN.Certificate.RowMoves326337.m565 v13633/EN.Certificate.RowMoves326337.m593;v10466/E\
      N.Certificate.RowMoves326337.m565 v13655/EN.Certificate.RowMoves326337.m592;v10378/EN.Ce\
      rtificate.RowMoves326337.m571 v14652/EN.Certificate.RowMoves326337.m604;v10364/EN.Certif\
      icate.RowMoves326337.m571 v14658/EN.Certificate.RowMoves326337.m600;v10390/EN.Certificat\
      e.RowMoves326337.m572 v14656/EN.Certificate.RowMoves326337.m606;v10298/EN.Certificate.Ro\
      wMoves326337.m571 v14662/EN.Certificate.RowMoves326337.m604;v10397/EN.Certificate.RowMov\
      es326337.m571 v14673/EN.Certificate.RowMoves326337.m604;v10331/EN.Certificate.RowMoves32\
      6337.m571 v14669/EN.Certificate.RowMoves326337.m601;v11121/EN.Certificate.RowMoves326337\
      .m573 v14726/EN.Certificate.RowMoves326337.m610;v11088/EN.Certificate.RowMoves326337.m57\
      3 v14733/EN.Certificate.RowMoves326337.m610;v11127/EN.Certificate.RowMoves326337.m573 v1\
      4694/EN.Certificate.RowMoves326337.m610;v11162/EN.Certificate.RowMoves326337.m573 v14779\
      /EN.Certificate.RowMoves326337.m610;v11141/EN.Certificate.RowMoves326337.m573 v14765/EN.\
      Certificate.RowMoves326337.m610;v11169/EN.Certificate.RowMoves326337.m573 v14751/EN.Cert\
      ificate.RowMoves326337.m610;v11148/EN.Certificate.RowMoves326337.m573 v14744/EN.Certific\
      ate.RowMoves326337.m611;v13464/EN.Certificate.RowMoves326337.m579 v14723/EN.Certificate.\
      RowMoves326337.m619;v13471/EN.Certificate.RowMoves326337.m579 v14776/EN.Certificate.RowM\
      oves326337.m619;v13511/EN.Certificate.RowMoves326337.m579 v14730/EN.Certificate.RowMoves\
      326337.m619;v13483/EN.Certificate.RowMoves326337.m580 v14737/EN.Certificate.RowMoves3263\
      37.m619;v13504/EN.Certificate.RowMoves326337.m579 v14691/EN.Certificate.RowMoves326337.m\
      619;v13518/EN.Certificate.RowMoves326337.m579 v14748/EN.Certificate.RowMoves326337.m619;\
      v13490/EN.Certificate.RowMoves326337.m579 v14755/EN.Certificate.RowMoves326337.m619;v138\
      32/EN.Certificate.RowMoves326337.m581 v15048/EN.Certificate.RowMoves326337.m621;v13845/E\
      N.Certificate.RowMoves326337.m581 v15062/EN.Certificate.RowMoves326337.m620;v13838/EN.Ce\
      rtificate.RowMoves326337.m581 v14918/EN.Certificate.RowMoves326337.m620;v13887/EN.Certif\
      icate.RowMoves326337.m581 v15061/EN.Certificate.RowMoves326337.m621;v13859/EN.Certificat\
      e.RowMoves326337.m581 v15054/EN.Certificate.RowMoves326337.m621;v13880/EN.Certificate.Ro\
      wMoves326337.m581 v14917/EN.Certificate.RowMoves326337.m621;v13894/EN.Certificate.RowMov\
      es326337.m581 v15024/EN.Certificate.RowMoves326337.m621;v13866/EN.Certificate.RowMoves32\
      6337.m581 v14979/EN.Certificate.RowMoves326337.m620;v02559/EN.Certificate.RowMoves326337\
      .m25;v02601/EN.Certificate.RowMoves326337.m24;v02596/EN.Certificate.RowMoves326337.m25;v\
      02575/EN.Certificate.RowMoves326337.m25"

/-- The block column at an offset from column 000 in row 065. -/
noncomputable def Row065From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 065 from column 000. -/
def Row065From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 65) (Row065From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row065From000Witnesses[j.val]?.getD []) (Row065From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 065 from column 000. -/
abbrev Row065From000Claim (j : Fin 116) : Prop := Row065From000Test j = true

theorem Row065From000Tail : ∀ j : Fin 51, Row065From000Claim (indexAfter (n := 116) 65 j) := by
  exact RowCheck326337.sound (fun j : Fin 51 => Row065From000Test (indexAfter (n := 116) 65 j))
    (by checked_rfl)

theorem Row065From000Check : ∀ j : Fin 116, 65 ≤ j.val + 0 → Row065From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 65) Row065From000Tail j hupper


theorem Row065From000OK (j : Fin 116) (hupper : 65 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 65).val] = some F ∧
      decodeFlag root block.flags[(Row065From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row065From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row065From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows064From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 066 starting at column 000. -/
noncomputable def Row066From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07754 v12934;v07761 v12893;\
    v07780 v12946;v07767 v12940;v07774 v12953;v09650 v12859;v09737 v12989;v09703 v12945;v09663 v12\
    906;v09690 v12906;v09742 v13002;v10438 v13648;v10585 v13775;v10494 v13681;v10606 v13780;v1059\
    2 v13746;v10599 v13699;v10613 v13787;v10364 v14658;v10357 v14652;v10363 v14656;v10291 v14673;v\
    10370 v14662;v10324 v14669;v11088 v14733;v11081 v14786;v11088 v14701;v11114 v14825;v11101 v148\
    11;v11114 v14800;v11101 v14757;v13471 v14776;v13525 v14873;v13558 v14822;v13489 v14854;v13551 \
    v14717;v13565 v14848;v13537 v14816;v13845 v15062;v13900 v15107;v13845 v14932;v13932 v15112;v13\
    913 v15092;v13925 v14945;v13932 v15038;v13913 v14993;v02601;v02732;v02745;v02685"

/-- The serialization and relabeling witnesses for row 066 from column 000. -/
noncomputable def Row066From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07754/EN.Certificate.RowMov\
    es326337.m561 v12934/EN.Certificate.RowMoves326337.m588;v07761/EN.Certificate.RowMoves326337.m\
    562 v12893/EN.Certificate.RowMoves326337.m589;v07780/EN.Certificate.RowMoves326337.m561 v12946\
    /EN.Certificate.RowMoves326337.m588;v07767/EN.Certificate.RowMoves326337.m561 v12940/EN.Certif\
    icate.RowMoves326337.m588;v07774/EN.Certificate.RowMoves326337.m562 v12953/EN.Certificate.RowM\
    oves326337.m589;v09650/EN.Certificate.RowMoves326337.m563 v12859/EN.Certificate.RowMoves326337\
    .m590;v09737/EN.Certificate.RowMoves326337.m563 v12989/EN.Certificate.RowMoves326337.m590;v097\
    03/EN.Certificate.RowMoves326337.m564 v12945/EN.Certificate.RowMoves326337.m590;v09663/EN.Cert\
    ificate.RowMoves326337.m564 v12906/EN.Certificate.RowMoves326337.m590;v09690/EN.Certificate.Ro\
    wMoves326337.m563 v12906/EN.Certificate.RowMoves326337.m591;v09742/EN.Certificate.RowMoves3263\
    37.m564 v13002/EN.Certificate.RowMoves326337.m590;v10438/EN.Certificate.RowMoves326337.m565 v1\
    3648/EN.Certificate.RowMoves326337.m592;v10585/EN.Certificate.RowMoves326337.m565 v13775/EN.Ce\
    rtificate.RowMoves326337.m592;v10494/EN.Certificate.RowMoves326337.m565 v13681/EN.Certificate.\
    RowMoves326337.m592;v10606/EN.Certificate.RowMoves326337.m565 v13780/EN.Certificate.RowMoves32\
    6337.m593;v10592/EN.Certificate.RowMoves326337.m565 v13746/EN.Certificate.RowMoves326337.m593;\
    v10599/EN.Certificate.RowMoves326337.m565 v13699/EN.Certificate.RowMoves326337.m593;v10613/EN.\
    Certificate.RowMoves326337.m565 v13787/EN.Certificate.RowMoves326337.m592;v10364/EN.Certificat\
    e.RowMoves326337.m571 v14658/EN.Certificate.RowMoves326337.m600;v10357/EN.Certificate.RowMoves\
    326337.m572 v14652/EN.Certificate.RowMoves326337.m605;v10363/EN.Certificate.RowMoves326337.m57\
    2 v14656/EN.Certificate.RowMoves326337.m607;v10291/EN.Certificate.RowMoves326337.m572 v14673/E\
    N.Certificate.RowMoves326337.m605;v10370/EN.Certificate.RowMoves326337.m572 v14662/EN.Certific\
    ate.RowMoves326337.m605;v10324/EN.Certificate.RowMoves326337.m571 v14669/EN.Certificate.RowMov\
    es326337.m602;v11088/EN.Certificate.RowMoves326337.m573 v14733/EN.Certificate.RowMoves326337.m\
    610;v11081/EN.Certificate.RowMoves326337.m573 v14786/EN.Certificate.RowMoves326337.m610;v11088\
    /EN.Certificate.RowMoves326337.m574 v14701/EN.Certificate.RowMoves326337.m610;v11114/EN.Certif\
    icate.RowMoves326337.m573 v14825/EN.Certificate.RowMoves326337.m610;v11101/EN.Certificate.RowM\
    oves326337.m573 v14811/EN.Certificate.RowMoves326337.m610;v11114/EN.Certificate.RowMoves326337\
    .m574 v14800/EN.Certificate.RowMoves326337.m610;v11101/EN.Certificate.RowMoves326337.m574 v147\
    57/EN.Certificate.RowMoves326337.m611;v13471/EN.Certificate.RowMoves326337.m579 v14776/EN.Cert\
    ificate.RowMoves326337.m619;v13525/EN.Certificate.RowMoves326337.m579 v14873/EN.Certificate.Ro\
    wMoves326337.m618;v13558/EN.Certificate.RowMoves326337.m579 v14822/EN.Certificate.RowMoves3263\
    37.m619;v13489/EN.Certificate.RowMoves326337.m580 v14854/EN.Certificate.RowMoves326337.m619;v1\
    3551/EN.Certificate.RowMoves326337.m579 v14717/EN.Certificate.RowMoves326337.m618;v13565/EN.Ce\
    rtificate.RowMoves326337.m579 v14848/EN.Certificate.RowMoves326337.m618;v13537/EN.Certificate.\
    RowMoves326337.m580 v14816/EN.Certificate.RowMoves326337.m618;v13845/EN.Certificate.RowMoves32\
    6337.m581 v15062/EN.Certificate.RowMoves326337.m620;v13900/EN.Certificate.RowMoves326337.m581 \
    v15107/EN.Certificate.RowMoves326337.m620;v13845/EN.Certificate.RowMoves326337.m582 v14932/EN.\
    Certificate.RowMoves326337.m620;v13932/EN.Certificate.RowMoves326337.m581 v15112/EN.Certificat\
    e.RowMoves326337.m621;v13913/EN.Certificate.RowMoves326337.m581 v15092/EN.Certificate.RowMoves\
    326337.m621;v13925/EN.Certificate.RowMoves326337.m581 v14945/EN.Certificate.RowMoves326337.m62\
    1;v13932/EN.Certificate.RowMoves326337.m582 v15038/EN.Certificate.RowMoves326337.m620;v13913/E\
    N.Certificate.RowMoves326337.m582 v14993/EN.Certificate.RowMoves326337.m620;v02601/EN.Certific\
    ate.RowMoves326337.m24;v02732/EN.Certificate.RowMoves326337.m24;v02745/EN.Certificate.RowMoves\
    326337.m25;v02685/EN.Certificate.RowMoves326337.m25"

/-- The block column at an offset from column 000 in row 066. -/
noncomputable def Row066From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 066 from column 000. -/
def Row066From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 66) (Row066From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row066From000Witnesses[j.val]?.getD []) (Row066From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 066 from column 000. -/
abbrev Row066From000Claim (j : Fin 116) : Prop := Row066From000Test j = true

theorem Row066From000Tail : ∀ j : Fin 50, Row066From000Claim (indexAfter (n := 116) 66 j) := by
  exact RowCheck326337.sound (fun j : Fin 50 => Row066From000Test (indexAfter (n := 116) 66 j))
    (by checked_rfl)

theorem Row066From000Check : ∀ j : Fin 116, 66 ≤ j.val + 0 → Row066From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 66) Row066From000Tail j hupper


theorem Row066From000OK (j : Fin 116) (hupper : 66 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 66).val] = some F ∧
      decodeFlag root block.flags[(Row066From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row066From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row066From000Check j hupper)



/-- The pattern keys and flag relabelings for row 067 starting at column 000. -/
noncomputable def Row067From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07793 v12886;v07821 v\
      12907;v07800 v12900;v07814 v12921;v09643 v12853;v09718 v12970;v09696 v12939;v09656 v1289\
      9;v09683 v12899;v09730 v12983;v10431 v13641;v10543 v13735;v10487 v13674;v10564 v13747;v1\
      0550 v13740;v10557 v13692;v10571 v13754;v10385 v14665;v10371 v14665;v10396 v14672;v1030\
      5 v14682;v10409 v14682;v10338 v14674;v11134 v14740;v11094 v14793;v11134 v14708;v11195 v1\
      4857;v11182 v14843;v11195 v14836;v11182 v14750;v13478 v14762;v13532 v14866;v13591 v14808\
      \x3bv13496 v14840;v13584 v14711;v13598 v14841;v13543 v14809;v13852 v15055;v13906 v15081;\
      v13852 v14925;v13964 v15093;v13945 v15086;v13957 v14938;v13964 v15031;v13945 v14986;v025\
      80;v02656;v02690;v02669"

/-- The serialization and relabeling witnesses for row 067 from column 000. -/
noncomputable def Row067From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07793/EN.Certificate.\
      RowMoves326337.m561 v12886/EN.Certificate.RowMoves326337.m588;v07821/EN.Certificate.RowM\
      oves326337.m561 v12907/EN.Certificate.RowMoves326337.m588;v07800/EN.Certificate.RowMoves\
      326337.m561 v12900/EN.Certificate.RowMoves326337.m588;v07814/EN.Certificate.RowMoves3263\
      37.m561 v12921/EN.Certificate.RowMoves326337.m588;v09643/EN.Certificate.RowMoves326337.m\
      563 v12853/EN.Certificate.RowMoves326337.m590;v09718/EN.Certificate.RowMoves326337.m563 \
      v12970/EN.Certificate.RowMoves326337.m590;v09696/EN.Certificate.RowMoves326337.m564 v129\
      39/EN.Certificate.RowMoves326337.m590;v09656/EN.Certificate.RowMoves326337.m564 v12899/E\
      N.Certificate.RowMoves326337.m590;v09683/EN.Certificate.RowMoves326337.m563 v12899/EN.Ce\
      rtificate.RowMoves326337.m591;v09730/EN.Certificate.RowMoves326337.m563 v12983/EN.Certif\
      icate.RowMoves326337.m590;v10431/EN.Certificate.RowMoves326337.m565 v13641/EN.Certificat\
      e.RowMoves326337.m592;v10543/EN.Certificate.RowMoves326337.m565 v13735/EN.Certificate.Ro\
      wMoves326337.m592;v10487/EN.Certificate.RowMoves326337.m565 v13674/EN.Certificate.RowMov\
      es326337.m592;v10564/EN.Certificate.RowMoves326337.m565 v13747/EN.Certificate.RowMoves32\
      6337.m592;v10550/EN.Certificate.RowMoves326337.m565 v13740/EN.Certificate.RowMoves326337\
      .m593;v10557/EN.Certificate.RowMoves326337.m565 v13692/EN.Certificate.RowMoves326337.m59\
      3;v10571/EN.Certificate.RowMoves326337.m565 v13754/EN.Certificate.RowMoves326337.m592;v1\
      0385/EN.Certificate.RowMoves326337.m571 v14665/EN.Certificate.RowMoves326337.m599;v10371\
      /EN.Certificate.RowMoves326337.m571 v14665/EN.Certificate.RowMoves326337.m600;v10396/EN.\
      Certificate.RowMoves326337.m572 v14672/EN.Certificate.RowMoves326337.m607;v10305/EN.Cert\
      ificate.RowMoves326337.m571 v14682/EN.Certificate.RowMoves326337.m608;v10409/EN.Certific\
      ate.RowMoves326337.m572 v14682/EN.Certificate.RowMoves326337.m609;v10338/EN.Certificate.\
      RowMoves326337.m571 v14674/EN.Certificate.RowMoves326337.m602;v11134/EN.Certificate.RowM\
      oves326337.m573 v14740/EN.Certificate.RowMoves326337.m610;v11094/EN.Certificate.RowMoves\
      326337.m573 v14793/EN.Certificate.RowMoves326337.m610;v11134/EN.Certificate.RowMoves3263\
      37.m574 v14708/EN.Certificate.RowMoves326337.m610;v11195/EN.Certificate.RowMoves326337.m\
      573 v14857/EN.Certificate.RowMoves326337.m610;v11182/EN.Certificate.RowMoves326337.m573 \
      v14843/EN.Certificate.RowMoves326337.m610;v11195/EN.Certificate.RowMoves326337.m574 v148\
      36/EN.Certificate.RowMoves326337.m611;v11182/EN.Certificate.RowMoves326337.m574 v14750/E\
      N.Certificate.RowMoves326337.m611;v13478/EN.Certificate.RowMoves326337.m579 v14762/EN.Ce\
      rtificate.RowMoves326337.m619;v13532/EN.Certificate.RowMoves326337.m579 v14866/EN.Certif\
      icate.RowMoves326337.m618;v13591/EN.Certificate.RowMoves326337.m579 v14808/EN.Certificat\
      e.RowMoves326337.m619;v13496/EN.Certificate.RowMoves326337.m580 v14840/EN.Certificate.Ro\
      wMoves326337.m619;v13584/EN.Certificate.RowMoves326337.m579 v14711/EN.Certificate.RowMov\
      es326337.m619;v13598/EN.Certificate.RowMoves326337.m579 v14841/EN.Certificate.RowMoves32\
      6337.m618;v13543/EN.Certificate.RowMoves326337.m580 v14809/EN.Certificate.RowMoves326337\
      .m618;v13852/EN.Certificate.RowMoves326337.m581 v15055/EN.Certificate.RowMoves326337.m62\
      0;v13906/EN.Certificate.RowMoves326337.m581 v15081/EN.Certificate.RowMoves326337.m620;v1\
      3852/EN.Certificate.RowMoves326337.m582 v14925/EN.Certificate.RowMoves326337.m620;v13964\
      /EN.Certificate.RowMoves326337.m581 v15093/EN.Certificate.RowMoves326337.m620;v13945/EN.\
      Certificate.RowMoves326337.m581 v15086/EN.Certificate.RowMoves326337.m621;v13957/EN.Cert\
      ificate.RowMoves326337.m581 v14938/EN.Certificate.RowMoves326337.m621;v13964/EN.Certific\
      ate.RowMoves326337.m582 v15031/EN.Certificate.RowMoves326337.m620;v13945/EN.Certificate.\
      RowMoves326337.m582 v14986/EN.Certificate.RowMoves326337.m620;v02580/EN.Certificate.RowM\
      oves326337.m24;v02656/EN.Certificate.RowMoves326337.m24;v02690/EN.Certificate.RowMoves32\
      6337.m24;v02669/EN.Certificate.RowMoves326337.m25"

/-- The block column at an offset from column 000 in row 067. -/
noncomputable def Row067From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 067 from column 000. -/
def Row067From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 67) (Row067From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row067From000Witnesses[j.val]?.getD []) (Row067From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 067 from column 000. -/
abbrev Row067From000Claim (j : Fin 116) : Prop := Row067From000Test j = true

theorem Row067From000Tail : ∀ j : Fin 49, Row067From000Claim (indexAfter (n := 116) 67 j) := by
  exact RowCheck326337.sound (fun j : Fin 49 => Row067From000Test (indexAfter (n := 116) 67 j))
    (by checked_rfl)

theorem Row067From000Check : ∀ j : Fin 116, 67 ≤ j.val + 0 → Row067From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 67) Row067From000Tail j hupper


theorem Row067From000OK (j : Fin 116) (hupper : 67 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 67).val] = some F ∧
      decodeFlag root block.flags[(Row067From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row067From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row067From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows064From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 068 starting at column 000. -/
noncomputable def Row068From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07866 v12990;v07840 v1297\
    1;v07860 v12997;v09636 v12847;v09703 v12945;v09670 v12933;v09628 v12892;v09676 v12892;v09689 v\
    12958;v10459 v13647;v10606 v13780;v10515 v13700;v10690 v13774;v10641 v13734;v10669 v13680;v106\
    97 v13793;v10390 v14656;v10363 v14656;v10377 v14651;v10297 v14661;v10384 v14661;v10345 v14677;\
    v11162 v14779;v11114 v14825;v11169 v14718;v11249 v14874;v11222 v14867;v11255 v14849;v11229 v14\
    771;v13511 v14730;v13558 v14822;v13604 v14783;v13503 v14790;v13610 v14698;v13616 v14797;v1355\
    0 v14803;v13887 v15061;v13932 v15112;v13894 v14946;v14044 v15106;v13998 v15080;v14037 v14931;v\
    14050 v15037;v14005 v15007;v02596;v02745;v02727;v02651"

/-- The serialization and relabeling witnesses for row 068 from column 000. -/
noncomputable def Row068From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07866/EN.Certificate.RowM\
    oves326337.m561 v12990/EN.Certificate.RowMoves326337.m588;v07840/EN.Certificate.RowMoves326337\
    .m561 v12971/EN.Certificate.RowMoves326337.m588;v07860/EN.Certificate.RowMoves326337.m562 v129\
    97/EN.Certificate.RowMoves326337.m589;v09636/EN.Certificate.RowMoves326337.m563 v12847/EN.Cert\
    ificate.RowMoves326337.m590;v09703/EN.Certificate.RowMoves326337.m564 v12945/EN.Certificate.Ro\
    wMoves326337.m590;v09670/EN.Certificate.RowMoves326337.m564 v12933/EN.Certificate.RowMoves3263\
    37.m590;v09628/EN.Certificate.RowMoves326337.m564 v12892/EN.Certificate.RowMoves326337.m590;v0\
    9676/EN.Certificate.RowMoves326337.m564 v12892/EN.Certificate.RowMoves326337.m591;v09689/EN.Ce\
    rtificate.RowMoves326337.m564 v12958/EN.Certificate.RowMoves326337.m590;v10459/EN.Certificate.\
    RowMoves326337.m565 v13647/EN.Certificate.RowMoves326337.m593;v10606/EN.Certificate.RowMoves32\
    6337.m565 v13780/EN.Certificate.RowMoves326337.m593;v10515/EN.Certificate.RowMoves326337.m565 \
    v13700/EN.Certificate.RowMoves326337.m592;v10690/EN.Certificate.RowMoves326337.m565 v13774/EN.\
    Certificate.RowMoves326337.m593;v10641/EN.Certificate.RowMoves326337.m565 v13734/EN.Certificat\
    e.RowMoves326337.m593;v10669/EN.Certificate.RowMoves326337.m565 v13680/EN.Certificate.RowMoves\
    326337.m593;v10697/EN.Certificate.RowMoves326337.m565 v13793/EN.Certificate.RowMoves326337.m59\
    3;v10390/EN.Certificate.RowMoves326337.m572 v14656/EN.Certificate.RowMoves326337.m606;v10363/E\
    N.Certificate.RowMoves326337.m572 v14656/EN.Certificate.RowMoves326337.m607;v10377/EN.Certific\
    ate.RowMoves326337.m572 v14651/EN.Certificate.RowMoves326337.m607;v10297/EN.Certificate.RowMov\
    es326337.m572 v14661/EN.Certificate.RowMoves326337.m606;v10384/EN.Certificate.RowMoves326337.m\
    572 v14661/EN.Certificate.RowMoves326337.m607;v10345/EN.Certificate.RowMoves326337.m571 v14677\
    /EN.Certificate.RowMoves326337.m607;v11162/EN.Certificate.RowMoves326337.m573 v14779/EN.Certif\
    icate.RowMoves326337.m610;v11114/EN.Certificate.RowMoves326337.m573 v14825/EN.Certificate.RowM\
    oves326337.m610;v11169/EN.Certificate.RowMoves326337.m574 v14718/EN.Certificate.RowMoves326337\
    .m611;v11249/EN.Certificate.RowMoves326337.m573 v14874/EN.Certificate.RowMoves326337.m611;v112\
    22/EN.Certificate.RowMoves326337.m573 v14867/EN.Certificate.RowMoves326337.m611;v11255/EN.Cert\
    ificate.RowMoves326337.m573 v14849/EN.Certificate.RowMoves326337.m611;v11229/EN.Certificate.Ro\
    wMoves326337.m574 v14771/EN.Certificate.RowMoves326337.m611;v13511/EN.Certificate.RowMoves3263\
    37.m579 v14730/EN.Certificate.RowMoves326337.m619;v13558/EN.Certificate.RowMoves326337.m579 v1\
    4822/EN.Certificate.RowMoves326337.m619;v13604/EN.Certificate.RowMoves326337.m580 v14783/EN.Ce\
    rtificate.RowMoves326337.m619;v13503/EN.Certificate.RowMoves326337.m580 v14790/EN.Certificate.\
    RowMoves326337.m619;v13610/EN.Certificate.RowMoves326337.m580 v14698/EN.Certificate.RowMoves32\
    6337.m619;v13616/EN.Certificate.RowMoves326337.m580 v14797/EN.Certificate.RowMoves326337.m619;\
    v13550/EN.Certificate.RowMoves326337.m580 v14803/EN.Certificate.RowMoves326337.m619;v13887/EN.\
    Certificate.RowMoves326337.m581 v15061/EN.Certificate.RowMoves326337.m621;v13932/EN.Certificat\
    e.RowMoves326337.m581 v15112/EN.Certificate.RowMoves326337.m621;v13894/EN.Certificate.RowMoves\
    326337.m582 v14946/EN.Certificate.RowMoves326337.m620;v14044/EN.Certificate.RowMoves326337.m58\
    1 v15106/EN.Certificate.RowMoves326337.m621;v13998/EN.Certificate.RowMoves326337.m581 v15080/E\
    N.Certificate.RowMoves326337.m621;v14037/EN.Certificate.RowMoves326337.m581 v14931/EN.Certific\
    ate.RowMoves326337.m621;v14050/EN.Certificate.RowMoves326337.m581 v15037/EN.Certificate.RowMov\
    es326337.m621;v14005/EN.Certificate.RowMoves326337.m582 v15007/EN.Certificate.RowMoves326337.m\
    620;v02596/EN.Certificate.RowMoves326337.m25;v02745/EN.Certificate.RowMoves326337.m25;v02727/E\
    N.Certificate.RowMoves326337.m25;v02651/EN.Certificate.RowMoves326337.m25"

/-- The block column at an offset from column 000 in row 068. -/
noncomputable def Row068From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 068 from column 000. -/
def Row068From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 68) (Row068From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row068From000Witnesses[j.val]?.getD []) (Row068From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 068 from column 000. -/
abbrev Row068From000Claim (j : Fin 116) : Prop := Row068From000Test j = true

theorem Row068From000Tail : ∀ j : Fin 48, Row068From000Claim (indexAfter (n := 116) 68 j) := by
  exact RowCheck326337.sound (fun j : Fin 48 => Row068From000Test (indexAfter (n := 116) 68 j))
    (by checked_rfl)

theorem Row068From000Check : ∀ j : Fin 116, 68 ≤ j.val + 0 → Row068From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 68) Row068From000Tail j hupper


theorem Row068From000OK (j : Fin 116) (hupper : 68 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 68).val] = some F ∧
      decodeFlag root block.flags[(Row068From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row068From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row068From000Check j hupper)



/-- The pattern keys and flag relabelings for row 069 starting at column 000. -/
noncomputable def Row069From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07827 v12965;v0783\
      4 v12978;v09622 v12841;v09663 v12906;v09628 v12892;v09616 v12879;v09635 v12885;v09649 v1\
      2927;v10445 v13640;v10592 v13746;v10501 v13693;v10641 v13734;v10627 v13727;v10634 v13673\
      \x3bv10648 v13760;v10298 v14662;v10291 v14673;v10297 v14661;v10279 v14680;v10304 v14683;\
      v10286 v14664;v11141 v14765;v11101 v14811;v11148 v14712;v11222 v14867;v11202 v14861;v112\
      29 v14842;v11208 v14764;v13483 v14737;v13489 v14854;v13503 v14790;v13463 v14829;v13510 v\
      14705;v13517 v14835;v13470 v14798;v13859 v15054;v13913 v15092;v13866 v14939;v13998 v1508\
      0;v13971 v15073;v13991 v14924;v14005 v15030;v13977 v15000;v02575;v02685;v02651;v02630"

/-- The serialization and relabeling witnesses for row 069 from column 000. -/
noncomputable def Row069From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07827/EN.Certificate.Row\
    Moves326337.m561 v12965/EN.Certificate.RowMoves326337.m588;v07834/EN.Certificate.RowMoves32633\
    7.m562 v12978/EN.Certificate.RowMoves326337.m589;v09622/EN.Certificate.RowMoves326337.m564 v12\
    841/EN.Certificate.RowMoves326337.m590;v09663/EN.Certificate.RowMoves326337.m564 v12906/EN.Cer\
    tificate.RowMoves326337.m590;v09628/EN.Certificate.RowMoves326337.m564 v12892/EN.Certificate.R\
    owMoves326337.m590;v09616/EN.Certificate.RowMoves326337.m564 v12879/EN.Certificate.RowMoves326\
    337.m590;v09635/EN.Certificate.RowMoves326337.m564 v12885/EN.Certificate.RowMoves326337.m590;v\
    09649/EN.Certificate.RowMoves326337.m564 v12927/EN.Certificate.RowMoves326337.m590;v10445/EN.C\
    ertificate.RowMoves326337.m565 v13640/EN.Certificate.RowMoves326337.m593;v10592/EN.Certificate\
    .RowMoves326337.m565 v13746/EN.Certificate.RowMoves326337.m593;v10501/EN.Certificate.RowMoves3\
    26337.m565 v13693/EN.Certificate.RowMoves326337.m592;v10641/EN.Certificate.RowMoves326337.m56\
    5 v13734/EN.Certificate.RowMoves326337.m593;v10627/EN.Certificate.RowMoves326337.m565 v13727/E\
    N.Certificate.RowMoves326337.m593;v10634/EN.Certificate.RowMoves326337.m565 v13673/EN.Certific\
    ate.RowMoves326337.m593;v10648/EN.Certificate.RowMoves326337.m565 v13760/EN.Certificate.RowMov\
    es326337.m593;v10298/EN.Certificate.RowMoves326337.m571 v14662/EN.Certificate.RowMoves326337.m\
    604;v10291/EN.Certificate.RowMoves326337.m572 v14673/EN.Certificate.RowMoves326337.m605;v10297\
    /EN.Certificate.RowMoves326337.m572 v14661/EN.Certificate.RowMoves326337.m606;v10279/EN.Certif\
    icate.RowMoves326337.m572 v14680/EN.Certificate.RowMoves326337.m606;v10304/EN.Certificate.RowM\
    oves326337.m572 v14683/EN.Certificate.RowMoves326337.m605;v10286/EN.Certificate.RowMoves326337\
    .m571 v14664/EN.Certificate.RowMoves326337.m602;v11141/EN.Certificate.RowMoves326337.m573 v147\
    65/EN.Certificate.RowMoves326337.m610;v11101/EN.Certificate.RowMoves326337.m573 v14811/EN.Cert\
    ificate.RowMoves326337.m610;v11148/EN.Certificate.RowMoves326337.m574 v14712/EN.Certificate.Ro\
    wMoves326337.m611;v11222/EN.Certificate.RowMoves326337.m573 v14867/EN.Certificate.RowMoves3263\
    37.m611;v11202/EN.Certificate.RowMoves326337.m573 v14861/EN.Certificate.RowMoves326337.m611;v1\
    1229/EN.Certificate.RowMoves326337.m573 v14842/EN.Certificate.RowMoves326337.m611;v11208/EN.Ce\
    rtificate.RowMoves326337.m573 v14764/EN.Certificate.RowMoves326337.m611;v13483/EN.Certificate.\
    RowMoves326337.m580 v14737/EN.Certificate.RowMoves326337.m619;v13489/EN.Certificate.RowMoves32\
    6337.m580 v14854/EN.Certificate.RowMoves326337.m619;v13503/EN.Certificate.RowMoves326337.m580 \
    v14790/EN.Certificate.RowMoves326337.m619;v13463/EN.Certificate.RowMoves326337.m580 v14829/EN.\
    Certificate.RowMoves326337.m619;v13510/EN.Certificate.RowMoves326337.m580 v14705/EN.Certificat\
    e.RowMoves326337.m619;v13517/EN.Certificate.RowMoves326337.m580 v14835/EN.Certificate.RowMoves\
    326337.m619;v13470/EN.Certificate.RowMoves326337.m580 v14798/EN.Certificate.RowMoves326337.m61\
    8;v13859/EN.Certificate.RowMoves326337.m581 v15054/EN.Certificate.RowMoves326337.m621;v13913/E\
    N.Certificate.RowMoves326337.m581 v15092/EN.Certificate.RowMoves326337.m621;v13866/EN.Certific\
    ate.RowMoves326337.m582 v14939/EN.Certificate.RowMoves326337.m620;v13998/EN.Certificate.RowMov\
    es326337.m581 v15080/EN.Certificate.RowMoves326337.m621;v13971/EN.Certificate.RowMoves326337.m\
    581 v15073/EN.Certificate.RowMoves326337.m621;v13991/EN.Certificate.RowMoves326337.m581 v14924\
    /EN.Certificate.RowMoves326337.m621;v14005/EN.Certificate.RowMoves326337.m581 v15030/EN.Certif\
    icate.RowMoves326337.m621;v13977/EN.Certificate.RowMoves326337.m581 v15000/EN.Certificate.RowM\
    oves326337.m620;v02575/EN.Certificate.RowMoves326337.m25;v02685/EN.Certificate.RowMoves326337.\
    m25;v02651/EN.Certificate.RowMoves326337.m25;v02630/EN.Certificate.RowMoves326337.m25"

/-- The block column at an offset from column 000 in row 069. -/
noncomputable def Row069From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 069 from column 000. -/
def Row069From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 69) (Row069From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row069From000Witnesses[j.val]?.getD []) (Row069From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 069 from column 000. -/
abbrev Row069From000Claim (j : Fin 116) : Prop := Row069From000Test j = true

theorem Row069From000Tail : ∀ j : Fin 47, Row069From000Claim (indexAfter (n := 116) 69 j) := by
  exact RowCheck326337.sound (fun j : Fin 47 => Row069From000Test (indexAfter (n := 116) 69 j))
    (by checked_rfl)

theorem Row069From000Check : ∀ j : Fin 116, 69 ≤ j.val + 0 → Row069From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 69) Row069From000Tail j hupper


theorem Row069From000OK (j : Fin 116) (hupper : 69 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 69).val] = some F ∧
      decodeFlag root block.flags[(Row069From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row069From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row069From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows064From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 070 starting at column 000. -/
noncomputable def Row070From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07853 v13016;v0965\
      7 v12866;v09729 v12996;v09682 v12952;v09642 v12913;v09697 v12920;v09717 v13022;v10473 v1\
      3660;v10620 v13801;v10529 v13721;v10704 v13800;v10655 v13767;v10683 v13720;v10718 v13820\
      \x3bv10344 v14676;v10323 v14668;v10330 v14667;v10285 v14663;v10337 v14671;v10317 v14657;\
      v11155 v14772;v11107 v14818;v11155 v14719;v11242 v14879;v11215 v14868;v11242 v14856;v112\
      15 v14778;v13497 v14769;v13544 v14878;v13583 v14815;v13477 v14847;v13590 v14716;v13597 v\
      14855;v13531 v14823;v13873 v15067;v13919 v15119;v13873 v14953;v14024 v15118;v13984 v1509\
      9;v14017 v14952;v14024 v15043;v13984 v15014;v02614;v02766;v02761;v02706"

/-- The serialization and relabeling witnesses for row 070 from column 000. -/
noncomputable def Row070From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07853/EN.Certificate.Ro\
    wMoves326337.m561 v13016/EN.Certificate.RowMoves326337.m588;v09657/EN.Certificate.RowMoves3263\
    37.m563 v12866/EN.Certificate.RowMoves326337.m590;v09729/EN.Certificate.RowMoves326337.m564 v1\
    2996/EN.Certificate.RowMoves326337.m590;v09682/EN.Certificate.RowMoves326337.m564 v12952/EN.Ce\
    rtificate.RowMoves326337.m590;v09642/EN.Certificate.RowMoves326337.m564 v12913/EN.Certificate.\
    RowMoves326337.m590;v09697/EN.Certificate.RowMoves326337.m563 v12920/EN.Certificate.RowMoves32\
    6337.m591;v09717/EN.Certificate.RowMoves326337.m564 v13022/EN.Certificate.RowMoves326337.m590;\
    v10473/EN.Certificate.RowMoves326337.m565 v13660/EN.Certificate.RowMoves326337.m593;v10620/EN.\
    Certificate.RowMoves326337.m565 v13801/EN.Certificate.RowMoves326337.m592;v10529/EN.Certificat\
    e.RowMoves326337.m565 v13721/EN.Certificate.RowMoves326337.m592;v10704/EN.Certificate.RowMoves\
    326337.m565 v13800/EN.Certificate.RowMoves326337.m593;v10655/EN.Certificate.RowMoves326337.m56\
    5 v13767/EN.Certificate.RowMoves326337.m593;v10683/EN.Certificate.RowMoves326337.m565 v13720/E\
    N.Certificate.RowMoves326337.m593;v10718/EN.Certificate.RowMoves326337.m565 v13820/EN.Certific\
    ate.RowMoves326337.m592;v10344/EN.Certificate.RowMoves326337.m572 v14676/EN.Certificate.RowMov\
    es326337.m609;v10323/EN.Certificate.RowMoves326337.m572 v14668/EN.Certificate.RowMoves326337.m\
    605;v10330/EN.Certificate.RowMoves326337.m572 v14667/EN.Certificate.RowMoves326337.m609;v10285\
    /EN.Certificate.RowMoves326337.m572 v14663/EN.Certificate.RowMoves326337.m603;v10337/EN.Certif\
    icate.RowMoves326337.m572 v14671/EN.Certificate.RowMoves326337.m609;v10317/EN.Certificate.RowM\
    oves326337.m572 v14657/EN.Certificate.RowMoves326337.m603;v11155/EN.Certificate.RowMoves326337\
    .m573 v14772/EN.Certificate.RowMoves326337.m610;v11107/EN.Certificate.RowMoves326337.m573 v148\
    18/EN.Certificate.RowMoves326337.m610;v11155/EN.Certificate.RowMoves326337.m574 v14719/EN.Cert\
    ificate.RowMoves326337.m610;v11242/EN.Certificate.RowMoves326337.m573 v14879/EN.Certificate.Ro\
    wMoves326337.m611;v11215/EN.Certificate.RowMoves326337.m573 v14868/EN.Certificate.RowMoves3263\
    37.m610;v11242/EN.Certificate.RowMoves326337.m574 v14856/EN.Certificate.RowMoves326337.m611;v1\
    1215/EN.Certificate.RowMoves326337.m574 v14778/EN.Certificate.RowMoves326337.m611;v13497/EN.Ce\
    rtificate.RowMoves326337.m579 v14769/EN.Certificate.RowMoves326337.m619;v13544/EN.Certificate.\
    RowMoves326337.m579 v14878/EN.Certificate.RowMoves326337.m619;v13583/EN.Certificate.RowMoves32\
    6337.m580 v14815/EN.Certificate.RowMoves326337.m619;v13477/EN.Certificate.RowMoves326337.m580 \
    v14847/EN.Certificate.RowMoves326337.m619;v13590/EN.Certificate.RowMoves326337.m580 v14716/EN.\
    Certificate.RowMoves326337.m619;v13597/EN.Certificate.RowMoves326337.m580 v14855/EN.Certificat\
    e.RowMoves326337.m618;v13531/EN.Certificate.RowMoves326337.m580 v14823/EN.Certificate.RowMoves\
    326337.m618;v13873/EN.Certificate.RowMoves326337.m581 v15067/EN.Certificate.RowMoves326337.m62\
    1;v13919/EN.Certificate.RowMoves326337.m581 v15119/EN.Certificate.RowMoves326337.m620;v13873/E\
    N.Certificate.RowMoves326337.m582 v14953/EN.Certificate.RowMoves326337.m620;v14024/EN.Certific\
    ate.RowMoves326337.m581 v15118/EN.Certificate.RowMoves326337.m621;v13984/EN.Certificate.RowMov\
    es326337.m581 v15099/EN.Certificate.RowMoves326337.m621;v14017/EN.Certificate.RowMoves326337.m\
    581 v14952/EN.Certificate.RowMoves326337.m621;v14024/EN.Certificate.RowMoves326337.m582 v15043\
    /EN.Certificate.RowMoves326337.m621;v13984/EN.Certificate.RowMoves326337.m582 v15014/EN.Certif\
    icate.RowMoves326337.m620;v02614/EN.Certificate.RowMoves326337.m25;v02766/EN.Certificate.RowMo\
    ves326337.m24;v02761/EN.Certificate.RowMoves326337.m25;v02706/EN.Certificate.RowMoves326337.m2\
    5"

/-- The block column at an offset from column 000 in row 070. -/
noncomputable def Row070From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 070 from column 000. -/
def Row070From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 70) (Row070From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row070From000Witnesses[j.val]?.getD []) (Row070From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 070 from column 000. -/
abbrev Row070From000Claim (j : Fin 116) : Prop := Row070From000Test j = true

theorem Row070From000Tail : ∀ j : Fin 46, Row070From000Claim (indexAfter (n := 116) 70 j) := by
  exact RowCheck326337.sound (fun j : Fin 46 => Row070From000Test (indexAfter (n := 116) 70 j))
    (by checked_rfl)

theorem Row070From000Check : ∀ j : Fin 116, 70 ≤ j.val + 0 → Row070From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 70) Row070From000Tail j hupper


theorem Row070From000OK (j : Fin 116) (hupper : 70 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 70).val] = some F ∧
      decodeFlag root block.flags[(Row070From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row070From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row070From000Check j hupper)



/-- The pattern keys and flag relabelings for row 071 starting at column 000. -/
noncomputable def Row071From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07328 v12448;v073\
      53 v12463;v07333 v12457;v07305 v12454;v07340 v12454;v07347 v12469;v10056 v13143;v10096 v\
      13174;v10089 v13168;v10082 v13162;v10061 v13156;v10068 v13149;v10103 v13181;v09668 v1293\
      0;v09701 v12942;v09632 v12844;v09626 v12888;v09694 v12936;v09680 v12948;v12877 v14494;v1\
      2925 v14523;v12911 v14510;v12883 v14503;v12839 v14499;v12918 v14517;v12897 v14514;v1014\
      0 v13289;v10173 v13301;v10078 v13159;v10072 v13247;v10119 v13203;v10166 v13295;v10152 v1\
      3307;v13236 v14555;v13284 v14584;v13270 v14571;v13242 v14564;v13154 v14560;v13198 v14545\
      \x3bv13277 v14578;v13256 v14575;v02427;v02468;v02450;v02440"

/-- The serialization and relabeling witnesses for row 071 from column 000. -/
noncomputable def Row071From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07328/EN.Certific\
      ate.RowMoves326337.m566 v12448/EN.Certificate.RowMoves326337.m594;v07353/EN.Certificate.\
      RowMoves326337.m566 v12463/EN.Certificate.RowMoves326337.m594;v07333/EN.Certificate.RowM\
      oves326337.m568 v12457/EN.Certificate.RowMoves326337.m597;v07305/EN.Certificate.RowMoves\
      326337.m566 v12454/EN.Certificate.RowMoves326337.m594;v07340/EN.Certificate.RowMoves3263\
      37.m567 v12454/EN.Certificate.RowMoves326337.m596;v07347/EN.Certificate.RowMoves326337.m\
      567 v12469/EN.Certificate.RowMoves326337.m595;v10056/EN.Certificate.RowMoves326337.m569 \
      v13143/EN.Certificate.RowMoves326337.m598;v10096/EN.Certificate.RowMoves326337.m569 v131\
      74/EN.Certificate.RowMoves326337.m598;v10089/EN.Certificate.RowMoves326337.m569 v13168/E\
      N.Certificate.RowMoves326337.m598;v10082/EN.Certificate.RowMoves326337.m569 v13162/EN.Ce\
      rtificate.RowMoves326337.m598;v10061/EN.Certificate.RowMoves326337.m570 v13156/EN.Certif\
      icate.RowMoves326337.m598;v10068/EN.Certificate.RowMoves326337.m569 v13149/EN.Certificat\
      e.RowMoves326337.m598;v10103/EN.Certificate.RowMoves326337.m569 v13181/EN.Certificate.Ro\
      wMoves326337.m598;v09668/EN.Certificate.RowMoves326337.m575 v12930/EN.Certificate.RowMov\
      es326337.m612;v09701/EN.Certificate.RowMoves326337.m575 v12942/EN.Certificate.RowMoves32\
      6337.m612;v09632/EN.Certificate.RowMoves326337.m576 v12844/EN.Certificate.RowMoves326337\
      .m612;v09626/EN.Certificate.RowMoves326337.m575 v12888/EN.Certificate.RowMoves326337.m61\
      2;v09694/EN.Certificate.RowMoves326337.m575 v12936/EN.Certificate.RowMoves326337.m612;v0\
      9680/EN.Certificate.RowMoves326337.m575 v12948/EN.Certificate.RowMoves326337.m612;v12877\
      /EN.Certificate.RowMoves326337.m577 v14494/EN.Certificate.RowMoves326337.m613;v12925/EN.\
      Certificate.RowMoves326337.m577 v14523/EN.Certificate.RowMoves326337.m613;v12911/EN.Cert\
      ificate.RowMoves326337.m577 v14510/EN.Certificate.RowMoves326337.m613;v12883/EN.Certific\
      ate.RowMoves326337.m578 v14503/EN.Certificate.RowMoves326337.m616;v12839/EN.Certificate.\
      RowMoves326337.m577 v14499/EN.Certificate.RowMoves326337.m614;v12918/EN.Certificate.RowM\
      oves326337.m577 v14517/EN.Certificate.RowMoves326337.m617;v12897/EN.Certificate.RowMoves\
      326337.m577 v14514/EN.Certificate.RowMoves326337.m615;v10140/EN.Certificate.RowMoves3263\
      37.m583 v13289/EN.Certificate.RowMoves326337.m622;v10173/EN.Certificate.RowMoves326337.m\
      583 v13301/EN.Certificate.RowMoves326337.m622;v10078/EN.Certificate.RowMoves326337.m584 \
      v13159/EN.Certificate.RowMoves326337.m622;v10072/EN.Certificate.RowMoves326337.m583 v132\
      47/EN.Certificate.RowMoves326337.m622;v10119/EN.Certificate.RowMoves326337.m583 v13203/E\
      N.Certificate.RowMoves326337.m622;v10166/EN.Certificate.RowMoves326337.m583 v13295/EN.Ce\
      rtificate.RowMoves326337.m622;v10152/EN.Certificate.RowMoves326337.m583 v13307/EN.Certif\
      icate.RowMoves326337.m622;v13236/EN.Certificate.RowMoves326337.m585 v14555/EN.Certificat\
      e.RowMoves326337.m623;v13284/EN.Certificate.RowMoves326337.m585 v14584/EN.Certificate.Ro\
      wMoves326337.m623;v13270/EN.Certificate.RowMoves326337.m585 v14571/EN.Certificate.RowMov\
      es326337.m623;v13242/EN.Certificate.RowMoves326337.m586 v14564/EN.Certificate.RowMoves32\
      6337.m626;v13154/EN.Certificate.RowMoves326337.m585 v14560/EN.Certificate.RowMoves326337\
      .m624;v13198/EN.Certificate.RowMoves326337.m585 v14545/EN.Certificate.RowMoves326337.m62\
      3;v13277/EN.Certificate.RowMoves326337.m585 v14578/EN.Certificate.RowMoves326337.m627;v1\
      3256/EN.Certificate.RowMoves326337.m585 v14575/EN.Certificate.RowMoves326337.m625;v02427\
      /EN.Certificate.RowMoves326337.m26;v02468/EN.Certificate.RowMoves326337.m26;v02450/EN.Ce\
      rtificate.RowMoves326337.m31;v02440/EN.Certificate.RowMoves326337.m27"

/-- The block column at an offset from column 000 in row 071. -/
noncomputable def Row071From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 071 from column 000. -/
def Row071From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 71) (Row071From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row071From000Witnesses[j.val]?.getD []) (Row071From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 071 from column 000. -/
abbrev Row071From000Claim (j : Fin 116) : Prop := Row071From000Test j = true

theorem Row071From000Tail : ∀ j : Fin 45, Row071From000Claim (indexAfter (n := 116) 71 j) := by
  exact RowCheck326337.sound (fun j : Fin 45 => Row071From000Test (indexAfter (n := 116) 71 j))
    (by checked_rfl)

theorem Row071From000Check : ∀ j : Fin 116, 71 ≤ j.val + 0 → Row071From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 71) Row071From000Tail j hupper


theorem Row071From000OK (j : Fin 116) (hupper : 71 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 71).val] = some F ∧
      decodeFlag root block.flags[(Row071From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row071From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row071From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows064From000
end
end
end
