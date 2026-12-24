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
namespace EN.Certificate.ReplayGluingRows.Block327.Rows032From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00287;v01117;v00346;v01154;v01159;v02059;v02099;v02141;v\
      02041;v02078;v02120;v01475;v01512;v01455;v01492;v01474;v01511;v02302;v02337;v02354;v0228\
      5;v02317;v02300;v02336;v00315;v01981;v00377;v01999;v00283;v01962;v00342;v01872;v01925;v0\
      2597;v02746;v02691;v02728;v02652;v02762;v02456;v02469;v02428;v02442;v02442;v02485;v02851\
      \x3bv03008;v02966;v02932;v02951;v02827;v02987;v02597;v02602;v02560;v02576;v02581;v02615;\
      v03116;v03205;v03169;v03097;v03134;v03155;v03184;v02851;v02893;v02796;v02830;v02812;v028\
      72;v02914;v03362;v03451;v03415;v03343;v03380;v03294;v03401;v03430;v00314;v00376;v00282;v\
      00341"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00287/EN.Certificate.RowMoves326337.m1;v01117/EN.Certifi\
      cate.RowMoves326337.m10;v00346/EN.Certificate.RowMoves326337.m1;v01154/EN.Certificate.Ro\
      wMoves326337.m10;v01159/EN.Certificate.RowMoves326337.m11;v02059/EN.Certificate.RowMoves\
      326337.m12;v02099/EN.Certificate.RowMoves326337.m13;v02141/EN.Certificate.RowMoves326337\
      .m13;v02041/EN.Certificate.RowMoves326337.m13;v02078/EN.Certificate.RowMoves326337.m13;v\
      02120/EN.Certificate.RowMoves326337.m13;v01475/EN.Certificate.RowMoves326337.m14;v01512/\
      EN.Certificate.RowMoves326337.m14;v01455/EN.Certificate.RowMoves326337.m15;v01492/EN.Cer\
      tificate.RowMoves326337.m15;v01474/EN.Certificate.RowMoves326337.m15;v01511/EN.Certifica\
      te.RowMoves326337.m15;v02302/EN.Certificate.RowMoves326337.m16;v02337/EN.Certificate.Row\
      Moves326337.m18;v02354/EN.Certificate.RowMoves326337.m20;v02285/EN.Certificate.RowMoves3\
      26337.m20;v02317/EN.Certificate.RowMoves326337.m20;v02300/EN.Certificate.RowMoves326337.\
      m21;v02336/EN.Certificate.RowMoves326337.m20;v00315/EN.Certificate.RowMoves326337.m0;v01\
      981/EN.Certificate.RowMoves326337.m22;v00377/EN.Certificate.RowMoves326337.m1;v01999/EN.\
      Certificate.RowMoves326337.m23;v00283/EN.Certificate.RowMoves326337.m1;v01962/EN.Certifi\
      cate.RowMoves326337.m23;v00342/EN.Certificate.RowMoves326337.m1;v01872/EN.Certificate.Ro\
      wMoves326337.m23;v01925/EN.Certificate.RowMoves326337.m23;v02597/EN.Certificate.RowMoves\
      326337.m25;v02746/EN.Certificate.RowMoves326337.m25;v02691/EN.Certificate.RowMoves326337\
      .m24;v02728/EN.Certificate.RowMoves326337.m25;v02652/EN.Certificate.RowMoves326337.m25;v\
      02762/EN.Certificate.RowMoves326337.m25;v02456/EN.Certificate.RowMoves326337.m26;v02469/\
      EN.Certificate.RowMoves326337.m31;v02428/EN.Certificate.RowMoves326337.m31;v02442/EN.Cer\
      tificate.RowMoves326337.m29;v02442/EN.Certificate.RowMoves326337.m30;v02485/EN.Certifica\
      te.RowMoves326337.m31;v02851/EN.Certificate.RowMoves326337.m33;v03008/EN.Certificate.Row\
      Moves326337.m34;v02966/EN.Certificate.RowMoves326337.m34;v02932/EN.Certificate.RowMoves3\
      26337.m34;v02951/EN.Certificate.RowMoves326337.m34;v02827/EN.Certificate.RowMoves326337.\
      m34;v02987/EN.Certificate.RowMoves326337.m34;v02597/EN.Certificate.RowMoves326337.m35;v0\
      2602/EN.Certificate.RowMoves326337.m36;v02560/EN.Certificate.RowMoves326337.m35;v02576/E\
      N.Certificate.RowMoves326337.m35;v02581/EN.Certificate.RowMoves326337.m36;v02615/EN.Cert\
      ificate.RowMoves326337.m35;v03116/EN.Certificate.RowMoves326337.m37;v03205/EN.Certificat\
      e.RowMoves326337.m39;v03169/EN.Certificate.RowMoves326337.m39;v03097/EN.Certificate.RowM\
      oves326337.m39;v03134/EN.Certificate.RowMoves326337.m39;v03155/EN.Certificate.RowMoves32\
      6337.m39;v03184/EN.Certificate.RowMoves326337.m39;v02851/EN.Certificate.RowMoves326337.m\
      42;v02893/EN.Certificate.RowMoves326337.m42;v02796/EN.Certificate.RowMoves326337.m42;v02\
      830/EN.Certificate.RowMoves326337.m42;v02812/EN.Certificate.RowMoves326337.m41;v02872/EN\
      .Certificate.RowMoves326337.m42;v02914/EN.Certificate.RowMoves326337.m42;v03362/EN.Certi\
      ficate.RowMoves326337.m43;v03451/EN.Certificate.RowMoves326337.m45;v03415/EN.Certificate\
      .RowMoves326337.m45;v03343/EN.Certificate.RowMoves326337.m45;v03380/EN.Certificate.RowMo\
      ves326337.m45;v03294/EN.Certificate.RowMoves326337.m45;v03401/EN.Certificate.RowMoves326\
      337.m45;v03430/EN.Certificate.RowMoves326337.m45;v00314/EN.Certificate.RowMoves326337.m0\
      \x3bv00376/EN.Certificate.RowMoves326337.m1;v00282/EN.Certificate.RowMoves326337.m1;v003\
      41/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 116) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 84, Row032From000Claim (indexAfter (n := 116) 32 j) := by
  exact RowCheck326337.sound (fun j : Fin 84 => Row032From000Test (indexAfter (n := 116) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 116, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 116) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03970 v06071;v01154;v03995 v06083;v03983 v06089;v05245 \
      v08666;v05224 v08687;v05259 v08701;v05217 v08659;v05252 v08673;v05231 v08680;v04263 v064\
      19;v04263 v06447;v04257 v06405;v04269 v06426;v04262 v06412;v04262 v06433;v05892 v08924;v\
      05892 v08945;v05903 v08959;v05886 v08911;v05898 v08931;v05891 v08918;v05891 v08938;v0112\
      7;v05104 v09521;v01128;v05076 v09521;v01112;v05069 v09509;v01148;v05090 v09514;v05097 v0\
      9528;v08249 v10362;v08237 v10362;v08263 v10290;v08230 v10356;v08256 v10369;v08270 v10322\
      \x3bv06096 v09632;v06077 v09646;v06071 v09613;v06089 v09625;v06089 v09620;v06102 v09660;\
      v08687 v10631;v08666 v10645;v08701 v10498;v08659 v10624;v08694 v10638;v08680 v10442;v087\
      08 v10589;v05527 v09646;v05506 v09632;v05492 v09613;v05520 v09639;v05499 v09620;v05534 v\
      09653;v08367 v10645;v08353 v10631;v08381 v10498;v08340 v10624;v08374 v10652;v08347 v1044\
      2;v08388 v10547;v06447 v10234;v06419 v10234;v06405 v10217;v06440 v10227;v06433 v10222;v0\
      6412 v10222;v06454 v10241;v08945 v10880;v08924 v10880;v08959 v10808;v08911 v10874;v0895\
      2 v10887;v08938 v10762;v08918 v10762;v08966 v10840;v01126;v01126;v01111;v01147"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03970/EN.Certificate.RowMoves326337.m250 v06071/EN.Certifica\
    te.RowMoves326337.m287;v01154/EN.Certificate.RowMoves326337.m10;v03995/EN.Certificate.RowMoves\
    326337.m250 v06083/EN.Certificate.RowMoves326337.m287;v03983/EN.Certificate.RowMoves326337.m25\
    1 v06089/EN.Certificate.RowMoves326337.m288;v05245/EN.Certificate.RowMoves326337.m252 v08666/E\
    N.Certificate.RowMoves326337.m289;v05224/EN.Certificate.RowMoves326337.m252 v08687/EN.Certific\
    ate.RowMoves326337.m289;v05259/EN.Certificate.RowMoves326337.m252 v08701/EN.Certificate.RowMov\
    es326337.m289;v05217/EN.Certificate.RowMoves326337.m252 v08659/EN.Certificate.RowMoves326337.m\
    289;v05252/EN.Certificate.RowMoves326337.m252 v08673/EN.Certificate.RowMoves326337.m289;v05231\
    /EN.Certificate.RowMoves326337.m252 v08680/EN.Certificate.RowMoves326337.m289;v04263/EN.Certif\
    icate.RowMoves326337.m253 v06419/EN.Certificate.RowMoves326337.m290;v04263/EN.Certificate.RowM\
    oves326337.m254 v06447/EN.Certificate.RowMoves326337.m290;v04257/EN.Certificate.RowMoves326337\
    .m255 v06405/EN.Certificate.RowMoves326337.m290;v04269/EN.Certificate.RowMoves326337.m255 v064\
    26/EN.Certificate.RowMoves326337.m290;v04262/EN.Certificate.RowMoves326337.m255 v06412/EN.Cert\
    ificate.RowMoves326337.m290;v04262/EN.Certificate.RowMoves326337.m256 v06433/EN.Certificate.Ro\
    wMoves326337.m290;v05892/EN.Certificate.RowMoves326337.m257 v08924/EN.Certificate.RowMoves3263\
    37.m291;v05892/EN.Certificate.RowMoves326337.m258 v08945/EN.Certificate.RowMoves326337.m291;v0\
    5903/EN.Certificate.RowMoves326337.m259 v08959/EN.Certificate.RowMoves326337.m291;v05886/EN.Ce\
    rtificate.RowMoves326337.m259 v08911/EN.Certificate.RowMoves326337.m291;v05898/EN.Certificate.\
    RowMoves326337.m259 v08931/EN.Certificate.RowMoves326337.m291;v05891/EN.Certificate.RowMoves32\
    6337.m259 v08918/EN.Certificate.RowMoves326337.m291;v05891/EN.Certificate.RowMoves326337.m260 \
    v08938/EN.Certificate.RowMoves326337.m291;v01127/EN.Certificate.RowMoves326337.m10;v05104/EN.C\
    ertificate.RowMoves326337.m267 v09521/EN.Certificate.RowMoves326337.m293;v01128/EN.Certificate\
    .RowMoves326337.m11;v05076/EN.Certificate.RowMoves326337.m267 v09521/EN.Certificate.RowMoves32\
    6337.m294;v01112/EN.Certificate.RowMoves326337.m10;v05069/EN.Certificate.RowMoves326337.m267 v\
    09509/EN.Certificate.RowMoves326337.m293;v01148/EN.Certificate.RowMoves326337.m10;v05090/EN.Ce\
    rtificate.RowMoves326337.m267 v09514/EN.Certificate.RowMoves326337.m293;v05097/EN.Certificate.\
    RowMoves326337.m267 v09528/EN.Certificate.RowMoves326337.m294;v08249/EN.Certificate.RowMoves32\
    6337.m269 v10362/EN.Certificate.RowMoves326337.m295;v08237/EN.Certificate.RowMoves326337.m269 \
    v10362/EN.Certificate.RowMoves326337.m296;v08263/EN.Certificate.RowMoves326337.m269 v10290/EN.\
    Certificate.RowMoves326337.m295;v08230/EN.Certificate.RowMoves326337.m269 v10356/EN.Certificat\
    e.RowMoves326337.m295;v08256/EN.Certificate.RowMoves326337.m269 v10369/EN.Certificate.RowMoves\
    326337.m295;v08270/EN.Certificate.RowMoves326337.m269 v10322/EN.Certificate.RowMoves326337.m29\
    6;v06096/EN.Certificate.RowMoves326337.m270 v09632/EN.Certificate.RowMoves326337.m298;v06077/E\
    N.Certificate.RowMoves326337.m270 v09646/EN.Certificate.RowMoves326337.m298;v06071/EN.Certific\
    ate.RowMoves326337.m270 v09613/EN.Certificate.RowMoves326337.m298;v06089/EN.Certificate.RowMov\
    es326337.m270 v09625/EN.Certificate.RowMoves326337.m298;v06089/EN.Certificate.RowMoves326337.m\
    271 v09620/EN.Certificate.RowMoves326337.m298;v06102/EN.Certificate.RowMoves326337.m270 v09660\
    /EN.Certificate.RowMoves326337.m298;v08687/EN.Certificate.RowMoves326337.m272 v10631/EN.Certif\
    icate.RowMoves326337.m299;v08666/EN.Certificate.RowMoves326337.m272 v10645/EN.Certificate.RowM\
    oves326337.m299;v08701/EN.Certificate.RowMoves326337.m272 v10498/EN.Certificate.RowMoves326337\
    .m299;v08659/EN.Certificate.RowMoves326337.m272 v10624/EN.Certificate.RowMoves326337.m299;v086\
    94/EN.Certificate.RowMoves326337.m272 v10638/EN.Certificate.RowMoves326337.m299;v08680/EN.Cert\
    ificate.RowMoves326337.m272 v10442/EN.Certificate.RowMoves326337.m299;v08708/EN.Certificate.Ro\
    wMoves326337.m272 v10589/EN.Certificate.RowMoves326337.m299;v05527/EN.Certificate.RowMoves3263\
    37.m273 v09646/EN.Certificate.RowMoves326337.m307;v05506/EN.Certificate.RowMoves326337.m273 v0\
    9632/EN.Certificate.RowMoves326337.m307;v05492/EN.Certificate.RowMoves326337.m273 v09613/EN.Ce\
    rtificate.RowMoves326337.m307;v05520/EN.Certificate.RowMoves326337.m273 v09639/EN.Certificate.\
    RowMoves326337.m307;v05499/EN.Certificate.RowMoves326337.m273 v09620/EN.Certificate.RowMoves32\
    6337.m307;v05534/EN.Certificate.RowMoves326337.m273 v09653/EN.Certificate.RowMoves326337.m307;\
    v08367/EN.Certificate.RowMoves326337.m274 v10645/EN.Certificate.RowMoves326337.m308;v08353/EN.\
    Certificate.RowMoves326337.m274 v10631/EN.Certificate.RowMoves326337.m308;v08381/EN.Certificat\
    e.RowMoves326337.m274 v10498/EN.Certificate.RowMoves326337.m308;v08340/EN.Certificate.RowMoves\
    326337.m274 v10624/EN.Certificate.RowMoves326337.m308;v08374/EN.Certificate.RowMoves326337.m27\
    4 v10652/EN.Certificate.RowMoves326337.m308;v08347/EN.Certificate.RowMoves326337.m274 v10442/E\
    N.Certificate.RowMoves326337.m308;v08388/EN.Certificate.RowMoves326337.m274 v10547/EN.Certific\
    ate.RowMoves326337.m308;v06447/EN.Certificate.RowMoves326337.m276 v10234/EN.Certificate.RowMov\
    es326337.m313;v06419/EN.Certificate.RowMoves326337.m276 v10234/EN.Certificate.RowMoves326337.m\
    314;v06405/EN.Certificate.RowMoves326337.m276 v10217/EN.Certificate.RowMoves326337.m313;v06440\
    /EN.Certificate.RowMoves326337.m276 v10227/EN.Certificate.RowMoves326337.m313;v06433/EN.Certif\
    icate.RowMoves326337.m276 v10222/EN.Certificate.RowMoves326337.m313;v06412/EN.Certificate.RowM\
    oves326337.m276 v10222/EN.Certificate.RowMoves326337.m314;v06454/EN.Certificate.RowMoves326337\
    .m276 v10241/EN.Certificate.RowMoves326337.m314;v08945/EN.Certificate.RowMoves326337.m277 v108\
    80/EN.Certificate.RowMoves326337.m315;v08924/EN.Certificate.RowMoves326337.m277 v10880/EN.Cert\
    ificate.RowMoves326337.m316;v08959/EN.Certificate.RowMoves326337.m277 v10808/EN.Certificate.Ro\
    wMoves326337.m315;v08911/EN.Certificate.RowMoves326337.m277 v10874/EN.Certificate.RowMoves3263\
    37.m315;v08952/EN.Certificate.RowMoves326337.m277 v10887/EN.Certificate.RowMoves326337.m315;v0\
    8938/EN.Certificate.RowMoves326337.m277 v10762/EN.Certificate.RowMoves326337.m315;v08918/EN.Ce\
    rtificate.RowMoves326337.m277 v10762/EN.Certificate.RowMoves326337.m316;v08966/EN.Certificate.\
    RowMoves326337.m277 v10840/EN.Certificate.RowMoves326337.m316;v01126/EN.Certificate.RowMoves32\
    6337.m10;v01126/EN.Certificate.RowMoves326337.m11;v01111/EN.Certificate.RowMoves326337.m10;v01\
    147/EN.Certificate.RowMoves326337.m10"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 116) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 83, Row033From000Claim (indexAfter (n := 116) 33 j) := by
  exact RowCheck326337.sound (fun j : Fin 83 => Row033From000Test (indexAfter (n := 116) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 116, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 116) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows032From000
end
end
end

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows032From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00410;v01251;v01269;v02078;v02175;v02194;v02078;v02159\
      \x3bv02194;v01570;v01649;v01492;v01629;v01569;v01648;v02317;v02382;v02380;v02317;v02367;\
      v02314;v02380;v00342;v01872;v00433;v01891;v00342;v01872;v00409;v01838;v01854;v02576;v026\
      86;v02670;v02652;v02631;v02707;v02442;v02483;v02442;v02426;v02455;v02467;v02830;v02990;v\
      02969;v02951;v02935;v02848;v03011;v02652;v02686;v02576;v02631;v02670;v02707;v03134;v0325\
      2;v03184;v03134;v03224;v03184;v03240;v02951;v02990;v02830;v02935;v02848;v02969;v03011;v0\
      3380;v03498;v03430;v03380;v03470;v03313;v03430;v03486;v00341;v00432;v00341;v00408"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00410/EN.Certificate.RowMoves326337.m0;v01251/EN.Certi\
      ficate.RowMoves326337.m10;v01269/EN.Certificate.RowMoves326337.m10;v02078/EN.Certificate\
      .RowMoves326337.m12;v02175/EN.Certificate.RowMoves326337.m12;v02194/EN.Certificate.RowMo\
      ves326337.m12;v02078/EN.Certificate.RowMoves326337.m13;v02159/EN.Certificate.RowMoves326\
      337.m12;v02194/EN.Certificate.RowMoves326337.m13;v01570/EN.Certificate.RowMoves326337.m1\
      4;v01649/EN.Certificate.RowMoves326337.m14;v01492/EN.Certificate.RowMoves326337.m15;v016\
      29/EN.Certificate.RowMoves326337.m15;v01569/EN.Certificate.RowMoves326337.m15;v01648/EN.\
      Certificate.RowMoves326337.m15;v02317/EN.Certificate.RowMoves326337.m17;v02382/EN.Certif\
      icate.RowMoves326337.m16;v02380/EN.Certificate.RowMoves326337.m19;v02317/EN.Certificate.\
      RowMoves326337.m20;v02367/EN.Certificate.RowMoves326337.m19;v02314/EN.Certificate.RowMov\
      es326337.m19;v02380/EN.Certificate.RowMoves326337.m21;v00342/EN.Certificate.RowMoves3263\
      37.m0;v01872/EN.Certificate.RowMoves326337.m22;v00433/EN.Certificate.RowMoves326337.m0;v\
      01891/EN.Certificate.RowMoves326337.m22;v00342/EN.Certificate.RowMoves326337.m1;v01872/E\
      N.Certificate.RowMoves326337.m23;v00409/EN.Certificate.RowMoves326337.m0;v01838/EN.Certi\
      ficate.RowMoves326337.m22;v01854/EN.Certificate.RowMoves326337.m22;v02576/EN.Certificate\
      .RowMoves326337.m25;v02686/EN.Certificate.RowMoves326337.m25;v02670/EN.Certificate.RowMo\
      ves326337.m25;v02652/EN.Certificate.RowMoves326337.m25;v02631/EN.Certificate.RowMoves326\
      337.m25;v02707/EN.Certificate.RowMoves326337.m25;v02442/EN.Certificate.RowMoves326337.m2\
      7;v02483/EN.Certificate.RowMoves326337.m27;v02442/EN.Certificate.RowMoves326337.m29;v024\
      26/EN.Certificate.RowMoves326337.m27;v02455/EN.Certificate.RowMoves326337.m27;v02467/EN.\
      Certificate.RowMoves326337.m27;v02830/EN.Certificate.RowMoves326337.m33;v02990/EN.Certif\
      icate.RowMoves326337.m33;v02969/EN.Certificate.RowMoves326337.m33;v02951/EN.Certificate.\
      RowMoves326337.m34;v02935/EN.Certificate.RowMoves326337.m33;v02848/EN.Certificate.RowMov\
      es326337.m34;v03011/EN.Certificate.RowMoves326337.m33;v02652/EN.Certificate.RowMoves3263\
      37.m35;v02686/EN.Certificate.RowMoves326337.m35;v02576/EN.Certificate.RowMoves326337.m35\
      \x3bv02631/EN.Certificate.RowMoves326337.m35;v02670/EN.Certificate.RowMoves326337.m35;v0\
      2707/EN.Certificate.RowMoves326337.m35;v03134/EN.Certificate.RowMoves326337.m37;v03252/E\
      N.Certificate.RowMoves326337.m37;v03184/EN.Certificate.RowMoves326337.m38;v03134/EN.Cert\
      ificate.RowMoves326337.m39;v03224/EN.Certificate.RowMoves326337.m37;v03184/EN.Certificat\
      e.RowMoves326337.m40;v03240/EN.Certificate.RowMoves326337.m37;v02951/EN.Certificate.RowM\
      oves326337.m41;v02990/EN.Certificate.RowMoves326337.m42;v02830/EN.Certificate.RowMoves32\
      6337.m42;v02935/EN.Certificate.RowMoves326337.m42;v02848/EN.Certificate.RowMoves326337.m\
      41;v02969/EN.Certificate.RowMoves326337.m42;v03011/EN.Certificate.RowMoves326337.m42;v03\
      380/EN.Certificate.RowMoves326337.m43;v03498/EN.Certificate.RowMoves326337.m43;v03430/EN\
      .Certificate.RowMoves326337.m44;v03380/EN.Certificate.RowMoves326337.m45;v03470/EN.Certi\
      ficate.RowMoves326337.m43;v03313/EN.Certificate.RowMoves326337.m43;v03430/EN.Certificate\
      .RowMoves326337.m46;v03486/EN.Certificate.RowMoves326337.m43;v00341/EN.Certificate.RowMo\
      ves326337.m0;v00432/EN.Certificate.RowMoves326337.m0;v00341/EN.Certificate.RowMoves32633\
      7.m1;v00408/EN.Certificate.RowMoves326337.m0"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 034 from column 000. -/
def Row034From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 116) : Prop := Row034From000Test j = true

theorem Row034From000Tail : ∀ j : Fin 82, Row034From000Claim (indexAfter (n := 116) 34 j) := by
  exact RowCheck326337.sound (fun j : Fin 82 => Row034From000Test (indexAfter (n := 116) 34 j))
    (by checked_rfl)

theorem Row034From000Check : ∀ j : Fin 116, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 116) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04065 v06139;v04047 v06145;v05378 v08722;v05294 v0877\
      8;v05399 v08792;v05252 v08673;v05392 v08764;v05329 v08771;v04289 v06517;v04305 v06573;v0\
      4269 v06426;v04311 v06552;v04288 v06475;v04304 v06559;v05922 v08979;v05938 v09017;v0596\
      1 v09017;v05898 v08931;v05951 v09005;v05921 v08931;v05937 v09011;v01190;v05188 v09542;v0\
      1225;v05125 v09554;v01148;v05090 v09514;v01245;v05174 v09535;v05181 v09568;v08304 v10383\
      \x3bv08265 v10395;v08323 v10303;v08256 v10369;v08316 v10402;v08328 v10350;v06177 v09674;\
      v06120 v09686;v06089 v09625;v06164 v09667;v06171 v09633;v06184 v09700;v08848 v10666;v087\
      43 v10694;v08876 v10512;v08694 v10638;v08869 v10687;v08820 v10456;v08883 v10603;v05653 v\
      09714;v05597 v09694;v05520 v09639;v05646 v09707;v05562 v09654;v05660 v09721;v08448 v1071\
      5;v08414 v10680;v08461 v10526;v08374 v10652;v08468 v10722;v08388 v10470;v08475 v10575;v0\
      6622 v10255;v06531 v10265;v06440 v10227;v06615 v10248;v06594 v10235;v06489 v10242;v0662\
      9 v10272;v09058 v10901;v08998 v10913;v09071 v10821;v08952 v10887;v09078 v10920;v09044 v1\
      0776;v08966 v10790;v09085 v10868;v01189;v01223;v01147;v01244"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04065/EN.Certificate.RowMoves326337.m250 v06139/EN.Certifi\
    cate.RowMoves326337.m287;v04047/EN.Certificate.RowMoves326337.m251 v06145/EN.Certificate.RowMo\
    ves326337.m288;v05378/EN.Certificate.RowMoves326337.m252 v08722/EN.Certificate.RowMoves326337.\
    m289;v05294/EN.Certificate.RowMoves326337.m252 v08778/EN.Certificate.RowMoves326337.m289;v0539\
    9/EN.Certificate.RowMoves326337.m252 v08792/EN.Certificate.RowMoves326337.m289;v05252/EN.Certi\
    ficate.RowMoves326337.m252 v08673/EN.Certificate.RowMoves326337.m289;v05392/EN.Certificate.Row\
    Moves326337.m252 v08764/EN.Certificate.RowMoves326337.m289;v05329/EN.Certificate.RowMoves32633\
    7.m252 v08771/EN.Certificate.RowMoves326337.m289;v04289/EN.Certificate.RowMoves326337.m253 v06\
    517/EN.Certificate.RowMoves326337.m290;v04305/EN.Certificate.RowMoves326337.m254 v06573/EN.Cer\
    tificate.RowMoves326337.m290;v04269/EN.Certificate.RowMoves326337.m255 v06426/EN.Certificate.R\
    owMoves326337.m290;v04311/EN.Certificate.RowMoves326337.m255 v06552/EN.Certificate.RowMoves326\
    337.m290;v04288/EN.Certificate.RowMoves326337.m255 v06475/EN.Certificate.RowMoves326337.m290;v\
    04304/EN.Certificate.RowMoves326337.m256 v06559/EN.Certificate.RowMoves326337.m290;v05922/EN.C\
    ertificate.RowMoves326337.m257 v08979/EN.Certificate.RowMoves326337.m291;v05938/EN.Certificate\
    .RowMoves326337.m258 v09017/EN.Certificate.RowMoves326337.m291;v05961/EN.Certificate.RowMoves3\
    26337.m259 v09017/EN.Certificate.RowMoves326337.m292;v05898/EN.Certificate.RowMoves326337.m25\
    9 v08931/EN.Certificate.RowMoves326337.m291;v05951/EN.Certificate.RowMoves326337.m259 v09005/E\
    N.Certificate.RowMoves326337.m291;v05921/EN.Certificate.RowMoves326337.m259 v08931/EN.Certific\
    ate.RowMoves326337.m292;v05937/EN.Certificate.RowMoves326337.m260 v09011/EN.Certificate.RowMov\
    es326337.m291;v01190/EN.Certificate.RowMoves326337.m10;v05188/EN.Certificate.RowMoves326337.m2\
    67 v09542/EN.Certificate.RowMoves326337.m293;v01225/EN.Certificate.RowMoves326337.m11;v05125/E\
    N.Certificate.RowMoves326337.m267 v09554/EN.Certificate.RowMoves326337.m293;v01148/EN.Certific\
    ate.RowMoves326337.m10;v05090/EN.Certificate.RowMoves326337.m267 v09514/EN.Certificate.RowMove\
    s326337.m293;v01245/EN.Certificate.RowMoves326337.m10;v05174/EN.Certificate.RowMoves326337.m26\
    7 v09535/EN.Certificate.RowMoves326337.m293;v05181/EN.Certificate.RowMoves326337.m267 v09568/E\
    N.Certificate.RowMoves326337.m293;v08304/EN.Certificate.RowMoves326337.m269 v10383/EN.Certific\
    ate.RowMoves326337.m295;v08265/EN.Certificate.RowMoves326337.m268 v10395/EN.Certificate.RowMov\
    es326337.m296;v08323/EN.Certificate.RowMoves326337.m269 v10303/EN.Certificate.RowMoves326337.m\
    295;v08256/EN.Certificate.RowMoves326337.m269 v10369/EN.Certificate.RowMoves326337.m295;v08316\
    /EN.Certificate.RowMoves326337.m269 v10402/EN.Certificate.RowMoves326337.m295;v08328/EN.Certif\
    icate.RowMoves326337.m269 v10350/EN.Certificate.RowMoves326337.m296;v06177/EN.Certificate.RowM\
    oves326337.m270 v09674/EN.Certificate.RowMoves326337.m298;v06120/EN.Certificate.RowMoves326337\
    .m270 v09686/EN.Certificate.RowMoves326337.m298;v06089/EN.Certificate.RowMoves326337.m270 v096\
    25/EN.Certificate.RowMoves326337.m298;v06164/EN.Certificate.RowMoves326337.m270 v09667/EN.Cert\
    ificate.RowMoves326337.m298;v06171/EN.Certificate.RowMoves326337.m270 v09633/EN.Certificate.Ro\
    wMoves326337.m297;v06184/EN.Certificate.RowMoves326337.m270 v09700/EN.Certificate.RowMoves3263\
    37.m298;v08848/EN.Certificate.RowMoves326337.m272 v10666/EN.Certificate.RowMoves326337.m299;v0\
    8743/EN.Certificate.RowMoves326337.m272 v10694/EN.Certificate.RowMoves326337.m299;v08876/EN.Ce\
    rtificate.RowMoves326337.m272 v10512/EN.Certificate.RowMoves326337.m299;v08694/EN.Certificate.\
    RowMoves326337.m272 v10638/EN.Certificate.RowMoves326337.m299;v08869/EN.Certificate.RowMoves32\
    6337.m272 v10687/EN.Certificate.RowMoves326337.m299;v08820/EN.Certificate.RowMoves326337.m272 \
    v10456/EN.Certificate.RowMoves326337.m299;v08883/EN.Certificate.RowMoves326337.m272 v10603/EN.\
    Certificate.RowMoves326337.m299;v05653/EN.Certificate.RowMoves326337.m273 v09714/EN.Certificat\
    e.RowMoves326337.m307;v05597/EN.Certificate.RowMoves326337.m273 v09694/EN.Certificate.RowMoves\
    326337.m306;v05520/EN.Certificate.RowMoves326337.m273 v09639/EN.Certificate.RowMoves326337.m30\
    7;v05646/EN.Certificate.RowMoves326337.m273 v09707/EN.Certificate.RowMoves326337.m307;v05562/E\
    N.Certificate.RowMoves326337.m273 v09654/EN.Certificate.RowMoves326337.m306;v05660/EN.Certific\
    ate.RowMoves326337.m273 v09721/EN.Certificate.RowMoves326337.m307;v08448/EN.Certificate.RowMov\
    es326337.m274 v10715/EN.Certificate.RowMoves326337.m308;v08414/EN.Certificate.RowMoves326337.m\
    274 v10680/EN.Certificate.RowMoves326337.m308;v08461/EN.Certificate.RowMoves326337.m275 v10526\
    /EN.Certificate.RowMoves326337.m308;v08374/EN.Certificate.RowMoves326337.m274 v10652/EN.Certif\
    icate.RowMoves326337.m308;v08468/EN.Certificate.RowMoves326337.m274 v10722/EN.Certificate.RowM\
    oves326337.m308;v08388/EN.Certificate.RowMoves326337.m275 v10470/EN.Certificate.RowMoves326337\
    .m308;v08475/EN.Certificate.RowMoves326337.m274 v10575/EN.Certificate.RowMoves326337.m308;v066\
    22/EN.Certificate.RowMoves326337.m276 v10255/EN.Certificate.RowMoves326337.m313;v06531/EN.Cert\
    ificate.RowMoves326337.m276 v10265/EN.Certificate.RowMoves326337.m313;v06440/EN.Certificate.Ro\
    wMoves326337.m276 v10227/EN.Certificate.RowMoves326337.m313;v06615/EN.Certificate.RowMoves3263\
    37.m276 v10248/EN.Certificate.RowMoves326337.m313;v06594/EN.Certificate.RowMoves326337.m276 v1\
    0235/EN.Certificate.RowMoves326337.m311;v06489/EN.Certificate.RowMoves326337.m276 v10242/EN.Ce\
    rtificate.RowMoves326337.m312;v06629/EN.Certificate.RowMoves326337.m276 v10272/EN.Certificate.\
    RowMoves326337.m313;v09058/EN.Certificate.RowMoves326337.m277 v10901/EN.Certificate.RowMoves32\
    6337.m315;v08998/EN.Certificate.RowMoves326337.m277 v10913/EN.Certificate.RowMoves326337.m316;\
    v09071/EN.Certificate.RowMoves326337.m278 v10821/EN.Certificate.RowMoves326337.m315;v08952/EN.\
    Certificate.RowMoves326337.m277 v10887/EN.Certificate.RowMoves326337.m315;v09078/EN.Certificat\
    e.RowMoves326337.m277 v10920/EN.Certificate.RowMoves326337.m315;v09044/EN.Certificate.RowMoves\
    326337.m277 v10776/EN.Certificate.RowMoves326337.m315;v08966/EN.Certificate.RowMoves326337.m27\
    8 v10790/EN.Certificate.RowMoves326337.m316;v09085/EN.Certificate.RowMoves326337.m277 v10868/E\
    N.Certificate.RowMoves326337.m316;v01189/EN.Certificate.RowMoves326337.m10;v01223/EN.Certifica\
    te.RowMoves326337.m11;v01147/EN.Certificate.RowMoves326337.m10;v01244/EN.Certificate.RowMoves3\
    26337.m10"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 035 from column 000. -/
def Row035From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 116) : Prop := Row035From000Test j = true

theorem Row035From000Tail : ∀ j : Fin 81, Row035From000Claim (indexAfter (n := 116) 35 j) := by
  exact RowCheck326337.sound (fun j : Fin 81 => Row035From000Test (indexAfter (n := 116) 35 j))
    (by checked_rfl)

theorem Row035From000Check : ∀ j : Fin 116, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 116) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows032From000
end
end
end

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows032From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04033 v06171;v05350 v08743;v05280 v08848;v05364 v08876;v0\
    5238 v08694;v05357 v08785;v05315 v08820;v04305 v06531;v04289 v06622;v04269 v06440;v04316 v0656\
    6;v04304 v06489;v04288 v06594;v05938 v08998;v05922 v09058;v05961 v09071;v05898 v08952;v05956 v\
    09024;v05937 v08966;v05921 v09044;v01224;v05167 v09554;v01191;v05118 v09542;v01149;v05083 v095\
    14;v01264;v05153 v09549;v05160 v09561;v08282 v10395;v08244 v10383;v08289 v10303;v08242 v10369;\
    v08287 v10408;v08294 v10336;v06152 v09694;v06114 v09714;v06083 v09639;v06145 v09679;v06145 v09\
    654;v06158 v09726;v08778 v10680;v08722 v10715;v08792 v10526;v08673 v10652;v08785 v10701;v0877\
    1 v10470;v08799 v10617;v05632 v09686;v05590 v09674;v05513 v09625;v05625 v09679;v05555 v09633;v\
    05639 v09693;v08427 v10694;v08401 v10666;v08427 v10512;v08360 v10638;v08434 v10701;v08360 v104\
    56;v08434 v10561;v06573 v10265;v06517 v10255;v06426 v10227;v06566 v10260;v06559 v10242;v06475 \
    v10235;v06580 v10267;v09017 v10913;v08979 v10901;v09017 v10821;v08931 v10887;v09024 v10926;v09\
    011 v10790;v08931 v10776;v09024 v10854;v01223;v01189;v01147;v01263"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04033/EN.Certificate.RowMoves326337.m250 v06171/EN.Certif\
    icate.RowMoves326337.m287;v05350/EN.Certificate.RowMoves326337.m252 v08743/EN.Certificate.RowM\
    oves326337.m289;v05280/EN.Certificate.RowMoves326337.m252 v08848/EN.Certificate.RowMoves326337\
    .m289;v05364/EN.Certificate.RowMoves326337.m252 v08876/EN.Certificate.RowMoves326337.m289;v052\
    38/EN.Certificate.RowMoves326337.m252 v08694/EN.Certificate.RowMoves326337.m289;v05357/EN.Cert\
    ificate.RowMoves326337.m252 v08785/EN.Certificate.RowMoves326337.m289;v05315/EN.Certificate.Ro\
    wMoves326337.m252 v08820/EN.Certificate.RowMoves326337.m289;v04305/EN.Certificate.RowMoves3263\
    37.m253 v06531/EN.Certificate.RowMoves326337.m290;v04289/EN.Certificate.RowMoves326337.m254 v0\
    6622/EN.Certificate.RowMoves326337.m290;v04269/EN.Certificate.RowMoves326337.m256 v06440/EN.Ce\
    rtificate.RowMoves326337.m290;v04316/EN.Certificate.RowMoves326337.m255 v06566/EN.Certificate.\
    RowMoves326337.m290;v04304/EN.Certificate.RowMoves326337.m255 v06489/EN.Certificate.RowMoves32\
    6337.m290;v04288/EN.Certificate.RowMoves326337.m256 v06594/EN.Certificate.RowMoves326337.m290;\
    v05938/EN.Certificate.RowMoves326337.m257 v08998/EN.Certificate.RowMoves326337.m291;v05922/EN.\
    Certificate.RowMoves326337.m258 v09058/EN.Certificate.RowMoves326337.m291;v05961/EN.Certificat\
    e.RowMoves326337.m260 v09071/EN.Certificate.RowMoves326337.m292;v05898/EN.Certificate.RowMoves\
    326337.m260 v08952/EN.Certificate.RowMoves326337.m291;v05956/EN.Certificate.RowMoves326337.m25\
    9 v09024/EN.Certificate.RowMoves326337.m291;v05937/EN.Certificate.RowMoves326337.m259 v08966/E\
    N.Certificate.RowMoves326337.m292;v05921/EN.Certificate.RowMoves326337.m260 v09044/EN.Certific\
    ate.RowMoves326337.m291;v01224/EN.Certificate.RowMoves326337.m10;v05167/EN.Certificate.RowMove\
    s326337.m267 v09554/EN.Certificate.RowMoves326337.m294;v01191/EN.Certificate.RowMoves326337.m1\
    1;v05118/EN.Certificate.RowMoves326337.m267 v09542/EN.Certificate.RowMoves326337.m294;v01149/E\
    N.Certificate.RowMoves326337.m11;v05083/EN.Certificate.RowMoves326337.m267 v09514/EN.Certifica\
    te.RowMoves326337.m294;v01264/EN.Certificate.RowMoves326337.m10;v05153/EN.Certificate.RowMoves\
    326337.m267 v09549/EN.Certificate.RowMoves326337.m293;v05160/EN.Certificate.RowMoves326337.m26\
    7 v09561/EN.Certificate.RowMoves326337.m294;v08282/EN.Certificate.RowMoves326337.m269 v10395/E\
    N.Certificate.RowMoves326337.m295;v08244/EN.Certificate.RowMoves326337.m268 v10383/EN.Certific\
    ate.RowMoves326337.m296;v08289/EN.Certificate.RowMoves326337.m268 v10303/EN.Certificate.RowMov\
    es326337.m296;v08242/EN.Certificate.RowMoves326337.m269 v10369/EN.Certificate.RowMoves326337.m\
    296;v08287/EN.Certificate.RowMoves326337.m269 v10408/EN.Certificate.RowMoves326337.m295;v08294\
    /EN.Certificate.RowMoves326337.m269 v10336/EN.Certificate.RowMoves326337.m296;v06152/EN.Certif\
    icate.RowMoves326337.m270 v09694/EN.Certificate.RowMoves326337.m297;v06114/EN.Certificate.RowM\
    oves326337.m270 v09714/EN.Certificate.RowMoves326337.m298;v06083/EN.Certificate.RowMoves326337\
    .m270 v09639/EN.Certificate.RowMoves326337.m298;v06145/EN.Certificate.RowMoves326337.m270 v096\
    79/EN.Certificate.RowMoves326337.m298;v06145/EN.Certificate.RowMoves326337.m271 v09654/EN.Cert\
    ificate.RowMoves326337.m297;v06158/EN.Certificate.RowMoves326337.m270 v09726/EN.Certificate.Ro\
    wMoves326337.m298;v08778/EN.Certificate.RowMoves326337.m272 v10680/EN.Certificate.RowMoves3263\
    37.m299;v08722/EN.Certificate.RowMoves326337.m272 v10715/EN.Certificate.RowMoves326337.m299;v0\
    8792/EN.Certificate.RowMoves326337.m272 v10526/EN.Certificate.RowMoves326337.m299;v08673/EN.Ce\
    rtificate.RowMoves326337.m272 v10652/EN.Certificate.RowMoves326337.m299;v08785/EN.Certificate.\
    RowMoves326337.m272 v10701/EN.Certificate.RowMoves326337.m299;v08771/EN.Certificate.RowMoves32\
    6337.m272 v10470/EN.Certificate.RowMoves326337.m299;v08799/EN.Certificate.RowMoves326337.m272 \
    v10617/EN.Certificate.RowMoves326337.m299;v05632/EN.Certificate.RowMoves326337.m273 v09686/EN.\
    Certificate.RowMoves326337.m307;v05590/EN.Certificate.RowMoves326337.m273 v09674/EN.Certificat\
    e.RowMoves326337.m307;v05513/EN.Certificate.RowMoves326337.m273 v09625/EN.Certificate.RowMoves\
    326337.m307;v05625/EN.Certificate.RowMoves326337.m273 v09679/EN.Certificate.RowMoves326337.m30\
    7;v05555/EN.Certificate.RowMoves326337.m273 v09633/EN.Certificate.RowMoves326337.m306;v05639/E\
    N.Certificate.RowMoves326337.m273 v09693/EN.Certificate.RowMoves326337.m307;v08427/EN.Certific\
    ate.RowMoves326337.m274 v10694/EN.Certificate.RowMoves326337.m308;v08401/EN.Certificate.RowMov\
    es326337.m274 v10666/EN.Certificate.RowMoves326337.m308;v08427/EN.Certificate.RowMoves326337.m\
    275 v10512/EN.Certificate.RowMoves326337.m308;v08360/EN.Certificate.RowMoves326337.m274 v10638\
    /EN.Certificate.RowMoves326337.m308;v08434/EN.Certificate.RowMoves326337.m274 v10701/EN.Certif\
    icate.RowMoves326337.m308;v08360/EN.Certificate.RowMoves326337.m275 v10456/EN.Certificate.RowM\
    oves326337.m308;v08434/EN.Certificate.RowMoves326337.m275 v10561/EN.Certificate.RowMoves326337\
    .m308;v06573/EN.Certificate.RowMoves326337.m276 v10265/EN.Certificate.RowMoves326337.m314;v065\
    17/EN.Certificate.RowMoves326337.m276 v10255/EN.Certificate.RowMoves326337.m314;v06426/EN.Cert\
    ificate.RowMoves326337.m276 v10227/EN.Certificate.RowMoves326337.m314;v06566/EN.Certificate.Ro\
    wMoves326337.m276 v10260/EN.Certificate.RowMoves326337.m313;v06559/EN.Certificate.RowMoves3263\
    37.m276 v10242/EN.Certificate.RowMoves326337.m311;v06475/EN.Certificate.RowMoves326337.m276 v1\
    0235/EN.Certificate.RowMoves326337.m312;v06580/EN.Certificate.RowMoves326337.m276 v10267/EN.Ce\
    rtificate.RowMoves326337.m310;v09017/EN.Certificate.RowMoves326337.m277 v10913/EN.Certificate.\
    RowMoves326337.m315;v08979/EN.Certificate.RowMoves326337.m277 v10901/EN.Certificate.RowMoves32\
    6337.m316;v09017/EN.Certificate.RowMoves326337.m278 v10821/EN.Certificate.RowMoves326337.m316;\
    v08931/EN.Certificate.RowMoves326337.m277 v10887/EN.Certificate.RowMoves326337.m316;v09024/EN.\
    Certificate.RowMoves326337.m277 v10926/EN.Certificate.RowMoves326337.m315;v09011/EN.Certificat\
    e.RowMoves326337.m277 v10790/EN.Certificate.RowMoves326337.m315;v08931/EN.Certificate.RowMoves\
    326337.m278 v10776/EN.Certificate.RowMoves326337.m316;v09024/EN.Certificate.RowMoves326337.m27\
    8 v10854/EN.Certificate.RowMoves326337.m316;v01223/EN.Certificate.RowMoves326337.m10;v01189/EN\
    .Certificate.RowMoves326337.m11;v01147/EN.Certificate.RowMoves326337.m11;v01263/EN.Certificate\
    .RowMoves326337.m10"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 116) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 80, Row036From000Claim (indexAfter (n := 116) 36 j) := by
  exact RowCheck326337.sound (fun j : Fin 80 => Row036From000Test (indexAfter (n := 116) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 116, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 116) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07502 v12023;v07484 v12040;v07509 v12047;v07514 v12\
      028;v07527 v12034;v07521 v12054;v06463 v09220;v06484 v09247;v06414 v09187;v06477 v09233;\
      v06470 v09226;v06498 v09254;v08913 v12141;v08940 v12160;v08947 v12160;v08919 v12147;v089\
      33 v12153;v08926 v12147;v08961 v12172;v02039;v08621 v12749;v02097;v08607 v12792;v02056;v\
      08634 v12755;v02076;v08561 v12762;v08587 v12776;v09861 v13462;v09812 v13509;v09868 v1348\
      2;v09882 v13469;v09896 v13476;v09903 v13495;v12376 v12877;v12393 v12925;v12381 v12883;v1\
      2345 v12890;v12345 v12839;v12387 v12904;v12649 v13665;v12599 v13712;v12656 v13685;v1265\
      4 v13672;v12661 v13679;v12597 v13632;v12668 v13698;v09986 v13521;v09832 v13554;v09881 v1\
      3467;v10000 v13528;v09923 v13487;v10007 v13540;v11001 v13969;v10982 v13989;v11007 v13857\
      \x3bv11020 v13975;v11039 v13982;v11025 v13863;v11046 v13943;v12674 v13724;v12619 v13757;\
      v12653 v13670;v12681 v13731;v12603 v13637;v12687 v13690;v12692 v13743;v13419 v14245;v134\
      00 v14265;v13425 v14133;v13423 v14251;v13430 v14258;v13398 v14080;v13435 v14139;v13440 v\
      14219;v02038;v02096;v02055;v02075"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07502/EN.Certificate.RowMoves326337.m317 v12023/EN.\
      Certificate.RowMoves326337.m348;v07484/EN.Certificate.RowMoves326337.m317 v12040/EN.Cert\
      ificate.RowMoves326337.m348;v07509/EN.Certificate.RowMoves326337.m318 v12047/EN.Certific\
      ate.RowMoves326337.m349;v07514/EN.Certificate.RowMoves326337.m319 v12028/EN.Certificate.\
      RowMoves326337.m350;v07527/EN.Certificate.RowMoves326337.m317 v12034/EN.Certificate.RowM\
      oves326337.m348;v07521/EN.Certificate.RowMoves326337.m318 v12054/EN.Certificate.RowMoves\
      326337.m349;v06463/EN.Certificate.RowMoves326337.m321 v09220/EN.Certificate.RowMoves3263\
      37.m352;v06484/EN.Certificate.RowMoves326337.m321 v09247/EN.Certificate.RowMoves326337.m\
      352;v06414/EN.Certificate.RowMoves326337.m321 v09187/EN.Certificate.RowMoves326337.m352;\
      v06477/EN.Certificate.RowMoves326337.m321 v09233/EN.Certificate.RowMoves326337.m352;v064\
      70/EN.Certificate.RowMoves326337.m321 v09226/EN.Certificate.RowMoves326337.m353;v06498/E\
      N.Certificate.RowMoves326337.m321 v09254/EN.Certificate.RowMoves326337.m352;v08913/EN.Ce\
      rtificate.RowMoves326337.m322 v12141/EN.Certificate.RowMoves326337.m354;v08940/EN.Certif\
      icate.RowMoves326337.m322 v12160/EN.Certificate.RowMoves326337.m354;v08947/EN.Certificat\
      e.RowMoves326337.m322 v12160/EN.Certificate.RowMoves326337.m355;v08919/EN.Certificate.Ro\
      wMoves326337.m323 v12147/EN.Certificate.RowMoves326337.m356;v08933/EN.Certificate.RowMov\
      es326337.m322 v12153/EN.Certificate.RowMoves326337.m354;v08926/EN.Certificate.RowMoves32\
      6337.m322 v12147/EN.Certificate.RowMoves326337.m357;v08961/EN.Certificate.RowMoves326337\
      .m322 v12172/EN.Certificate.RowMoves326337.m354;v02039/EN.Certificate.RowMoves326337.m12\
      \x3bv08621/EN.Certificate.RowMoves326337.m324 v12749/EN.Certificate.RowMoves326337.m360;\
      v02097/EN.Certificate.RowMoves326337.m12;v08607/EN.Certificate.RowMoves326337.m324 v1279\
      2/EN.Certificate.RowMoves326337.m360;v02056/EN.Certificate.RowMoves326337.m13;v08634/EN.\
      Certificate.RowMoves326337.m325 v12755/EN.Certificate.RowMoves326337.m362;v02076/EN.Cert\
      ificate.RowMoves326337.m12;v08561/EN.Certificate.RowMoves326337.m324 v12762/EN.Certifica\
      te.RowMoves326337.m360;v08587/EN.Certificate.RowMoves326337.m324 v12776/EN.Certificate.R\
      owMoves326337.m360;v09861/EN.Certificate.RowMoves326337.m326 v13462/EN.Certificate.RowMo\
      ves326337.m364;v09812/EN.Certificate.RowMoves326337.m326 v13509/EN.Certificate.RowMoves3\
      26337.m364;v09868/EN.Certificate.RowMoves326337.m326 v13482/EN.Certificate.RowMoves32633\
      7.m364;v09882/EN.Certificate.RowMoves326337.m326 v13469/EN.Certificate.RowMoves326337.m3\
      64;v09896/EN.Certificate.RowMoves326337.m326 v13476/EN.Certificate.RowMoves326337.m364;v\
      09903/EN.Certificate.RowMoves326337.m326 v13495/EN.Certificate.RowMoves326337.m364;v1237\
      6/EN.Certificate.RowMoves326337.m327 v12877/EN.Certificate.RowMoves326337.m366;v12393/EN\
      .Certificate.RowMoves326337.m327 v12925/EN.Certificate.RowMoves326337.m366;v12381/EN.Cer\
      tificate.RowMoves326337.m329 v12883/EN.Certificate.RowMoves326337.m367;v12345/EN.Certifi\
      cate.RowMoves326337.m327 v12890/EN.Certificate.RowMoves326337.m366;v12345/EN.Certificate\
      .RowMoves326337.m328 v12839/EN.Certificate.RowMoves326337.m366;v12387/EN.Certificate.Row\
      Moves326337.m327 v12904/EN.Certificate.RowMoves326337.m366;v12649/EN.Certificate.RowMove\
      s326337.m332 v13665/EN.Certificate.RowMoves326337.m368;v12599/EN.Certificate.RowMoves326\
      337.m331 v13712/EN.Certificate.RowMoves326337.m368;v12656/EN.Certificate.RowMoves326337.\
      m331 v13685/EN.Certificate.RowMoves326337.m368;v12654/EN.Certificate.RowMoves326337.m33\
      2 v13672/EN.Certificate.RowMoves326337.m368;v12661/EN.Certificate.RowMoves326337.m332 v1\
      3679/EN.Certificate.RowMoves326337.m368;v12597/EN.Certificate.RowMoves326337.m332 v13632\
      /EN.Certificate.RowMoves326337.m368;v12668/EN.Certificate.RowMoves326337.m332 v13698/EN.\
      Certificate.RowMoves326337.m368;v09986/EN.Certificate.RowMoves326337.m333 v13521/EN.Cert\
      ificate.RowMoves326337.m371;v09832/EN.Certificate.RowMoves326337.m333 v13554/EN.Certific\
      ate.RowMoves326337.m371;v09881/EN.Certificate.RowMoves326337.m333 v13467/EN.Certificate.\
      RowMoves326337.m371;v10000/EN.Certificate.RowMoves326337.m333 v13528/EN.Certificate.RowM\
      oves326337.m371;v09923/EN.Certificate.RowMoves326337.m333 v13487/EN.Certificate.RowMoves\
      326337.m370;v10007/EN.Certificate.RowMoves326337.m333 v13540/EN.Certificate.RowMoves3263\
      37.m371;v11001/EN.Certificate.RowMoves326337.m334 v13969/EN.Certificate.RowMoves326337.m\
      372;v10982/EN.Certificate.RowMoves326337.m334 v13989/EN.Certificate.RowMoves326337.m372;\
      v11007/EN.Certificate.RowMoves326337.m334 v13857/EN.Certificate.RowMoves326337.m372;v110\
      20/EN.Certificate.RowMoves326337.m336 v13975/EN.Certificate.RowMoves326337.m373;v11039/E\
      N.Certificate.RowMoves326337.m334 v13982/EN.Certificate.RowMoves326337.m372;v11025/EN.Ce\
      rtificate.RowMoves326337.m337 v13863/EN.Certificate.RowMoves326337.m373;v11046/EN.Certif\
      icate.RowMoves326337.m334 v13943/EN.Certificate.RowMoves326337.m372;v12674/EN.Certificat\
      e.RowMoves326337.m339 v13724/EN.Certificate.RowMoves326337.m375;v12619/EN.Certificate.Ro\
      wMoves326337.m338 v13757/EN.Certificate.RowMoves326337.m375;v12653/EN.Certificate.RowMov\
      es326337.m339 v13670/EN.Certificate.RowMoves326337.m375;v12681/EN.Certificate.RowMoves32\
      6337.m339 v13731/EN.Certificate.RowMoves326337.m375;v12603/EN.Certificate.RowMoves326337\
      .m339 v13637/EN.Certificate.RowMoves326337.m375;v12687/EN.Certificate.RowMoves326337.m33\
      9 v13690/EN.Certificate.RowMoves326337.m374;v12692/EN.Certificate.RowMoves326337.m339 v1\
      3743/EN.Certificate.RowMoves326337.m375;v13419/EN.Certificate.RowMoves326337.m344 v14245\
      /EN.Certificate.RowMoves326337.m376;v13400/EN.Certificate.RowMoves326337.m340 v14265/EN.\
      Certificate.RowMoves326337.m376;v13425/EN.Certificate.RowMoves326337.m340 v14133/EN.Cert\
      ificate.RowMoves326337.m376;v13423/EN.Certificate.RowMoves326337.m346 v14251/EN.Certific\
      ate.RowMoves326337.m377;v13430/EN.Certificate.RowMoves326337.m344 v14258/EN.Certificate.\
      RowMoves326337.m376;v13398/EN.Certificate.RowMoves326337.m344 v14080/EN.Certificate.RowM\
      oves326337.m376;v13435/EN.Certificate.RowMoves326337.m347 v14139/EN.Certificate.RowMoves\
      326337.m377;v13440/EN.Certificate.RowMoves326337.m344 v14219/EN.Certificate.RowMoves3263\
      37.m376;v02038/EN.Certificate.RowMoves326337.m12;v02096/EN.Certificate.RowMoves326337.m1\
      2;v02055/EN.Certificate.RowMoves326337.m13;v02075/EN.Certificate.RowMoves326337.m12"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 116) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 79, Row037From000Claim (indexAfter (n := 116) 37 j) := by
  exact RowCheck326337.sound (fun j : Fin 79 => Row037From000Test (indexAfter (n := 116) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 116, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 116) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows032From000
end
end
end

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows032From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07478 v12087;v07491 v12094;v07483 v12039;v07496 v1\
      2070;v07490 v12093;v06484 v09247;v06589 v09321;v06435 v09206;v06561 v09287;v06526 v09253\
      \x3bv06603 v09327;v08940 v12160;v09032 v12202;v09039 v12208;v08939 v12159;v09012 v12190;\
      v08986 v12171;v09038 v12207;v02097;v08607 v12792;v02209;v08600 v12828;v02093;v08606 v127\
      91;v02172;v08554 v12814;v08580 v12824;v09812 v13509;v09805 v13603;v09819 v13502;v09833 v\
      13556;v09847 v13589;v09854 v13582;v12393 v12925;v12426 v13026;v12392 v12924;v12362 v1295\
      6;v12362 v12870;v12415 v13000;v12599 v13712;v12592 v13806;v12606 v13705;v12620 v13759;v1\
      2638 v13792;v12631 v13653;v12645 v13785;v09832 v13554;v09804 v13602;v09811 v13507;v0984\
      6 v13587;v09818 v13501;v09853 v13581;v10982 v13989;v10975 v14028;v10982 v13878;v10981 v1\
      3988;v10994 v14015;v10981 v13877;v10994 v13955;v12619 v13757;v12591 v13805;v12598 v13710\
      \x3bv12637 v13790;v12630 v13652;v12605 v13704;v12644 v13784;v13400 v14265;v13393 v14304;\
      v13400 v14154;v13399 v14264;v13415 v14291;v13409 v14092;v13399 v14153;v13415 v14231;v020\
      96;v02208;v02092;v02171"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07478/EN.Certificate.RowMoves326337.m319 v12087/EN\
      .Certificate.RowMoves326337.m350;v07491/EN.Certificate.RowMoves326337.m318 v12094/EN.Cer\
      tificate.RowMoves326337.m349;v07483/EN.Certificate.RowMoves326337.m319 v12039/EN.Certifi\
      cate.RowMoves326337.m350;v07496/EN.Certificate.RowMoves326337.m319 v12070/EN.Certificate\
      .RowMoves326337.m350;v07490/EN.Certificate.RowMoves326337.m320 v12093/EN.Certificate.Row\
      Moves326337.m351;v06484/EN.Certificate.RowMoves326337.m321 v09247/EN.Certificate.RowMove\
      s326337.m352;v06589/EN.Certificate.RowMoves326337.m321 v09321/EN.Certificate.RowMoves326\
      337.m352;v06435/EN.Certificate.RowMoves326337.m321 v09206/EN.Certificate.RowMoves326337.\
      m352;v06561/EN.Certificate.RowMoves326337.m321 v09287/EN.Certificate.RowMoves326337.m352\
      \x3bv06526/EN.Certificate.RowMoves326337.m321 v09253/EN.Certificate.RowMoves326337.m353;\
      v06603/EN.Certificate.RowMoves326337.m321 v09327/EN.Certificate.RowMoves326337.m353;v089\
      40/EN.Certificate.RowMoves326337.m322 v12160/EN.Certificate.RowMoves326337.m354;v09032/E\
      N.Certificate.RowMoves326337.m323 v12202/EN.Certificate.RowMoves326337.m356;v09039/EN.Ce\
      rtificate.RowMoves326337.m322 v12208/EN.Certificate.RowMoves326337.m354;v08939/EN.Certif\
      icate.RowMoves326337.m323 v12159/EN.Certificate.RowMoves326337.m356;v09012/EN.Certificat\
      e.RowMoves326337.m323 v12190/EN.Certificate.RowMoves326337.m356;v08986/EN.Certificate.Ro\
      wMoves326337.m323 v12171/EN.Certificate.RowMoves326337.m359;v09038/EN.Certificate.RowMov\
      es326337.m323 v12207/EN.Certificate.RowMoves326337.m358;v02097/EN.Certificate.RowMoves32\
      6337.m12;v08607/EN.Certificate.RowMoves326337.m324 v12792/EN.Certificate.RowMoves326337.\
      m360;v02209/EN.Certificate.RowMoves326337.m13;v08600/EN.Certificate.RowMoves326337.m325 \
      v12828/EN.Certificate.RowMoves326337.m363;v02093/EN.Certificate.RowMoves326337.m13;v0860\
      6/EN.Certificate.RowMoves326337.m325 v12791/EN.Certificate.RowMoves326337.m362;v02172/EN\
      .Certificate.RowMoves326337.m13;v08554/EN.Certificate.RowMoves326337.m325 v12814/EN.Cert\
      ificate.RowMoves326337.m362;v08580/EN.Certificate.RowMoves326337.m325 v12824/EN.Certific\
      ate.RowMoves326337.m363;v09812/EN.Certificate.RowMoves326337.m326 v13509/EN.Certificate.\
      RowMoves326337.m364;v09805/EN.Certificate.RowMoves326337.m326 v13603/EN.Certificate.RowM\
      oves326337.m365;v09819/EN.Certificate.RowMoves326337.m326 v13502/EN.Certificate.RowMoves\
      326337.m365;v09833/EN.Certificate.RowMoves326337.m326 v13556/EN.Certificate.RowMoves3263\
      37.m364;v09847/EN.Certificate.RowMoves326337.m326 v13589/EN.Certificate.RowMoves326337.m\
      364;v09854/EN.Certificate.RowMoves326337.m326 v13582/EN.Certificate.RowMoves326337.m365;\
      v12393/EN.Certificate.RowMoves326337.m327 v12925/EN.Certificate.RowMoves326337.m366;v124\
      26/EN.Certificate.RowMoves326337.m329 v13026/EN.Certificate.RowMoves326337.m367;v12392/E\
      N.Certificate.RowMoves326337.m329 v12924/EN.Certificate.RowMoves326337.m367;v12362/EN.Ce\
      rtificate.RowMoves326337.m329 v12956/EN.Certificate.RowMoves326337.m367;v12362/EN.Certif\
      icate.RowMoves326337.m330 v12870/EN.Certificate.RowMoves326337.m367;v12415/EN.Certificat\
      e.RowMoves326337.m329 v13000/EN.Certificate.RowMoves326337.m367;v12599/EN.Certificate.Ro\
      wMoves326337.m331 v13712/EN.Certificate.RowMoves326337.m368;v12592/EN.Certificate.RowMov\
      es326337.m331 v13806/EN.Certificate.RowMoves326337.m369;v12606/EN.Certificate.RowMoves32\
      6337.m331 v13705/EN.Certificate.RowMoves326337.m369;v12620/EN.Certificate.RowMoves326337\
      .m331 v13759/EN.Certificate.RowMoves326337.m368;v12638/EN.Certificate.RowMoves326337.m33\
      1 v13792/EN.Certificate.RowMoves326337.m368;v12631/EN.Certificate.RowMoves326337.m332 v1\
      3653/EN.Certificate.RowMoves326337.m369;v12645/EN.Certificate.RowMoves326337.m331 v13785\
      /EN.Certificate.RowMoves326337.m369;v09832/EN.Certificate.RowMoves326337.m333 v13554/EN.\
      Certificate.RowMoves326337.m371;v09804/EN.Certificate.RowMoves326337.m333 v13602/EN.Cert\
      ificate.RowMoves326337.m370;v09811/EN.Certificate.RowMoves326337.m333 v13507/EN.Certific\
      ate.RowMoves326337.m371;v09846/EN.Certificate.RowMoves326337.m333 v13587/EN.Certificate.\
      RowMoves326337.m371;v09818/EN.Certificate.RowMoves326337.m333 v13501/EN.Certificate.RowM\
      oves326337.m370;v09853/EN.Certificate.RowMoves326337.m333 v13581/EN.Certificate.RowMoves\
      326337.m370;v10982/EN.Certificate.RowMoves326337.m334 v13989/EN.Certificate.RowMoves3263\
      37.m372;v10975/EN.Certificate.RowMoves326337.m336 v14028/EN.Certificate.RowMoves326337.m\
      373;v10982/EN.Certificate.RowMoves326337.m335 v13878/EN.Certificate.RowMoves326337.m372;\
      v10981/EN.Certificate.RowMoves326337.m336 v13988/EN.Certificate.RowMoves326337.m373;v109\
      94/EN.Certificate.RowMoves326337.m336 v14015/EN.Certificate.RowMoves326337.m373;v10981/E\
      N.Certificate.RowMoves326337.m337 v13877/EN.Certificate.RowMoves326337.m373;v10994/EN.Ce\
      rtificate.RowMoves326337.m337 v13955/EN.Certificate.RowMoves326337.m373;v12619/EN.Certif\
      icate.RowMoves326337.m338 v13757/EN.Certificate.RowMoves326337.m375;v12591/EN.Certificat\
      e.RowMoves326337.m338 v13805/EN.Certificate.RowMoves326337.m374;v12598/EN.Certificate.Ro\
      wMoves326337.m338 v13710/EN.Certificate.RowMoves326337.m375;v12637/EN.Certificate.RowMov\
      es326337.m338 v13790/EN.Certificate.RowMoves326337.m375;v12630/EN.Certificate.RowMoves32\
      6337.m339 v13652/EN.Certificate.RowMoves326337.m374;v12605/EN.Certificate.RowMoves326337\
      .m338 v13704/EN.Certificate.RowMoves326337.m374;v12644/EN.Certificate.RowMoves326337.m33\
      8 v13784/EN.Certificate.RowMoves326337.m374;v13400/EN.Certificate.RowMoves326337.m340 v1\
      4265/EN.Certificate.RowMoves326337.m376;v13393/EN.Certificate.RowMoves326337.m342 v14304\
      /EN.Certificate.RowMoves326337.m377;v13400/EN.Certificate.RowMoves326337.m341 v14154/EN.\
      Certificate.RowMoves326337.m376;v13399/EN.Certificate.RowMoves326337.m342 v14264/EN.Cert\
      ificate.RowMoves326337.m377;v13415/EN.Certificate.RowMoves326337.m342 v14291/EN.Certific\
      ate.RowMoves326337.m377;v13409/EN.Certificate.RowMoves326337.m347 v14092/EN.Certificate.\
      RowMoves326337.m377;v13399/EN.Certificate.RowMoves326337.m343 v14153/EN.Certificate.RowM\
      oves326337.m377;v13415/EN.Certificate.RowMoves326337.m343 v14231/EN.Certificate.RowMoves\
      326337.m377;v02096/EN.Certificate.RowMoves326337.m12;v02208/EN.Certificate.RowMoves32633\
      7.m13;v02092/EN.Certificate.RowMoves326337.m13;v02171/EN.Certificate.RowMoves326337.m13"

/-- The block column at an offset from column 000 in row 038. -/
noncomputable def Row038From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 038 from column 000. -/
def Row038From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 38) (Row038From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row038From000Witnesses[j.val]?.getD []) (Row038From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 038 from column 000. -/
abbrev Row038From000Claim (j : Fin 116) : Prop := Row038From000Test j = true

theorem Row038From000Tail : ∀ j : Fin 78, Row038From000Claim (indexAfter (n := 116) 38 j) := by
  exact RowCheck326337.sound (fun j : Fin 78 => Row038From000Test (indexAfter (n := 116) 38 j))
    (by checked_rfl)

theorem Row038From000Check : ∀ j : Fin 116, 38 ≤ j.val + 0 → Row038From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 38) Row038From000Tail j hupper


theorem Row038From000OK (j : Fin 116) (hupper : 38 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 38).val] = some F ∧
      decodeFlag root block.flags[(Row038From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row038From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row038From000Check j hupper)



/-- The pattern keys and flag relabelings for row 039 starting at column 000. -/
noncomputable def Row039From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07540 v12112;v07520 v12053;v07558 v12077;v07551 v\
      12123;v06505 v09261;v06610 v09334;v06456 v09213;v06582 v09294;v06547 v09267;v06645 v0934\
      0;v08954 v12166;v09046 v12215;v09060 v12215;v08967 v12178;v09026 v12196;v09000 v12178;v0\
      9072 v12220;v02118;v08628 v12783;v02229;v08614 v12792;v02135;v08640 v12787;v02192;v0856\
      8 v12769;v08594 v12776;v09875 v13502;v09826 v13609;v09917 v13509;v09959 v13549;v09973 v1\
      3582;v09980 v13589;v12399 v12911;v12432 v13020;v12404 v12917;v12369 v12950;v12369 v12864\
      \x3bv12421 v12994;v12663 v13705;v12613 v13812;v12684 v13712;v12700 v13752;v12727 v13785;\
      v12636 v13653;v12734 v13792;v09993 v13561;v09839 v13614;v09888 v13514;v10021 v13594;v099\
      30 v13515;v10028 v13595;v11014 v13996;v10988 v14035;v11014 v13885;v11031 v14002;v11064 v\
      14022;v11031 v13891;v11064 v13962;v12706 v13764;v12626 v13817;v12669 v13717;v12731 v1379\
      7;v12642 v13658;v12694 v13718;v12744 v13798;v13432 v14272;v13406 v14311;v13432 v14161;v1\
      3441 v14278;v13457 v14298;v13414 v14099;v13441 v14167;v13457 v14238;v02117;v02228;v02134\
      \x3bv02191"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07540/EN.Certificate.RowMoves326337.m317 v12112/EN.Cer\
    tificate.RowMoves326337.m348;v07520/EN.Certificate.RowMoves326337.m319 v12053/EN.Certificate.R\
    owMoves326337.m350;v07558/EN.Certificate.RowMoves326337.m317 v12077/EN.Certificate.RowMoves326\
    337.m348;v07551/EN.Certificate.RowMoves326337.m320 v12123/EN.Certificate.RowMoves326337.m351;v\
    06505/EN.Certificate.RowMoves326337.m321 v09261/EN.Certificate.RowMoves326337.m352;v06610/EN.C\
    ertificate.RowMoves326337.m321 v09334/EN.Certificate.RowMoves326337.m352;v06456/EN.Certificate\
    .RowMoves326337.m321 v09213/EN.Certificate.RowMoves326337.m352;v06582/EN.Certificate.RowMoves3\
    26337.m321 v09294/EN.Certificate.RowMoves326337.m352;v06547/EN.Certificate.RowMoves326337.m32\
    1 v09267/EN.Certificate.RowMoves326337.m353;v06645/EN.Certificate.RowMoves326337.m321 v09340/E\
    N.Certificate.RowMoves326337.m353;v08954/EN.Certificate.RowMoves326337.m322 v12166/EN.Certific\
    ate.RowMoves326337.m354;v09046/EN.Certificate.RowMoves326337.m322 v12215/EN.Certificate.RowMov\
    es326337.m354;v09060/EN.Certificate.RowMoves326337.m322 v12215/EN.Certificate.RowMoves326337.m\
    355;v08967/EN.Certificate.RowMoves326337.m323 v12178/EN.Certificate.RowMoves326337.m356;v09026\
    /EN.Certificate.RowMoves326337.m322 v12196/EN.Certificate.RowMoves326337.m354;v09000/EN.Certif\
    icate.RowMoves326337.m322 v12178/EN.Certificate.RowMoves326337.m357;v09072/EN.Certificate.RowM\
    oves326337.m323 v12220/EN.Certificate.RowMoves326337.m359;v02118/EN.Certificate.RowMoves326337\
    .m12;v08628/EN.Certificate.RowMoves326337.m324 v12783/EN.Certificate.RowMoves326337.m361;v0222\
    9/EN.Certificate.RowMoves326337.m12;v08614/EN.Certificate.RowMoves326337.m324 v12792/EN.Certif\
    icate.RowMoves326337.m361;v02135/EN.Certificate.RowMoves326337.m13;v08640/EN.Certificate.RowMo\
    ves326337.m325 v12787/EN.Certificate.RowMoves326337.m362;v02192/EN.Certificate.RowMoves326337.\
    m12;v08568/EN.Certificate.RowMoves326337.m324 v12769/EN.Certificate.RowMoves326337.m361;v08594\
    /EN.Certificate.RowMoves326337.m324 v12776/EN.Certificate.RowMoves326337.m361;v09875/EN.Certif\
    icate.RowMoves326337.m326 v13502/EN.Certificate.RowMoves326337.m364;v09826/EN.Certificate.RowM\
    oves326337.m326 v13609/EN.Certificate.RowMoves326337.m364;v09917/EN.Certificate.RowMoves326337\
    .m326 v13509/EN.Certificate.RowMoves326337.m365;v09959/EN.Certificate.RowMoves326337.m326 v135\
    49/EN.Certificate.RowMoves326337.m364;v09973/EN.Certificate.RowMoves326337.m326 v13582/EN.Cert\
    ificate.RowMoves326337.m364;v09980/EN.Certificate.RowMoves326337.m326 v13589/EN.Certificate.Ro\
    wMoves326337.m365;v12399/EN.Certificate.RowMoves326337.m327 v12911/EN.Certificate.RowMoves3263\
    37.m366;v12432/EN.Certificate.RowMoves326337.m327 v13020/EN.Certificate.RowMoves326337.m366;v1\
    2404/EN.Certificate.RowMoves326337.m329 v12917/EN.Certificate.RowMoves326337.m367;v12369/EN.Ce\
    rtificate.RowMoves326337.m327 v12950/EN.Certificate.RowMoves326337.m366;v12369/EN.Certificate.\
    RowMoves326337.m328 v12864/EN.Certificate.RowMoves326337.m366;v12421/EN.Certificate.RowMoves32\
    6337.m327 v12994/EN.Certificate.RowMoves326337.m366;v12663/EN.Certificate.RowMoves326337.m331 \
    v13705/EN.Certificate.RowMoves326337.m368;v12613/EN.Certificate.RowMoves326337.m331 v13812/EN.\
    Certificate.RowMoves326337.m368;v12684/EN.Certificate.RowMoves326337.m331 v13712/EN.Certificat\
    e.RowMoves326337.m369;v12700/EN.Certificate.RowMoves326337.m332 v13752/EN.Certificate.RowMoves\
    326337.m368;v12727/EN.Certificate.RowMoves326337.m332 v13785/EN.Certificate.RowMoves326337.m36\
    8;v12636/EN.Certificate.RowMoves326337.m332 v13653/EN.Certificate.RowMoves326337.m368;v12734/E\
    N.Certificate.RowMoves326337.m331 v13792/EN.Certificate.RowMoves326337.m369;v09993/EN.Certific\
    ate.RowMoves326337.m333 v13561/EN.Certificate.RowMoves326337.m371;v09839/EN.Certificate.RowMov\
    es326337.m333 v13614/EN.Certificate.RowMoves326337.m370;v09888/EN.Certificate.RowMoves326337.m\
    333 v13514/EN.Certificate.RowMoves326337.m371;v10021/EN.Certificate.RowMoves326337.m333 v13594\
    /EN.Certificate.RowMoves326337.m371;v09930/EN.Certificate.RowMoves326337.m333 v13515/EN.Certif\
    icate.RowMoves326337.m370;v10028/EN.Certificate.RowMoves326337.m333 v13595/EN.Certificate.RowM\
    oves326337.m370;v11014/EN.Certificate.RowMoves326337.m334 v13996/EN.Certificate.RowMoves326337\
    .m372;v10988/EN.Certificate.RowMoves326337.m334 v14035/EN.Certificate.RowMoves326337.m372;v110\
    14/EN.Certificate.RowMoves326337.m335 v13885/EN.Certificate.RowMoves326337.m372;v11031/EN.Cert\
    ificate.RowMoves326337.m336 v14002/EN.Certificate.RowMoves326337.m373;v11064/EN.Certificate.Ro\
    wMoves326337.m334 v14022/EN.Certificate.RowMoves326337.m372;v11031/EN.Certificate.RowMoves3263\
    37.m337 v13891/EN.Certificate.RowMoves326337.m373;v11064/EN.Certificate.RowMoves326337.m335 v1\
    3962/EN.Certificate.RowMoves326337.m372;v12706/EN.Certificate.RowMoves326337.m339 v13764/EN.Ce\
    rtificate.RowMoves326337.m375;v12626/EN.Certificate.RowMoves326337.m338 v13817/EN.Certificate.\
    RowMoves326337.m374;v12669/EN.Certificate.RowMoves326337.m338 v13717/EN.Certificate.RowMoves32\
    6337.m375;v12731/EN.Certificate.RowMoves326337.m339 v13797/EN.Certificate.RowMoves326337.m375;\
    v12642/EN.Certificate.RowMoves326337.m339 v13658/EN.Certificate.RowMoves326337.m375;v12694/EN.\
    Certificate.RowMoves326337.m338 v13718/EN.Certificate.RowMoves326337.m374;v12744/EN.Certificat\
    e.RowMoves326337.m339 v13798/EN.Certificate.RowMoves326337.m374;v13432/EN.Certificate.RowMoves\
    326337.m340 v14272/EN.Certificate.RowMoves326337.m376;v13406/EN.Certificate.RowMoves326337.m34\
    0 v14311/EN.Certificate.RowMoves326337.m376;v13432/EN.Certificate.RowMoves326337.m341 v14161/E\
    N.Certificate.RowMoves326337.m376;v13441/EN.Certificate.RowMoves326337.m342 v14278/EN.Certific\
    ate.RowMoves326337.m377;v13457/EN.Certificate.RowMoves326337.m344 v14298/EN.Certificate.RowMov\
    es326337.m376;v13414/EN.Certificate.RowMoves326337.m344 v14099/EN.Certificate.RowMoves326337.m\
    376;v13441/EN.Certificate.RowMoves326337.m343 v14167/EN.Certificate.RowMoves326337.m377;v13457\
    /EN.Certificate.RowMoves326337.m345 v14238/EN.Certificate.RowMoves326337.m376;v02117/EN.Certif\
    icate.RowMoves326337.m12;v02228/EN.Certificate.RowMoves326337.m12;v02134/EN.Certificate.RowMov\
    es326337.m13;v02191/EN.Certificate.RowMoves326337.m12"

/-- The block column at an offset from column 000 in row 039. -/
noncomputable def Row039From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 039 from column 000. -/
def Row039From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 39) (Row039From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row039From000Witnesses[j.val]?.getD []) (Row039From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 039 from column 000. -/
abbrev Row039From000Claim (j : Fin 116) : Prop := Row039From000Test j = true

theorem Row039From000Tail : ∀ j : Fin 77, Row039From000Claim (indexAfter (n := 116) 39 j) := by
  exact RowCheck326337.sound (fun j : Fin 77 => Row039From000Test (indexAfter (n := 116) 39 j))
    (by checked_rfl)

theorem Row039From000Check : ∀ j : Fin 116, 39 ≤ j.val + 0 → Row039From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 39) Row039From000Tail j hupper


theorem Row039From000OK (j : Fin 116) (hupper : 39 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 39).val] = some F ∧
      decodeFlag root block.flags[(Row039From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row039From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row039From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows032From000
end
end
end
