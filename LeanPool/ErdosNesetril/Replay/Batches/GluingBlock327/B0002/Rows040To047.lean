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
namespace EN.Certificate.ReplayGluingRows.Block327.Rows040From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07501 v12022;v07526 v12033;v07508 v12046;v06414 \
      v09187;v06435 v09206;v06407 v09180;v06428 v09193;v06421 v09186;v06449 v09205;v08919 v121\
      47;v08939 v12159;v08960 v12171;v08912 v12140;v08932 v12152;v08925 v12146;v08946 v12158;v\
      02056;v08634 v12755;v02093;v08606 v12791;v02035;v08620 v12748;v02072;v08560 v12761;v0858\
      6 v12775;v09882 v13469;v09833 v13556;v09924 v13488;v09987 v13523;v10001 v13530;v10008 v1\
      3542;v12381 v12883;v12392 v12924;v12375 v12876;v12344 v12889;v12344 v12838;v12386 v12903\
      \x3bv12654 v13672;v12620 v13759;v12688 v13691;v12675 v13726;v12682 v13733;v12604 v13639;\
      v12693 v13745;v09881 v13467;v09811 v13507;v09860 v13460;v09895 v13474;v09867 v13481;v099\
      02 v13493;v11020 v13975;v10981 v13988;v11025 v13864;v11000 v13968;v11038 v13981;v11006 v\
      13856;v11045 v13942;v12653 v13670;v12598 v13710;v12648 v13663;v12660 v13677;v12596 v1363\
      0;v12655 v13684;v12667 v13696;v13423 v14251;v13399 v14264;v13435 v14140;v13418 v14244;v1\
      3429 v14257;v13397 v14079;v13424 v14132;v13439 v14218;v02055;v02092;v02034;v02071"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07501/EN.Certificate.RowMoves326337.m319 v12022/EN.Ce\
    rtificate.RowMoves326337.m350;v07526/EN.Certificate.RowMoves326337.m319 v12033/EN.Certificate.\
    RowMoves326337.m350;v07508/EN.Certificate.RowMoves326337.m320 v12046/EN.Certificate.RowMoves32\
    6337.m351;v06414/EN.Certificate.RowMoves326337.m321 v09187/EN.Certificate.RowMoves326337.m352;\
    v06435/EN.Certificate.RowMoves326337.m321 v09206/EN.Certificate.RowMoves326337.m352;v06407/EN.\
    Certificate.RowMoves326337.m321 v09180/EN.Certificate.RowMoves326337.m353;v06428/EN.Certificat\
    e.RowMoves326337.m321 v09193/EN.Certificate.RowMoves326337.m353;v06421/EN.Certificate.RowMoves\
    326337.m321 v09186/EN.Certificate.RowMoves326337.m353;v06449/EN.Certificate.RowMoves326337.m32\
    1 v09205/EN.Certificate.RowMoves326337.m353;v08919/EN.Certificate.RowMoves326337.m323 v12147/E\
    N.Certificate.RowMoves326337.m356;v08939/EN.Certificate.RowMoves326337.m323 v12159/EN.Certific\
    ate.RowMoves326337.m356;v08960/EN.Certificate.RowMoves326337.m323 v12171/EN.Certificate.RowMov\
    es326337.m358;v08912/EN.Certificate.RowMoves326337.m323 v12140/EN.Certificate.RowMoves326337.m\
    358;v08932/EN.Certificate.RowMoves326337.m323 v12152/EN.Certificate.RowMoves326337.m358;v08925\
    /EN.Certificate.RowMoves326337.m323 v12146/EN.Certificate.RowMoves326337.m359;v08946/EN.Certif\
    icate.RowMoves326337.m323 v12158/EN.Certificate.RowMoves326337.m358;v02056/EN.Certificate.RowM\
    oves326337.m13;v08634/EN.Certificate.RowMoves326337.m325 v12755/EN.Certificate.RowMoves326337.\
    m362;v02093/EN.Certificate.RowMoves326337.m13;v08606/EN.Certificate.RowMoves326337.m325 v12791\
    /EN.Certificate.RowMoves326337.m362;v02035/EN.Certificate.RowMoves326337.m13;v08620/EN.Certifi\
    cate.RowMoves326337.m325 v12748/EN.Certificate.RowMoves326337.m362;v02072/EN.Certificate.RowMo\
    ves326337.m13;v08560/EN.Certificate.RowMoves326337.m325 v12761/EN.Certificate.RowMoves326337.m\
    362;v08586/EN.Certificate.RowMoves326337.m325 v12775/EN.Certificate.RowMoves326337.m362;v09882\
    /EN.Certificate.RowMoves326337.m326 v13469/EN.Certificate.RowMoves326337.m364;v09833/EN.Certif\
    icate.RowMoves326337.m326 v13556/EN.Certificate.RowMoves326337.m364;v09924/EN.Certificate.RowM\
    oves326337.m326 v13488/EN.Certificate.RowMoves326337.m365;v09987/EN.Certificate.RowMoves326337\
    .m326 v13523/EN.Certificate.RowMoves326337.m364;v10001/EN.Certificate.RowMoves326337.m326 v135\
    30/EN.Certificate.RowMoves326337.m364;v10008/EN.Certificate.RowMoves326337.m326 v13542/EN.Cert\
    ificate.RowMoves326337.m364;v12381/EN.Certificate.RowMoves326337.m329 v12883/EN.Certificate.Ro\
    wMoves326337.m367;v12392/EN.Certificate.RowMoves326337.m329 v12924/EN.Certificate.RowMoves3263\
    37.m367;v12375/EN.Certificate.RowMoves326337.m329 v12876/EN.Certificate.RowMoves326337.m367;v1\
    2344/EN.Certificate.RowMoves326337.m329 v12889/EN.Certificate.RowMoves326337.m367;v12344/EN.Ce\
    rtificate.RowMoves326337.m330 v12838/EN.Certificate.RowMoves326337.m367;v12386/EN.Certificate.\
    RowMoves326337.m329 v12903/EN.Certificate.RowMoves326337.m367;v12654/EN.Certificate.RowMoves32\
    6337.m332 v13672/EN.Certificate.RowMoves326337.m368;v12620/EN.Certificate.RowMoves326337.m331 \
    v13759/EN.Certificate.RowMoves326337.m368;v12688/EN.Certificate.RowMoves326337.m332 v13691/EN.\
    Certificate.RowMoves326337.m369;v12675/EN.Certificate.RowMoves326337.m332 v13726/EN.Certificat\
    e.RowMoves326337.m368;v12682/EN.Certificate.RowMoves326337.m332 v13733/EN.Certificate.RowMoves\
    326337.m368;v12604/EN.Certificate.RowMoves326337.m332 v13639/EN.Certificate.RowMoves326337.m36\
    8;v12693/EN.Certificate.RowMoves326337.m332 v13745/EN.Certificate.RowMoves326337.m368;v09881/E\
    N.Certificate.RowMoves326337.m333 v13467/EN.Certificate.RowMoves326337.m371;v09811/EN.Certific\
    ate.RowMoves326337.m333 v13507/EN.Certificate.RowMoves326337.m371;v09860/EN.Certificate.RowMov\
    es326337.m333 v13460/EN.Certificate.RowMoves326337.m371;v09895/EN.Certificate.RowMoves326337.m\
    333 v13474/EN.Certificate.RowMoves326337.m371;v09867/EN.Certificate.RowMoves326337.m333 v13481\
    /EN.Certificate.RowMoves326337.m371;v09902/EN.Certificate.RowMoves326337.m333 v13493/EN.Certif\
    icate.RowMoves326337.m371;v11020/EN.Certificate.RowMoves326337.m336 v13975/EN.Certificate.RowM\
    oves326337.m373;v10981/EN.Certificate.RowMoves326337.m336 v13988/EN.Certificate.RowMoves326337\
    .m373;v11025/EN.Certificate.RowMoves326337.m336 v13864/EN.Certificate.RowMoves326337.m372;v110\
    00/EN.Certificate.RowMoves326337.m336 v13968/EN.Certificate.RowMoves326337.m373;v11038/EN.Cert\
    ificate.RowMoves326337.m336 v13981/EN.Certificate.RowMoves326337.m373;v11006/EN.Certificate.Ro\
    wMoves326337.m336 v13856/EN.Certificate.RowMoves326337.m373;v11045/EN.Certificate.RowMoves3263\
    37.m336 v13942/EN.Certificate.RowMoves326337.m373;v12653/EN.Certificate.RowMoves326337.m339 v1\
    3670/EN.Certificate.RowMoves326337.m375;v12598/EN.Certificate.RowMoves326337.m338 v13710/EN.Ce\
    rtificate.RowMoves326337.m375;v12648/EN.Certificate.RowMoves326337.m339 v13663/EN.Certificate.\
    RowMoves326337.m375;v12660/EN.Certificate.RowMoves326337.m339 v13677/EN.Certificate.RowMoves32\
    6337.m375;v12596/EN.Certificate.RowMoves326337.m339 v13630/EN.Certificate.RowMoves326337.m375;\
    v12655/EN.Certificate.RowMoves326337.m338 v13684/EN.Certificate.RowMoves326337.m375;v12667/EN.\
    Certificate.RowMoves326337.m339 v13696/EN.Certificate.RowMoves326337.m375;v13423/EN.Certificat\
    e.RowMoves326337.m346 v14251/EN.Certificate.RowMoves326337.m377;v13399/EN.Certificate.RowMoves\
    326337.m342 v14264/EN.Certificate.RowMoves326337.m377;v13435/EN.Certificate.RowMoves326337.m34\
    6 v14140/EN.Certificate.RowMoves326337.m376;v13418/EN.Certificate.RowMoves326337.m346 v14244/E\
    N.Certificate.RowMoves326337.m377;v13429/EN.Certificate.RowMoves326337.m346 v14257/EN.Certific\
    ate.RowMoves326337.m377;v13397/EN.Certificate.RowMoves326337.m346 v14079/EN.Certificate.RowMov\
    es326337.m377;v13424/EN.Certificate.RowMoves326337.m342 v14132/EN.Certificate.RowMoves326337.m\
    377;v13439/EN.Certificate.RowMoves326337.m346 v14218/EN.Certificate.RowMoves326337.m377;v02055\
    /EN.Certificate.RowMoves326337.m13;v02092/EN.Certificate.RowMoves326337.m13;v02034/EN.Certific\
    ate.RowMoves326337.m13;v02071/EN.Certificate.RowMoves326337.m13"

/-- The block column at an offset from column 000 in row 040. -/
noncomputable def Row040From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 040 from column 000. -/
def Row040From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 40) (Row040From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row040From000Witnesses[j.val]?.getD []) (Row040From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 040 from column 000. -/
abbrev Row040From000Claim (j : Fin 116) : Prop := Row040From000Test j = true

theorem Row040From000Tail : ∀ j : Fin 76, Row040From000Claim (indexAfter (n := 116) 40 j) := by
  exact RowCheck326337.sound (fun j : Fin 76 => Row040From000Test (indexAfter (n := 116) 40 j))
    (by checked_rfl)

theorem Row040From000Check : ∀ j : Fin 116, 40 ≤ j.val + 0 → Row040From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 40) Row040From000Tail j hupper


theorem Row040From000OK (j : Fin 116) (hupper : 40 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 40).val] = some F ∧
      decodeFlag root block.flags[(Row040From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row040From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row040From000Check j hupper)



/-- The pattern keys and flag relabelings for row 041 starting at column 000. -/
noncomputable def Row041From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07563 v12065;v07557 v12076;v06477 v09233;v0656\
      1 v09287;v06428 v09193;v06554 v09274;v06519 v09232;v06575 v09286;v08933 v12153;v09012 v1\
      2190;v09019 v12190;v08932 v12152;v09006 v12184;v08980 v12152;v09018 v12189;v02076;v0856\
      1 v12762;v02172;v08554 v12814;v02072;v08560 v12761;v02156;v08542 v12798;v08548 v12808;v0\
      9896 v13476;v09847 v13589;v09938 v13495;v10001 v13530;v10036 v13570;v10043 v13576;v1234\
      5 v12890;v12362 v12956;v12344 v12889;v12338 v12931;v12351 v12845;v12356 v12943;v12661 v1\
      3679;v12638 v13792;v12702 v13698;v12682 v13733;v12714 v13773;v12611 v13646;v12721 v13779\
      \x3bv10000 v13528;v09846 v13587;v09895 v13474;v10035 v13568;v09937 v13494;v10042 v13575;\
      v11039 v13982;v10994 v14015;v11046 v13871;v11038 v13981;v11070 v14009;v11045 v13870;v110\
      75 v13949;v12681 v13731;v12637 v13790;v12660 v13677;v12713 v13771;v12610 v13644;v12701 v\
      13697;v12720 v13778;v13430 v14258;v13415 v14291;v13440 v14147;v13429 v14257;v13446 v1428\
      5;v13404 v14086;v13439 v14146;v13452 v14225;v02075;v02171;v02071;v02155"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07563/EN.Certificate.RowMoves326337.m319 v12065\
      /EN.Certificate.RowMoves326337.m350;v07557/EN.Certificate.RowMoves326337.m320 v12076/EN.\
      Certificate.RowMoves326337.m351;v06477/EN.Certificate.RowMoves326337.m321 v09233/EN.Cert\
      ificate.RowMoves326337.m352;v06561/EN.Certificate.RowMoves326337.m321 v09287/EN.Certific\
      ate.RowMoves326337.m352;v06428/EN.Certificate.RowMoves326337.m321 v09193/EN.Certificate.\
      RowMoves326337.m353;v06554/EN.Certificate.RowMoves326337.m321 v09274/EN.Certificate.RowM\
      oves326337.m353;v06519/EN.Certificate.RowMoves326337.m321 v09232/EN.Certificate.RowMoves\
      326337.m353;v06575/EN.Certificate.RowMoves326337.m321 v09286/EN.Certificate.RowMoves3263\
      37.m353;v08933/EN.Certificate.RowMoves326337.m322 v12153/EN.Certificate.RowMoves326337.m\
      354;v09012/EN.Certificate.RowMoves326337.m323 v12190/EN.Certificate.RowMoves326337.m356;\
      v09019/EN.Certificate.RowMoves326337.m322 v12190/EN.Certificate.RowMoves326337.m357;v089\
      32/EN.Certificate.RowMoves326337.m323 v12152/EN.Certificate.RowMoves326337.m358;v09006/E\
      N.Certificate.RowMoves326337.m323 v12184/EN.Certificate.RowMoves326337.m359;v08980/EN.Ce\
      rtificate.RowMoves326337.m323 v12152/EN.Certificate.RowMoves326337.m359;v09018/EN.Certif\
      icate.RowMoves326337.m323 v12189/EN.Certificate.RowMoves326337.m359;v02076/EN.Certificat\
      e.RowMoves326337.m12;v08561/EN.Certificate.RowMoves326337.m324 v12762/EN.Certificate.Row\
      Moves326337.m360;v02172/EN.Certificate.RowMoves326337.m13;v08554/EN.Certificate.RowMoves\
      326337.m325 v12814/EN.Certificate.RowMoves326337.m362;v02072/EN.Certificate.RowMoves3263\
      37.m13;v08560/EN.Certificate.RowMoves326337.m325 v12761/EN.Certificate.RowMoves326337.m3\
      62;v02156/EN.Certificate.RowMoves326337.m13;v08542/EN.Certificate.RowMoves326337.m325 v1\
      2798/EN.Certificate.RowMoves326337.m362;v08548/EN.Certificate.RowMoves326337.m325 v12808\
      /EN.Certificate.RowMoves326337.m362;v09896/EN.Certificate.RowMoves326337.m326 v13476/EN.\
      Certificate.RowMoves326337.m364;v09847/EN.Certificate.RowMoves326337.m326 v13589/EN.Cert\
      ificate.RowMoves326337.m364;v09938/EN.Certificate.RowMoves326337.m326 v13495/EN.Certific\
      ate.RowMoves326337.m365;v10001/EN.Certificate.RowMoves326337.m326 v13530/EN.Certificate.\
      RowMoves326337.m364;v10036/EN.Certificate.RowMoves326337.m326 v13570/EN.Certificate.RowM\
      oves326337.m364;v10043/EN.Certificate.RowMoves326337.m326 v13576/EN.Certificate.RowMoves\
      326337.m364;v12345/EN.Certificate.RowMoves326337.m327 v12890/EN.Certificate.RowMoves3263\
      37.m366;v12362/EN.Certificate.RowMoves326337.m329 v12956/EN.Certificate.RowMoves326337.m\
      367;v12344/EN.Certificate.RowMoves326337.m329 v12889/EN.Certificate.RowMoves326337.m367;\
      v12338/EN.Certificate.RowMoves326337.m329 v12931/EN.Certificate.RowMoves326337.m367;v123\
      51/EN.Certificate.RowMoves326337.m329 v12845/EN.Certificate.RowMoves326337.m367;v12356/E\
      N.Certificate.RowMoves326337.m329 v12943/EN.Certificate.RowMoves326337.m367;v12661/EN.Ce\
      rtificate.RowMoves326337.m332 v13679/EN.Certificate.RowMoves326337.m368;v12638/EN.Certif\
      icate.RowMoves326337.m331 v13792/EN.Certificate.RowMoves326337.m368;v12702/EN.Certificat\
      e.RowMoves326337.m331 v13698/EN.Certificate.RowMoves326337.m369;v12682/EN.Certificate.Ro\
      wMoves326337.m332 v13733/EN.Certificate.RowMoves326337.m368;v12714/EN.Certificate.RowMov\
      es326337.m332 v13773/EN.Certificate.RowMoves326337.m368;v12611/EN.Certificate.RowMoves32\
      6337.m332 v13646/EN.Certificate.RowMoves326337.m368;v12721/EN.Certificate.RowMoves326337\
      .m332 v13779/EN.Certificate.RowMoves326337.m368;v10000/EN.Certificate.RowMoves326337.m33\
      3 v13528/EN.Certificate.RowMoves326337.m371;v09846/EN.Certificate.RowMoves326337.m333 v1\
      3587/EN.Certificate.RowMoves326337.m371;v09895/EN.Certificate.RowMoves326337.m333 v13474\
      /EN.Certificate.RowMoves326337.m371;v10035/EN.Certificate.RowMoves326337.m333 v13568/EN.\
      Certificate.RowMoves326337.m371;v09937/EN.Certificate.RowMoves326337.m333 v13494/EN.Cert\
      ificate.RowMoves326337.m370;v10042/EN.Certificate.RowMoves326337.m333 v13575/EN.Certific\
      ate.RowMoves326337.m371;v11039/EN.Certificate.RowMoves326337.m334 v13982/EN.Certificate.\
      RowMoves326337.m372;v10994/EN.Certificate.RowMoves326337.m336 v14015/EN.Certificate.RowM\
      oves326337.m373;v11046/EN.Certificate.RowMoves326337.m335 v13871/EN.Certificate.RowMoves\
      326337.m372;v11038/EN.Certificate.RowMoves326337.m336 v13981/EN.Certificate.RowMoves3263\
      37.m373;v11070/EN.Certificate.RowMoves326337.m336 v14009/EN.Certificate.RowMoves326337.m\
      373;v11045/EN.Certificate.RowMoves326337.m337 v13870/EN.Certificate.RowMoves326337.m373;\
      v11075/EN.Certificate.RowMoves326337.m336 v13949/EN.Certificate.RowMoves326337.m373;v126\
      81/EN.Certificate.RowMoves326337.m339 v13731/EN.Certificate.RowMoves326337.m375;v12637/E\
      N.Certificate.RowMoves326337.m338 v13790/EN.Certificate.RowMoves326337.m375;v12660/EN.Ce\
      rtificate.RowMoves326337.m339 v13677/EN.Certificate.RowMoves326337.m375;v12713/EN.Certif\
      icate.RowMoves326337.m339 v13771/EN.Certificate.RowMoves326337.m375;v12610/EN.Certificat\
      e.RowMoves326337.m339 v13644/EN.Certificate.RowMoves326337.m375;v12701/EN.Certificate.Ro\
      wMoves326337.m338 v13697/EN.Certificate.RowMoves326337.m374;v12720/EN.Certificate.RowMov\
      es326337.m339 v13778/EN.Certificate.RowMoves326337.m375;v13430/EN.Certificate.RowMoves32\
      6337.m344 v14258/EN.Certificate.RowMoves326337.m376;v13415/EN.Certificate.RowMoves326337\
      .m342 v14291/EN.Certificate.RowMoves326337.m377;v13440/EN.Certificate.RowMoves326337.m34\
      5 v14147/EN.Certificate.RowMoves326337.m376;v13429/EN.Certificate.RowMoves326337.m346 v1\
      4257/EN.Certificate.RowMoves326337.m377;v13446/EN.Certificate.RowMoves326337.m346 v14285\
      /EN.Certificate.RowMoves326337.m377;v13404/EN.Certificate.RowMoves326337.m346 v14086/EN.\
      Certificate.RowMoves326337.m377;v13439/EN.Certificate.RowMoves326337.m347 v14146/EN.Cert\
      ificate.RowMoves326337.m377;v13452/EN.Certificate.RowMoves326337.m347 v14225/EN.Certific\
      ate.RowMoves326337.m377;v02075/EN.Certificate.RowMoves326337.m12;v02171/EN.Certificate.R\
      owMoves326337.m13;v02071/EN.Certificate.RowMoves326337.m13;v02155/EN.Certificate.RowMove\
      s326337.m13"

/-- The block column at an offset from column 000 in row 041. -/
noncomputable def Row041From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 041 from column 000. -/
def Row041From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 41) (Row041From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row041From000Witnesses[j.val]?.getD []) (Row041From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 041 from column 000. -/
abbrev Row041From000Claim (j : Fin 116) : Prop := Row041From000Test j = true

theorem Row041From000Tail : ∀ j : Fin 75, Row041From000Claim (indexAfter (n := 116) 41 j) := by
  exact RowCheck326337.sound (fun j : Fin 75 => Row041From000Test (indexAfter (n := 116) 41 j))
    (by checked_rfl)

theorem Row041From000Check : ∀ j : Fin 116, 41 ≤ j.val + 0 → Row041From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 41) Row041From000Tail j hupper


theorem Row041From000OK (j : Fin 116) (hupper : 41 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 41).val] = some F ∧
      decodeFlag root block.flags[(Row041From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row041From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row041From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows040From000
end
end
end

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows040From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07539 v12111;v06491 v09240;v06596 v09307;v0644\
      2 v09199;v06568 v09280;v06533 v09239;v06624 v09306;v08968 v12179;v09045 v12214;v09073 v1\
      2221;v08953 v12165;v09025 v12195;v08999 v12177;v09059 v12213;v02139;v08641 v12787;v02225\
      \x3bv08613 v12791;v02114;v08627 v12782;v02188;v08567 v12768;v08593 v12775;v09889 v13516;\
      v09840 v13615;v09931 v13516;v09994 v13563;v10022 v13596;v10029 v13596;v12405 v12918;v124\
      31 v13019;v12398 v12910;v12368 v12949;v12368 v12863;v12420 v12993;v12670 v13719;v12627 v\
      13818;v12695 v13719;v12707 v13766;v12732 v13799;v12643 v13659;v12745 v13799;v09958 v1354\
      7;v09825 v13608;v09874 v13500;v09972 v13580;v09916 v13508;v09979 v13588;v11032 v14003;v1\
      0987 v14034;v11032 v13892;v11013 v13995;v11063 v14021;v11013 v13884;v11063 v13961;v1269\
      9 v13750;v12612 v13811;v12662 v13703;v12726 v13783;v12635 v13651;v12683 v13711;v12733 v1\
      3791;v13442 v14279;v13405 v14310;v13442 v14168;v13431 v14271;v13456 v14297;v13413 v14098\
      \x3bv13431 v14160;v13456 v14237;v02138;v02224;v02113;v02187"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07539/EN.Certificate.RowMoves326337.m319 v12111/EN.\
    Certificate.RowMoves326337.m350;v06491/EN.Certificate.RowMoves326337.m321 v09240/EN.Certificat\
    e.RowMoves326337.m352;v06596/EN.Certificate.RowMoves326337.m321 v09307/EN.Certificate.RowMoves\
    326337.m352;v06442/EN.Certificate.RowMoves326337.m321 v09199/EN.Certificate.RowMoves326337.m35\
    3;v06568/EN.Certificate.RowMoves326337.m321 v09280/EN.Certificate.RowMoves326337.m353;v06533/E\
    N.Certificate.RowMoves326337.m321 v09239/EN.Certificate.RowMoves326337.m353;v06624/EN.Certific\
    ate.RowMoves326337.m321 v09306/EN.Certificate.RowMoves326337.m353;v08968/EN.Certificate.RowMov\
    es326337.m322 v12179/EN.Certificate.RowMoves326337.m354;v09045/EN.Certificate.RowMoves326337.m\
    323 v12214/EN.Certificate.RowMoves326337.m356;v09073/EN.Certificate.RowMoves326337.m322 v12221\
    /EN.Certificate.RowMoves326337.m357;v08953/EN.Certificate.RowMoves326337.m323 v12165/EN.Certif\
    icate.RowMoves326337.m358;v09025/EN.Certificate.RowMoves326337.m323 v12195/EN.Certificate.RowM\
    oves326337.m358;v08999/EN.Certificate.RowMoves326337.m323 v12177/EN.Certificate.RowMoves326337\
    .m359;v09059/EN.Certificate.RowMoves326337.m323 v12213/EN.Certificate.RowMoves326337.m358;v021\
    39/EN.Certificate.RowMoves326337.m12;v08641/EN.Certificate.RowMoves326337.m324 v12787/EN.Certi\
    ficate.RowMoves326337.m363;v02225/EN.Certificate.RowMoves326337.m13;v08613/EN.Certificate.RowM\
    oves326337.m325 v12791/EN.Certificate.RowMoves326337.m363;v02114/EN.Certificate.RowMoves326337\
    .m13;v08627/EN.Certificate.RowMoves326337.m325 v12782/EN.Certificate.RowMoves326337.m363;v0218\
    8/EN.Certificate.RowMoves326337.m13;v08567/EN.Certificate.RowMoves326337.m325 v12768/EN.Certif\
    icate.RowMoves326337.m363;v08593/EN.Certificate.RowMoves326337.m325 v12775/EN.Certificate.RowM\
    oves326337.m363;v09889/EN.Certificate.RowMoves326337.m326 v13516/EN.Certificate.RowMoves326337\
    .m364;v09840/EN.Certificate.RowMoves326337.m326 v13615/EN.Certificate.RowMoves326337.m365;v099\
    31/EN.Certificate.RowMoves326337.m326 v13516/EN.Certificate.RowMoves326337.m365;v09994/EN.Cert\
    ificate.RowMoves326337.m326 v13563/EN.Certificate.RowMoves326337.m364;v10022/EN.Certificate.Ro\
    wMoves326337.m326 v13596/EN.Certificate.RowMoves326337.m364;v10029/EN.Certificate.RowMoves3263\
    37.m326 v13596/EN.Certificate.RowMoves326337.m365;v12405/EN.Certificate.RowMoves326337.m327 v1\
    2918/EN.Certificate.RowMoves326337.m366;v12431/EN.Certificate.RowMoves326337.m329 v13019/EN.Ce\
    rtificate.RowMoves326337.m367;v12398/EN.Certificate.RowMoves326337.m329 v12910/EN.Certificate.\
    RowMoves326337.m367;v12368/EN.Certificate.RowMoves326337.m329 v12949/EN.Certificate.RowMoves32\
    6337.m367;v12368/EN.Certificate.RowMoves326337.m330 v12863/EN.Certificate.RowMoves326337.m367;\
    v12420/EN.Certificate.RowMoves326337.m329 v12993/EN.Certificate.RowMoves326337.m367;v12670/EN.\
    Certificate.RowMoves326337.m331 v13719/EN.Certificate.RowMoves326337.m368;v12627/EN.Certificat\
    e.RowMoves326337.m331 v13818/EN.Certificate.RowMoves326337.m369;v12695/EN.Certificate.RowMoves\
    326337.m331 v13719/EN.Certificate.RowMoves326337.m369;v12707/EN.Certificate.RowMoves326337.m33\
    2 v13766/EN.Certificate.RowMoves326337.m368;v12732/EN.Certificate.RowMoves326337.m332 v13799/E\
    N.Certificate.RowMoves326337.m368;v12643/EN.Certificate.RowMoves326337.m332 v13659/EN.Certific\
    ate.RowMoves326337.m368;v12745/EN.Certificate.RowMoves326337.m332 v13799/EN.Certificate.RowMov\
    es326337.m369;v09958/EN.Certificate.RowMoves326337.m333 v13547/EN.Certificate.RowMoves326337.m\
    371;v09825/EN.Certificate.RowMoves326337.m333 v13608/EN.Certificate.RowMoves326337.m371;v09874\
    /EN.Certificate.RowMoves326337.m333 v13500/EN.Certificate.RowMoves326337.m371;v09972/EN.Certif\
    icate.RowMoves326337.m333 v13580/EN.Certificate.RowMoves326337.m371;v09916/EN.Certificate.RowM\
    oves326337.m333 v13508/EN.Certificate.RowMoves326337.m370;v09979/EN.Certificate.RowMoves326337\
    .m333 v13588/EN.Certificate.RowMoves326337.m370;v11032/EN.Certificate.RowMoves326337.m334 v140\
    03/EN.Certificate.RowMoves326337.m372;v10987/EN.Certificate.RowMoves326337.m336 v14034/EN.Cert\
    ificate.RowMoves326337.m373;v11032/EN.Certificate.RowMoves326337.m335 v13892/EN.Certificate.Ro\
    wMoves326337.m372;v11013/EN.Certificate.RowMoves326337.m336 v13995/EN.Certificate.RowMoves3263\
    37.m373;v11063/EN.Certificate.RowMoves326337.m336 v14021/EN.Certificate.RowMoves326337.m373;v1\
    1013/EN.Certificate.RowMoves326337.m337 v13884/EN.Certificate.RowMoves326337.m373;v11063/EN.Ce\
    rtificate.RowMoves326337.m337 v13961/EN.Certificate.RowMoves326337.m373;v12699/EN.Certificate.\
    RowMoves326337.m339 v13750/EN.Certificate.RowMoves326337.m375;v12612/EN.Certificate.RowMoves32\
    6337.m338 v13811/EN.Certificate.RowMoves326337.m375;v12662/EN.Certificate.RowMoves326337.m338 \
    v13703/EN.Certificate.RowMoves326337.m375;v12726/EN.Certificate.RowMoves326337.m339 v13783/EN.\
    Certificate.RowMoves326337.m375;v12635/EN.Certificate.RowMoves326337.m339 v13651/EN.Certificat\
    e.RowMoves326337.m375;v12683/EN.Certificate.RowMoves326337.m338 v13711/EN.Certificate.RowMoves\
    326337.m374;v12733/EN.Certificate.RowMoves326337.m338 v13791/EN.Certificate.RowMoves326337.m37\
    4;v13442/EN.Certificate.RowMoves326337.m340 v14279/EN.Certificate.RowMoves326337.m376;v13405/E\
    N.Certificate.RowMoves326337.m342 v14310/EN.Certificate.RowMoves326337.m377;v13442/EN.Certific\
    ate.RowMoves326337.m341 v14168/EN.Certificate.RowMoves326337.m376;v13431/EN.Certificate.RowMov\
    es326337.m342 v14271/EN.Certificate.RowMoves326337.m377;v13456/EN.Certificate.RowMoves326337.m\
    346 v14297/EN.Certificate.RowMoves326337.m377;v13413/EN.Certificate.RowMoves326337.m347 v14098\
    /EN.Certificate.RowMoves326337.m377;v13431/EN.Certificate.RowMoves326337.m343 v14160/EN.Certif\
    icate.RowMoves326337.m377;v13456/EN.Certificate.RowMoves326337.m347 v14237/EN.Certificate.RowM\
    oves326337.m377;v02138/EN.Certificate.RowMoves326337.m12;v02224/EN.Certificate.RowMoves326337.\
    m13;v02113/EN.Certificate.RowMoves326337.m13;v02187/EN.Certificate.RowMoves326337.m13"

/-- The block column at an offset from column 000 in row 042. -/
noncomputable def Row042From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 042 from column 000. -/
def Row042From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 42) (Row042From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row042From000Witnesses[j.val]?.getD []) (Row042From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 042 from column 000. -/
abbrev Row042From000Claim (j : Fin 116) : Prop := Row042From000Test j = true

theorem Row042From000Tail : ∀ j : Fin 74, Row042From000Claim (indexAfter (n := 116) 42 j) := by
  exact RowCheck326337.sound (fun j : Fin 74 => Row042From000Test (indexAfter (n := 116) 42 j))
    (by checked_rfl)

theorem Row042From000Check : ∀ j : Fin 116, 42 ≤ j.val + 0 → Row042From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 42) Row042From000Tail j hupper


theorem Row042From000OK (j : Fin 116) (hupper : 42 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 42).val] = some F ∧
      decodeFlag root block.flags[(Row042From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row042From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row042From000Check j hupper)



/-- The pattern keys and flag relabelings for row 043 starting at column 000. -/
noncomputable def Row043From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04397 v06912;v04415 v06931;v04380 v06826;v044\
      09 v06918;v04403 v06870;v04422 v06924;v06859 v09405;v06886 v09428;v06907 v09428;v06821 v\
      09372;v06879 v09416;v06865 v09372;v06893 v09422;v01527;v07157 v09947;v01585;v07170 v0996\
      1;v01469;v07111 v09821;v01564;v07137 v09912;v07184 v09975;v09858 v11118;v09879 v11159;v0\
      9893 v11138;v09809 v11085;v09865 v11131;v09900 v11152;v07358 v10140;v07369 v10173;v0731\
      0 v10078;v07338 v10146;v07338 v10072;v07381 v10159;v10114 v11343;v10127 v11384;v10127 v1\
      1363;v10066 v11310;v10120 v11356;v10066 v11271;v10134 v11377;v07680 v10580;v07693 v10601\
      \x3bv07639 v10433;v07656 v10538;v07667 v10587;v07702 v10615;v10477 v11528;v10505 v11566;\
      v10519 v11548;v10421 v11490;v10484 v11541;v10498 v11508;v10526 v11559;v07983 v10827;v080\
      03 v10867;v07887 v10753;v07957 v10833;v07925 v10747;v07996 v10839;v08017 v10853;v10796 v\
      11683;v10814 v11721;v10814 v11703;v10741 v11645;v10802 v11696;v10741 v11620;v10808 v1166\
      3;v10821 v11714;v01526;v01584;v01468;v01563"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04397/EN.Certificate.RowMoves326337.m378 v069\
      12/EN.Certificate.RowMoves326337.m403;v04415/EN.Certificate.RowMoves326337.m378 v06931/E\
      N.Certificate.RowMoves326337.m403;v04380/EN.Certificate.RowMoves326337.m378 v06826/EN.Ce\
      rtificate.RowMoves326337.m403;v04409/EN.Certificate.RowMoves326337.m378 v06918/EN.Certif\
      icate.RowMoves326337.m403;v04403/EN.Certificate.RowMoves326337.m380 v06870/EN.Certificat\
      e.RowMoves326337.m404;v04422/EN.Certificate.RowMoves326337.m379 v06924/EN.Certificate.Ro\
      wMoves326337.m404;v06859/EN.Certificate.RowMoves326337.m383 v09405/EN.Certificate.RowMov\
      es326337.m405;v06886/EN.Certificate.RowMoves326337.m383 v09428/EN.Certificate.RowMoves32\
      6337.m405;v06907/EN.Certificate.RowMoves326337.m383 v09428/EN.Certificate.RowMoves326337\
      .m406;v06821/EN.Certificate.RowMoves326337.m383 v09372/EN.Certificate.RowMoves326337.m40\
      5;v06879/EN.Certificate.RowMoves326337.m383 v09416/EN.Certificate.RowMoves326337.m405;v0\
      6865/EN.Certificate.RowMoves326337.m384 v09372/EN.Certificate.RowMoves326337.m406;v06893\
      /EN.Certificate.RowMoves326337.m383 v09422/EN.Certificate.RowMoves326337.m405;v01527/EN.\
      Certificate.RowMoves326337.m14;v07157/EN.Certificate.RowMoves326337.m385 v09947/EN.Certi\
      ficate.RowMoves326337.m409;v01585/EN.Certificate.RowMoves326337.m14;v07170/EN.Certificat\
      e.RowMoves326337.m385 v09961/EN.Certificate.RowMoves326337.m409;v01469/EN.Certificate.Ro\
      wMoves326337.m14;v07111/EN.Certificate.RowMoves326337.m385 v09821/EN.Certificate.RowMove\
      s326337.m409;v01564/EN.Certificate.RowMoves326337.m14;v07137/EN.Certificate.RowMoves3263\
      37.m385 v09912/EN.Certificate.RowMoves326337.m409;v07184/EN.Certificate.RowMoves326337.m\
      385 v09975/EN.Certificate.RowMoves326337.m409;v09858/EN.Certificate.RowMoves326337.m387 \
      v11118/EN.Certificate.RowMoves326337.m410;v09879/EN.Certificate.RowMoves326337.m387 v111\
      59/EN.Certificate.RowMoves326337.m410;v09893/EN.Certificate.RowMoves326337.m387 v11138/E\
      N.Certificate.RowMoves326337.m410;v09809/EN.Certificate.RowMoves326337.m387 v11085/EN.Ce\
      rtificate.RowMoves326337.m410;v09865/EN.Certificate.RowMoves326337.m387 v11131/EN.Certif\
      icate.RowMoves326337.m410;v09900/EN.Certificate.RowMoves326337.m387 v11152/EN.Certificat\
      e.RowMoves326337.m410;v07358/EN.Certificate.RowMoves326337.m388 v10140/EN.Certificate.Ro\
      wMoves326337.m412;v07369/EN.Certificate.RowMoves326337.m388 v10173/EN.Certificate.RowMov\
      es326337.m412;v07310/EN.Certificate.RowMoves326337.m388 v10078/EN.Certificate.RowMoves32\
      6337.m413;v07338/EN.Certificate.RowMoves326337.m388 v10146/EN.Certificate.RowMoves326337\
      .m413;v07338/EN.Certificate.RowMoves326337.m389 v10072/EN.Certificate.RowMoves326337.m41\
      2;v07381/EN.Certificate.RowMoves326337.m388 v10159/EN.Certificate.RowMoves326337.m412;v1\
      0114/EN.Certificate.RowMoves326337.m392 v11343/EN.Certificate.RowMoves326337.m414;v10127\
      /EN.Certificate.RowMoves326337.m392 v11384/EN.Certificate.RowMoves326337.m414;v10127/EN.\
      Certificate.RowMoves326337.m393 v11363/EN.Certificate.RowMoves326337.m414;v10066/EN.Cert\
      ificate.RowMoves326337.m392 v11310/EN.Certificate.RowMoves326337.m414;v10120/EN.Certific\
      ate.RowMoves326337.m392 v11356/EN.Certificate.RowMoves326337.m414;v10066/EN.Certificate.\
      RowMoves326337.m393 v11271/EN.Certificate.RowMoves326337.m414;v10134/EN.Certificate.RowM\
      oves326337.m393 v11377/EN.Certificate.RowMoves326337.m414;v07680/EN.Certificate.RowMoves\
      326337.m394 v10580/EN.Certificate.RowMoves326337.m416;v07693/EN.Certificate.RowMoves3263\
      37.m394 v10601/EN.Certificate.RowMoves326337.m416;v07639/EN.Certificate.RowMoves326337.m\
      394 v10433/EN.Certificate.RowMoves326337.m416;v07656/EN.Certificate.RowMoves326337.m394 \
      v10538/EN.Certificate.RowMoves326337.m416;v07667/EN.Certificate.RowMoves326337.m395 v105\
      87/EN.Certificate.RowMoves326337.m416;v07702/EN.Certificate.RowMoves326337.m394 v10615/E\
      N.Certificate.RowMoves326337.m416;v10477/EN.Certificate.RowMoves326337.m398 v11528/EN.Ce\
      rtificate.RowMoves326337.m417;v10505/EN.Certificate.RowMoves326337.m398 v11566/EN.Certif\
      icate.RowMoves326337.m417;v10519/EN.Certificate.RowMoves326337.m398 v11548/EN.Certificat\
      e.RowMoves326337.m417;v10421/EN.Certificate.RowMoves326337.m398 v11490/EN.Certificate.Ro\
      wMoves326337.m417;v10484/EN.Certificate.RowMoves326337.m398 v11541/EN.Certificate.RowMov\
      es326337.m417;v10498/EN.Certificate.RowMoves326337.m398 v11508/EN.Certificate.RowMoves32\
      6337.m418;v10526/EN.Certificate.RowMoves326337.m398 v11559/EN.Certificate.RowMoves326337\
      .m417;v07983/EN.Certificate.RowMoves326337.m399 v10827/EN.Certificate.RowMoves326337.m42\
      1;v08003/EN.Certificate.RowMoves326337.m399 v10867/EN.Certificate.RowMoves326337.m421;v0\
      7887/EN.Certificate.RowMoves326337.m399 v10753/EN.Certificate.RowMoves326337.m422;v07957\
      /EN.Certificate.RowMoves326337.m399 v10833/EN.Certificate.RowMoves326337.m422;v07925/EN.\
      Certificate.RowMoves326337.m399 v10747/EN.Certificate.RowMoves326337.m421;v07996/EN.Cert\
      ificate.RowMoves326337.m399 v10839/EN.Certificate.RowMoves326337.m421;v08017/EN.Certific\
      ate.RowMoves326337.m399 v10853/EN.Certificate.RowMoves326337.m421;v10796/EN.Certificate.\
      RowMoves326337.m401 v11683/EN.Certificate.RowMoves326337.m423;v10814/EN.Certificate.RowM\
      oves326337.m401 v11721/EN.Certificate.RowMoves326337.m423;v10814/EN.Certificate.RowMoves\
      326337.m402 v11703/EN.Certificate.RowMoves326337.m423;v10741/EN.Certificate.RowMoves3263\
      37.m401 v11645/EN.Certificate.RowMoves326337.m423;v10802/EN.Certificate.RowMoves326337.m\
      401 v11696/EN.Certificate.RowMoves326337.m423;v10741/EN.Certificate.RowMoves326337.m402 \
      v11620/EN.Certificate.RowMoves326337.m423;v10808/EN.Certificate.RowMoves326337.m401 v116\
      63/EN.Certificate.RowMoves326337.m424;v10821/EN.Certificate.RowMoves326337.m402 v11714/E\
      N.Certificate.RowMoves326337.m423;v01526/EN.Certificate.RowMoves326337.m14;v01584/EN.Cer\
      tificate.RowMoves326337.m14;v01468/EN.Certificate.RowMoves326337.m14;v01563/EN.Certifica\
      te.RowMoves326337.m14"

/-- The block column at an offset from column 000 in row 043. -/
noncomputable def Row043From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 043 from column 000. -/
def Row043From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 43) (Row043From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row043From000Witnesses[j.val]?.getD []) (Row043From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 043 from column 000. -/
abbrev Row043From000Claim (j : Fin 116) : Prop := Row043From000Test j = true

theorem Row043From000Tail : ∀ j : Fin 73, Row043From000Claim (indexAfter (n := 116) 43 j) := by
  exact RowCheck326337.sound (fun j : Fin 73 => Row043From000Test (indexAfter (n := 116) 43 j))
    (by checked_rfl)

theorem Row043From000Check : ∀ j : Fin 116, 43 ≤ j.val + 0 → Row043From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 43) Row043From000Tail j hupper


theorem Row043From000OK (j : Fin 116) (hupper : 43 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 43).val] = some F ∧
      decodeFlag root block.flags[(Row043From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row043From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row043From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows040From000
end
end
end

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows040From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04439 v06995;v04391 v06845;v04433 v06956;v04\
      421 v06898;v04445 v06981;v06886 v09428;v06970 v09471;v06990 v09484;v06840 v09391;v06951 \
      v09452;v06892 v09398;v06976 v09464;v01585;v07170 v09961;v01664;v07191 v10010;v01506;v071\
      18 v09835;v01643;v07144 v09926;v07204 v10024;v09879 v11159;v09984 v11246;v09998 v11219;v\
      09830 v11111;v09921 v11192;v10005 v11239;v07369 v10173;v07387 v10205;v07316 v10092;v0734\
      5 v10158;v07345 v10107;v07398 v10212;v10127 v11384;v10181 v11471;v10194 v11444;v10087 v1\
      1336;v10153 v11417;v10101 v11297;v10200 v11464;v07693 v10601;v07680 v10685;v07639 v10454\
      \x3bv07667 v10559;v07656 v10636;v07702 v10699;v10505 v11566;v10659 v11598;v10673 v11566;\
      v10449 v11521;v10554 v11591;v10631 v11521;v10680 v11591;v08003 v10867;v08043 v10918;v079\
      00 v10774;v07970 v10852;v07938 v10789;v08030 v10885;v08056 v10925;v10814 v11721;v10894 v\
      11753;v10907 v11721;v10769 v11676;v10847 v11746;v10783 v11633;v10880 v11676;v10913 v1174\
      6;v01584;v01663;v01505;v01642"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04439/EN.Certificate.RowMoves326337.m378 v06995/E\
    N.Certificate.RowMoves326337.m403;v04391/EN.Certificate.RowMoves326337.m378 v06845/EN.Certific\
    ate.RowMoves326337.m403;v04433/EN.Certificate.RowMoves326337.m378 v06956/EN.Certificate.RowMov\
    es326337.m403;v04421/EN.Certificate.RowMoves326337.m380 v06898/EN.Certificate.RowMoves326337.m\
    404;v04445/EN.Certificate.RowMoves326337.m380 v06981/EN.Certificate.RowMoves326337.m404;v06886\
    /EN.Certificate.RowMoves326337.m383 v09428/EN.Certificate.RowMoves326337.m405;v06970/EN.Certif\
    icate.RowMoves326337.m383 v09471/EN.Certificate.RowMoves326337.m405;v06990/EN.Certificate.RowM\
    oves326337.m383 v09484/EN.Certificate.RowMoves326337.m405;v06840/EN.Certificate.RowMoves326337\
    .m383 v09391/EN.Certificate.RowMoves326337.m405;v06951/EN.Certificate.RowMoves326337.m383 v094\
    52/EN.Certificate.RowMoves326337.m405;v06892/EN.Certificate.RowMoves326337.m384 v09398/EN.Cert\
    ificate.RowMoves326337.m406;v06976/EN.Certificate.RowMoves326337.m384 v09464/EN.Certificate.Ro\
    wMoves326337.m405;v01585/EN.Certificate.RowMoves326337.m14;v07170/EN.Certificate.RowMoves32633\
    7.m385 v09961/EN.Certificate.RowMoves326337.m409;v01664/EN.Certificate.RowMoves326337.m14;v071\
    91/EN.Certificate.RowMoves326337.m385 v10010/EN.Certificate.RowMoves326337.m409;v01506/EN.Cert\
    ificate.RowMoves326337.m14;v07118/EN.Certificate.RowMoves326337.m385 v09835/EN.Certificate.Row\
    Moves326337.m409;v01643/EN.Certificate.RowMoves326337.m14;v07144/EN.Certificate.RowMoves326337\
    .m385 v09926/EN.Certificate.RowMoves326337.m409;v07204/EN.Certificate.RowMoves326337.m385 v100\
    24/EN.Certificate.RowMoves326337.m409;v09879/EN.Certificate.RowMoves326337.m387 v11159/EN.Cert\
    ificate.RowMoves326337.m410;v09984/EN.Certificate.RowMoves326337.m387 v11246/EN.Certificate.Ro\
    wMoves326337.m410;v09998/EN.Certificate.RowMoves326337.m387 v11219/EN.Certificate.RowMoves3263\
    37.m410;v09830/EN.Certificate.RowMoves326337.m387 v11111/EN.Certificate.RowMoves326337.m410;v0\
    9921/EN.Certificate.RowMoves326337.m387 v11192/EN.Certificate.RowMoves326337.m410;v10005/EN.Ce\
    rtificate.RowMoves326337.m387 v11239/EN.Certificate.RowMoves326337.m410;v07369/EN.Certificate.\
    RowMoves326337.m388 v10173/EN.Certificate.RowMoves326337.m412;v07387/EN.Certificate.RowMoves32\
    6337.m388 v10205/EN.Certificate.RowMoves326337.m413;v07316/EN.Certificate.RowMoves326337.m388 \
    v10092/EN.Certificate.RowMoves326337.m413;v07345/EN.Certificate.RowMoves326337.m388 v10158/EN.\
    Certificate.RowMoves326337.m413;v07345/EN.Certificate.RowMoves326337.m389 v10107/EN.Certificat\
    e.RowMoves326337.m412;v07398/EN.Certificate.RowMoves326337.m388 v10212/EN.Certificate.RowMoves\
    326337.m413;v10127/EN.Certificate.RowMoves326337.m392 v11384/EN.Certificate.RowMoves326337.m41\
    4;v10181/EN.Certificate.RowMoves326337.m392 v11471/EN.Certificate.RowMoves326337.m414;v10194/E\
    N.Certificate.RowMoves326337.m392 v11444/EN.Certificate.RowMoves326337.m414;v10087/EN.Certific\
    ate.RowMoves326337.m392 v11336/EN.Certificate.RowMoves326337.m414;v10153/EN.Certificate.RowMov\
    es326337.m392 v11417/EN.Certificate.RowMoves326337.m414;v10101/EN.Certificate.RowMoves326337.m\
    393 v11297/EN.Certificate.RowMoves326337.m414;v10200/EN.Certificate.RowMoves326337.m392 v11464\
    /EN.Certificate.RowMoves326337.m414;v07693/EN.Certificate.RowMoves326337.m394 v10601/EN.Certif\
    icate.RowMoves326337.m416;v07680/EN.Certificate.RowMoves326337.m395 v10685/EN.Certificate.RowM\
    oves326337.m416;v07639/EN.Certificate.RowMoves326337.m395 v10454/EN.Certificate.RowMoves326337\
    .m416;v07667/EN.Certificate.RowMoves326337.m394 v10559/EN.Certificate.RowMoves326337.m416;v076\
    56/EN.Certificate.RowMoves326337.m395 v10636/EN.Certificate.RowMoves326337.m416;v07702/EN.Cert\
    ificate.RowMoves326337.m395 v10699/EN.Certificate.RowMoves326337.m416;v10505/EN.Certificate.Ro\
    wMoves326337.m398 v11566/EN.Certificate.RowMoves326337.m417;v10659/EN.Certificate.RowMoves3263\
    37.m398 v11598/EN.Certificate.RowMoves326337.m417;v10673/EN.Certificate.RowMoves326337.m398 v1\
    1566/EN.Certificate.RowMoves326337.m418;v10449/EN.Certificate.RowMoves326337.m398 v11521/EN.Ce\
    rtificate.RowMoves326337.m417;v10554/EN.Certificate.RowMoves326337.m398 v11591/EN.Certificate.\
    RowMoves326337.m417;v10631/EN.Certificate.RowMoves326337.m398 v11521/EN.Certificate.RowMoves32\
    6337.m418;v10680/EN.Certificate.RowMoves326337.m398 v11591/EN.Certificate.RowMoves326337.m418;\
    v08003/EN.Certificate.RowMoves326337.m399 v10867/EN.Certificate.RowMoves326337.m421;v08043/EN.\
    Certificate.RowMoves326337.m399 v10918/EN.Certificate.RowMoves326337.m422;v07900/EN.Certificat\
    e.RowMoves326337.m399 v10774/EN.Certificate.RowMoves326337.m422;v07970/EN.Certificate.RowMoves\
    326337.m399 v10852/EN.Certificate.RowMoves326337.m422;v07938/EN.Certificate.RowMoves326337.m39\
    9 v10789/EN.Certificate.RowMoves326337.m421;v08030/EN.Certificate.RowMoves326337.m399 v10885/E\
    N.Certificate.RowMoves326337.m422;v08056/EN.Certificate.RowMoves326337.m399 v10925/EN.Certific\
    ate.RowMoves326337.m422;v10814/EN.Certificate.RowMoves326337.m401 v11721/EN.Certificate.RowMov\
    es326337.m423;v10894/EN.Certificate.RowMoves326337.m401 v11753/EN.Certificate.RowMoves326337.m\
    423;v10907/EN.Certificate.RowMoves326337.m401 v11721/EN.Certificate.RowMoves326337.m424;v10769\
    /EN.Certificate.RowMoves326337.m401 v11676/EN.Certificate.RowMoves326337.m423;v10847/EN.Certif\
    icate.RowMoves326337.m401 v11746/EN.Certificate.RowMoves326337.m423;v10783/EN.Certificate.RowM\
    oves326337.m402 v11633/EN.Certificate.RowMoves326337.m423;v10880/EN.Certificate.RowMoves326337\
    .m401 v11676/EN.Certificate.RowMoves326337.m424;v10913/EN.Certificate.RowMoves326337.m401 v117\
    46/EN.Certificate.RowMoves326337.m424;v01584/EN.Certificate.RowMoves326337.m14;v01663/EN.Certi\
    ficate.RowMoves326337.m14;v01505/EN.Certificate.RowMoves326337.m14;v01642/EN.Certificate.RowMo\
    ves326337.m14"

/-- The block column at an offset from column 000 in row 044. -/
noncomputable def Row044From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 044 from column 000. -/
def Row044From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 44) (Row044From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row044From000Witnesses[j.val]?.getD []) (Row044From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 044 from column 000. -/
abbrev Row044From000Claim (j : Fin 116) : Prop := Row044From000Test j = true

theorem Row044From000Tail : ∀ j : Fin 72, Row044From000Claim (indexAfter (n := 116) 44 j) := by
  exact RowCheck326337.sound (fun j : Fin 72 => Row044From000Test (indexAfter (n := 116) 44 j))
    (by checked_rfl)

theorem Row044From000Check : ∀ j : Fin 116, 44 ≤ j.val + 0 → Row044From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 44) Row044From000Tail j hupper


theorem Row044From000OK (j : Fin 116) (hupper : 44 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 44).val] = some F ∧
      decodeFlag root block.flags[(Row044From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row044From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row044From000Check j hupper)



/-- The pattern keys and flag relabelings for row 045 starting at column 000. -/
noncomputable def Row045From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04374 v06813;v04385 v06832;v04379 v06819;v0\
      4390 v06838;v06821 v09372;v06840 v09391;v06852 v09398;v06814 v09360;v06833 v09378;v0682\
      0 v09366;v06839 v09384;v01469;v07111 v09821;v01506;v07118 v09835;v01450;v07098 v09800;v0\
      1487;v07104 v09814;v07124 v09849;v09809 v11085;v09830 v11111;v09844 v11098;v09802 v11078\
      \x3bv09816 v11091;v09851 v11104;v07310 v10078;v07316 v10092;v07298 v10052;v07303 v10071;\
      v07303 v10059;v07321 v10106;v10066 v11310;v10087 v11336;v10101 v11323;v10054 v11303;v100\
      73 v11316;v10060 v11264;v10108 v11329;v07639 v10433;v07639 v10454;v07628 v10412;v07632 v\
      10426;v07632 v10440;v07645 v10468;v10421 v11490;v10449 v11521;v10463 v11508;v10414 v1148\
      3;v10428 v11496;v10442 v11502;v10470 v11514;v07887 v10753;v07900 v10774;v07868 v10727;v0\
      7880 v10746;v07874 v10734;v07893 v10760;v07906 v10788;v10741 v11645;v10769 v11676;v1078\
      3 v11663;v10729 v11638;v10748 v11651;v10735 v11613;v10762 v11657;v10790 v11669;v01468;v0\
      1505;v01449;v01486"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04374/EN.Certificate.RowMoves326337.m382 v06813/\
    EN.Certificate.RowMoves326337.m403;v04385/EN.Certificate.RowMoves326337.m382 v06832/EN.Certifi\
    cate.RowMoves326337.m403;v04379/EN.Certificate.RowMoves326337.m382 v06819/EN.Certificate.RowMo\
    ves326337.m404;v04390/EN.Certificate.RowMoves326337.m382 v06838/EN.Certificate.RowMoves326337.\
    m404;v06821/EN.Certificate.RowMoves326337.m383 v09372/EN.Certificate.RowMoves326337.m405;v0684\
    0/EN.Certificate.RowMoves326337.m383 v09391/EN.Certificate.RowMoves326337.m405;v06852/EN.Certi\
    ficate.RowMoves326337.m384 v09398/EN.Certificate.RowMoves326337.m405;v06814/EN.Certificate.Row\
    Moves326337.m384 v09360/EN.Certificate.RowMoves326337.m407;v06833/EN.Certificate.RowMoves32633\
    7.m384 v09378/EN.Certificate.RowMoves326337.m407;v06820/EN.Certificate.RowMoves326337.m384 v09\
    366/EN.Certificate.RowMoves326337.m407;v06839/EN.Certificate.RowMoves326337.m384 v09384/EN.Cer\
    tificate.RowMoves326337.m407;v01469/EN.Certificate.RowMoves326337.m14;v07111/EN.Certificate.Ro\
    wMoves326337.m385 v09821/EN.Certificate.RowMoves326337.m409;v01506/EN.Certificate.RowMoves3263\
    37.m14;v07118/EN.Certificate.RowMoves326337.m385 v09835/EN.Certificate.RowMoves326337.m409;v01\
    450/EN.Certificate.RowMoves326337.m15;v07098/EN.Certificate.RowMoves326337.m386 v09800/EN.Cert\
    ificate.RowMoves326337.m409;v01487/EN.Certificate.RowMoves326337.m15;v07104/EN.Certificate.Row\
    Moves326337.m386 v09814/EN.Certificate.RowMoves326337.m409;v07124/EN.Certificate.RowMoves32633\
    7.m386 v09849/EN.Certificate.RowMoves326337.m409;v09809/EN.Certificate.RowMoves326337.m387 v11\
    085/EN.Certificate.RowMoves326337.m410;v09830/EN.Certificate.RowMoves326337.m387 v11111/EN.Cer\
    tificate.RowMoves326337.m410;v09844/EN.Certificate.RowMoves326337.m387 v11098/EN.Certificate.R\
    owMoves326337.m410;v09802/EN.Certificate.RowMoves326337.m387 v11078/EN.Certificate.RowMoves326\
    337.m411;v09816/EN.Certificate.RowMoves326337.m387 v11091/EN.Certificate.RowMoves326337.m411;v\
    09851/EN.Certificate.RowMoves326337.m387 v11104/EN.Certificate.RowMoves326337.m411;v07310/EN.C\
    ertificate.RowMoves326337.m388 v10078/EN.Certificate.RowMoves326337.m413;v07316/EN.Certificate\
    .RowMoves326337.m388 v10092/EN.Certificate.RowMoves326337.m413;v07298/EN.Certificate.RowMoves3\
    26337.m390 v10052/EN.Certificate.RowMoves326337.m413;v07303/EN.Certificate.RowMoves326337.m39\
    0 v10071/EN.Certificate.RowMoves326337.m413;v07303/EN.Certificate.RowMoves326337.m391 v10059/E\
    N.Certificate.RowMoves326337.m413;v07321/EN.Certificate.RowMoves326337.m390 v10106/EN.Certific\
    ate.RowMoves326337.m413;v10066/EN.Certificate.RowMoves326337.m392 v11310/EN.Certificate.RowMov\
    es326337.m414;v10087/EN.Certificate.RowMoves326337.m392 v11336/EN.Certificate.RowMoves326337.m\
    414;v10101/EN.Certificate.RowMoves326337.m392 v11323/EN.Certificate.RowMoves326337.m414;v10054\
    /EN.Certificate.RowMoves326337.m392 v11303/EN.Certificate.RowMoves326337.m415;v10073/EN.Certif\
    icate.RowMoves326337.m392 v11316/EN.Certificate.RowMoves326337.m415;v10060/EN.Certificate.RowM\
    oves326337.m392 v11264/EN.Certificate.RowMoves326337.m415;v10108/EN.Certificate.RowMoves326337\
    .m392 v11329/EN.Certificate.RowMoves326337.m415;v07639/EN.Certificate.RowMoves326337.m394 v104\
    33/EN.Certificate.RowMoves326337.m416;v07639/EN.Certificate.RowMoves326337.m395 v10454/EN.Cert\
    ificate.RowMoves326337.m416;v07628/EN.Certificate.RowMoves326337.m396 v10412/EN.Certificate.Ro\
    wMoves326337.m416;v07632/EN.Certificate.RowMoves326337.m396 v10426/EN.Certificate.RowMoves3263\
    37.m416;v07632/EN.Certificate.RowMoves326337.m397 v10440/EN.Certificate.RowMoves326337.m416;v0\
    7645/EN.Certificate.RowMoves326337.m396 v10468/EN.Certificate.RowMoves326337.m416;v10421/EN.Ce\
    rtificate.RowMoves326337.m398 v11490/EN.Certificate.RowMoves326337.m417;v10449/EN.Certificate.\
    RowMoves326337.m398 v11521/EN.Certificate.RowMoves326337.m417;v10463/EN.Certificate.RowMoves32\
    6337.m398 v11508/EN.Certificate.RowMoves326337.m417;v10414/EN.Certificate.RowMoves326337.m398 \
    v11483/EN.Certificate.RowMoves326337.m419;v10428/EN.Certificate.RowMoves326337.m398 v11496/EN.\
    Certificate.RowMoves326337.m419;v10442/EN.Certificate.RowMoves326337.m398 v11502/EN.Certificat\
    e.RowMoves326337.m419;v10470/EN.Certificate.RowMoves326337.m398 v11514/EN.Certificate.RowMoves\
    326337.m419;v07887/EN.Certificate.RowMoves326337.m399 v10753/EN.Certificate.RowMoves326337.m42\
    2;v07900/EN.Certificate.RowMoves326337.m399 v10774/EN.Certificate.RowMoves326337.m422;v07868/E\
    N.Certificate.RowMoves326337.m400 v10727/EN.Certificate.RowMoves326337.m422;v07880/EN.Certific\
    ate.RowMoves326337.m400 v10746/EN.Certificate.RowMoves326337.m422;v07874/EN.Certificate.RowMov\
    es326337.m400 v10734/EN.Certificate.RowMoves326337.m422;v07893/EN.Certificate.RowMoves326337.m\
    400 v10760/EN.Certificate.RowMoves326337.m422;v07906/EN.Certificate.RowMoves326337.m400 v10788\
    /EN.Certificate.RowMoves326337.m422;v10741/EN.Certificate.RowMoves326337.m401 v11645/EN.Certif\
    icate.RowMoves326337.m423;v10769/EN.Certificate.RowMoves326337.m401 v11676/EN.Certificate.RowM\
    oves326337.m423;v10783/EN.Certificate.RowMoves326337.m401 v11663/EN.Certificate.RowMoves326337\
    .m423;v10729/EN.Certificate.RowMoves326337.m401 v11638/EN.Certificate.RowMoves326337.m425;v107\
    48/EN.Certificate.RowMoves326337.m401 v11651/EN.Certificate.RowMoves326337.m425;v10735/EN.Cert\
    ificate.RowMoves326337.m401 v11613/EN.Certificate.RowMoves326337.m425;v10762/EN.Certificate.Ro\
    wMoves326337.m401 v11657/EN.Certificate.RowMoves326337.m425;v10790/EN.Certificate.RowMoves3263\
    37.m401 v11669/EN.Certificate.RowMoves326337.m425;v01468/EN.Certificate.RowMoves326337.m14;v01\
    505/EN.Certificate.RowMoves326337.m14;v01449/EN.Certificate.RowMoves326337.m15;v01486/EN.Certi\
    ficate.RowMoves326337.m15"

/-- The block column at an offset from column 000 in row 045. -/
noncomputable def Row045From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 045 from column 000. -/
def Row045From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 45) (Row045From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row045From000Witnesses[j.val]?.getD []) (Row045From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 045 from column 000. -/
abbrev Row045From000Claim (j : Fin 116) : Prop := Row045From000Test j = true

theorem Row045From000Tail : ∀ j : Fin 71, Row045From000Claim (indexAfter (n := 116) 45 j) := by
  exact RowCheck326337.sound (fun j : Fin 71 => Row045From000Test (indexAfter (n := 116) 45 j))
    (by checked_rfl)

theorem Row045From000Check : ∀ j : Fin 116, 45 ≤ j.val + 0 → Row045From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 45) Row045From000Tail j hupper


theorem Row045From000OK (j : Fin 116) (hupper : 45 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 45).val] = some F ∧
      decodeFlag root block.flags[(Row045From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row045From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row045From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows040From000
end
end
end

section
noncomputable section
section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows040From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04427 v06943;v04408 v06877;v04432 v06949;v\
      06879 v09416;v06951 v09452;v06963 v09452;v06833 v09378;v06944 v09441;v06878 v09378;v0695\
      0 v09446;v01564;v07137 v09912;v01643;v07144 v09926;v01487;v07104 v09814;v01624;v07130 v0\
      9905;v07150 v09940;v09865 v11131;v09921 v11192;v09935 v11179;v09816 v11091;v09907 v11172\
      \x3bv09942 v11185;v07338 v10146;v07345 v10158;v07303 v10071;v07326 v10139;v07332 v10079;\
      v07351 v10172;v10120 v11356;v10153 v11417;v10167 v11404;v10073 v11316;v10141 v11397;v100\
      80 v11277;v10174 v11410;v07656 v10538;v07667 v10559;v07632 v10426;v07649 v10531;v07662 v\
      10545;v07673 v10573;v10484 v11541;v10554 v11591;v10568 v11559;v10428 v11496;v10533 v1157\
      9;v10547 v11514;v10575 v11585;v07957 v10833;v07970 v10852;v07880 v10746;v07950 v10826;v0\
      7918 v10754;v07963 v10838;v07976 v10866;v10802 v11696;v10847 v11746;v10861 v11714;v1074\
      8 v11651;v10828 v11734;v10755 v11626;v10840 v11669;v10868 v11740;v01563;v01642;v01486;v0\
      1623"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04427/EN.Certificate.RowMoves326337.m382 v06943\
    /EN.Certificate.RowMoves326337.m403;v04408/EN.Certificate.RowMoves326337.m382 v06877/EN.Certif\
    icate.RowMoves326337.m404;v04432/EN.Certificate.RowMoves326337.m382 v06949/EN.Certificate.RowM\
    oves326337.m404;v06879/EN.Certificate.RowMoves326337.m383 v09416/EN.Certificate.RowMoves326337\
    .m405;v06951/EN.Certificate.RowMoves326337.m383 v09452/EN.Certificate.RowMoves326337.m405;v069\
    63/EN.Certificate.RowMoves326337.m384 v09452/EN.Certificate.RowMoves326337.m406;v06833/EN.Cert\
    ificate.RowMoves326337.m384 v09378/EN.Certificate.RowMoves326337.m407;v06944/EN.Certificate.Ro\
    wMoves326337.m384 v09441/EN.Certificate.RowMoves326337.m407;v06878/EN.Certificate.RowMoves3263\
    37.m384 v09378/EN.Certificate.RowMoves326337.m408;v06950/EN.Certificate.RowMoves326337.m384 v0\
    9446/EN.Certificate.RowMoves326337.m407;v01564/EN.Certificate.RowMoves326337.m14;v07137/EN.Cer\
    tificate.RowMoves326337.m385 v09912/EN.Certificate.RowMoves326337.m409;v01643/EN.Certificate.R\
    owMoves326337.m14;v07144/EN.Certificate.RowMoves326337.m385 v09926/EN.Certificate.RowMoves3263\
    37.m409;v01487/EN.Certificate.RowMoves326337.m15;v07104/EN.Certificate.RowMoves326337.m386 v09\
    814/EN.Certificate.RowMoves326337.m409;v01624/EN.Certificate.RowMoves326337.m15;v07130/EN.Cert\
    ificate.RowMoves326337.m386 v09905/EN.Certificate.RowMoves326337.m409;v07150/EN.Certificate.Ro\
    wMoves326337.m386 v09940/EN.Certificate.RowMoves326337.m409;v09865/EN.Certificate.RowMoves3263\
    37.m387 v11131/EN.Certificate.RowMoves326337.m410;v09921/EN.Certificate.RowMoves326337.m387 v1\
    1192/EN.Certificate.RowMoves326337.m410;v09935/EN.Certificate.RowMoves326337.m387 v11179/EN.Ce\
    rtificate.RowMoves326337.m410;v09816/EN.Certificate.RowMoves326337.m387 v11091/EN.Certificate.\
    RowMoves326337.m411;v09907/EN.Certificate.RowMoves326337.m387 v11172/EN.Certificate.RowMoves32\
    6337.m411;v09942/EN.Certificate.RowMoves326337.m387 v11185/EN.Certificate.RowMoves326337.m411;\
    v07338/EN.Certificate.RowMoves326337.m388 v10146/EN.Certificate.RowMoves326337.m413;v07345/EN.\
    Certificate.RowMoves326337.m388 v10158/EN.Certificate.RowMoves326337.m413;v07303/EN.Certificat\
    e.RowMoves326337.m390 v10071/EN.Certificate.RowMoves326337.m413;v07326/EN.Certificate.RowMoves\
    326337.m390 v10139/EN.Certificate.RowMoves326337.m413;v07332/EN.Certificate.RowMoves326337.m39\
    0 v10079/EN.Certificate.RowMoves326337.m412;v07351/EN.Certificate.RowMoves326337.m390 v10172/E\
    N.Certificate.RowMoves326337.m413;v10120/EN.Certificate.RowMoves326337.m392 v11356/EN.Certific\
    ate.RowMoves326337.m414;v10153/EN.Certificate.RowMoves326337.m392 v11417/EN.Certificate.RowMov\
    es326337.m414;v10167/EN.Certificate.RowMoves326337.m392 v11404/EN.Certificate.RowMoves326337.m\
    414;v10073/EN.Certificate.RowMoves326337.m392 v11316/EN.Certificate.RowMoves326337.m415;v10141\
    /EN.Certificate.RowMoves326337.m392 v11397/EN.Certificate.RowMoves326337.m415;v10080/EN.Certif\
    icate.RowMoves326337.m393 v11277/EN.Certificate.RowMoves326337.m415;v10174/EN.Certificate.RowM\
    oves326337.m392 v11410/EN.Certificate.RowMoves326337.m415;v07656/EN.Certificate.RowMoves326337\
    .m394 v10538/EN.Certificate.RowMoves326337.m416;v07667/EN.Certificate.RowMoves326337.m394 v105\
    59/EN.Certificate.RowMoves326337.m416;v07632/EN.Certificate.RowMoves326337.m396 v10426/EN.Cert\
    ificate.RowMoves326337.m416;v07649/EN.Certificate.RowMoves326337.m396 v10531/EN.Certificate.Ro\
    wMoves326337.m416;v07662/EN.Certificate.RowMoves326337.m396 v10545/EN.Certificate.RowMoves3263\
    37.m416;v07673/EN.Certificate.RowMoves326337.m396 v10573/EN.Certificate.RowMoves326337.m416;v1\
    0484/EN.Certificate.RowMoves326337.m398 v11541/EN.Certificate.RowMoves326337.m417;v10554/EN.Ce\
    rtificate.RowMoves326337.m398 v11591/EN.Certificate.RowMoves326337.m417;v10568/EN.Certificate.\
    RowMoves326337.m398 v11559/EN.Certificate.RowMoves326337.m418;v10428/EN.Certificate.RowMoves32\
    6337.m398 v11496/EN.Certificate.RowMoves326337.m419;v10533/EN.Certificate.RowMoves326337.m398 \
    v11579/EN.Certificate.RowMoves326337.m419;v10547/EN.Certificate.RowMoves326337.m398 v11514/EN.\
    Certificate.RowMoves326337.m420;v10575/EN.Certificate.RowMoves326337.m398 v11585/EN.Certificat\
    e.RowMoves326337.m419;v07957/EN.Certificate.RowMoves326337.m399 v10833/EN.Certificate.RowMoves\
    326337.m422;v07970/EN.Certificate.RowMoves326337.m399 v10852/EN.Certificate.RowMoves326337.m42\
    2;v07880/EN.Certificate.RowMoves326337.m400 v10746/EN.Certificate.RowMoves326337.m422;v07950/E\
    N.Certificate.RowMoves326337.m400 v10826/EN.Certificate.RowMoves326337.m422;v07918/EN.Certific\
    ate.RowMoves326337.m400 v10754/EN.Certificate.RowMoves326337.m421;v07963/EN.Certificate.RowMov\
    es326337.m400 v10838/EN.Certificate.RowMoves326337.m422;v07976/EN.Certificate.RowMoves326337.m\
    400 v10866/EN.Certificate.RowMoves326337.m422;v10802/EN.Certificate.RowMoves326337.m401 v11696\
    /EN.Certificate.RowMoves326337.m423;v10847/EN.Certificate.RowMoves326337.m401 v11746/EN.Certif\
    icate.RowMoves326337.m423;v10861/EN.Certificate.RowMoves326337.m401 v11714/EN.Certificate.RowM\
    oves326337.m424;v10748/EN.Certificate.RowMoves326337.m401 v11651/EN.Certificate.RowMoves326337\
    .m425;v10828/EN.Certificate.RowMoves326337.m401 v11734/EN.Certificate.RowMoves326337.m425;v107\
    55/EN.Certificate.RowMoves326337.m402 v11626/EN.Certificate.RowMoves326337.m425;v10840/EN.Cert\
    ificate.RowMoves326337.m401 v11669/EN.Certificate.RowMoves326337.m426;v10868/EN.Certificate.Ro\
    wMoves326337.m401 v11740/EN.Certificate.RowMoves326337.m425;v01563/EN.Certificate.RowMoves3263\
    37.m14;v01642/EN.Certificate.RowMoves326337.m14;v01486/EN.Certificate.RowMoves326337.m15;v0162\
    3/EN.Certificate.RowMoves326337.m15"

/-- The block column at an offset from column 000 in row 046. -/
noncomputable def Row046From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 046 from column 000. -/
def Row046From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 46) (Row046From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row046From000Witnesses[j.val]?.getD []) (Row046From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 046 from column 000. -/
abbrev Row046From000Claim (j : Fin 116) : Prop := Row046From000Test j = true

theorem Row046From000Tail : ∀ j : Fin 70, Row046From000Claim (indexAfter (n := 116) 46 j) := by
  exact RowCheck326337.sound (fun j : Fin 70 => Row046From000Test (indexAfter (n := 116) 46 j))
    (by checked_rfl)

theorem Row046From000Check : ∀ j : Fin 116, 46 ≤ j.val + 0 → Row046From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 46) Row046From000Tail j hupper


theorem Row046From000OK (j : Fin 116) (hupper : 46 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 46).val] = some F ∧
      decodeFlag root block.flags[(Row046From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row046From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row046From000Check j hupper)



/-- The pattern keys and flag relabelings for row 047 starting at column 000. -/
noncomputable def Row047From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04402 v06864;v04420 v06891;v06872 v09410;\
      v06926 v09434;v06938 v09434;v06827 v09371;v06919 v09415;v06871 v09371;v06925 v09421;v015\
      45;v07163 v09870;v01603;v07176 v09884;v01466;v07110 v09807;v01561;v07136 v09863;v07183 v\
      09898;v09872 v11124;v09956 v11165;v09970 v11144;v09823 v11084;v09914 v11130;v09977 v1115\
      1;v07363 v10119;v07374 v10132;v07309 v10064;v07337 v10118;v07337 v10065;v07380 v10133;v1\
      0120 v11349;v10167 v11390;v10153 v11369;v10080 v11309;v10147 v11355;v10073 v11270;v1016\
      0 v11376;v07686 v10489;v07697 v10510;v07638 v10419;v07655 v10482;v07666 v10496;v07701 v1\
      0524;v10491 v11534;v10596 v11572;v10610 v11553;v10435 v11489;v10540 v11540;v10589 v11507\
      \x3bv10617 v11558;v07989 v10801;v08009 v10819;v07886 v10739;v07956 v10800;v07924 v10740;\
      v07995 v10807;v08016 v10820;v10802 v11689;v10861 v11727;v10847 v11708;v10755 v11644;v108\
      34 v11695;v10748 v11619;v10840 v11662;v10854 v11713;v01544;v01602;v01465;v01560"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04402/EN.Certificate.RowMoves326337.m382 \
      v06864/EN.Certificate.RowMoves326337.m403;v04420/EN.Certificate.RowMoves326337.m381 v068\
      91/EN.Certificate.RowMoves326337.m403;v06872/EN.Certificate.RowMoves326337.m383 v09410/E\
      N.Certificate.RowMoves326337.m407;v06926/EN.Certificate.RowMoves326337.m383 v09434/EN.Ce\
      rtificate.RowMoves326337.m407;v06938/EN.Certificate.RowMoves326337.m384 v09434/EN.Certif\
      icate.RowMoves326337.m408;v06827/EN.Certificate.RowMoves326337.m384 v09371/EN.Certificat\
      e.RowMoves326337.m407;v06919/EN.Certificate.RowMoves326337.m384 v09415/EN.Certificate.Ro\
      wMoves326337.m407;v06871/EN.Certificate.RowMoves326337.m384 v09371/EN.Certificate.RowMov\
      es326337.m408;v06925/EN.Certificate.RowMoves326337.m384 v09421/EN.Certificate.RowMoves32\
      6337.m407;v01545/EN.Certificate.RowMoves326337.m15;v07163/EN.Certificate.RowMoves326337.\
      m386 v09870/EN.Certificate.RowMoves326337.m409;v01603/EN.Certificate.RowMoves326337.m15;\
      v07176/EN.Certificate.RowMoves326337.m386 v09884/EN.Certificate.RowMoves326337.m409;v014\
      66/EN.Certificate.RowMoves326337.m15;v07110/EN.Certificate.RowMoves326337.m386 v09807/EN\
      .Certificate.RowMoves326337.m409;v01561/EN.Certificate.RowMoves326337.m15;v07136/EN.Cert\
      ificate.RowMoves326337.m386 v09863/EN.Certificate.RowMoves326337.m409;v07183/EN.Certific\
      ate.RowMoves326337.m386 v09898/EN.Certificate.RowMoves326337.m409;v09872/EN.Certificate.\
      RowMoves326337.m387 v11124/EN.Certificate.RowMoves326337.m411;v09956/EN.Certificate.RowM\
      oves326337.m387 v11165/EN.Certificate.RowMoves326337.m411;v09970/EN.Certificate.RowMoves\
      326337.m387 v11144/EN.Certificate.RowMoves326337.m411;v09823/EN.Certificate.RowMoves3263\
      37.m387 v11084/EN.Certificate.RowMoves326337.m411;v09914/EN.Certificate.RowMoves326337.m\
      387 v11130/EN.Certificate.RowMoves326337.m411;v09977/EN.Certificate.RowMoves326337.m387 \
      v11151/EN.Certificate.RowMoves326337.m411;v07363/EN.Certificate.RowMoves326337.m390 v101\
      19/EN.Certificate.RowMoves326337.m412;v07374/EN.Certificate.RowMoves326337.m390 v10132/E\
      N.Certificate.RowMoves326337.m413;v07309/EN.Certificate.RowMoves326337.m390 v10064/EN.Ce\
      rtificate.RowMoves326337.m413;v07337/EN.Certificate.RowMoves326337.m390 v10118/EN.Certif\
      icate.RowMoves326337.m413;v07337/EN.Certificate.RowMoves326337.m391 v10065/EN.Certificat\
      e.RowMoves326337.m412;v07380/EN.Certificate.RowMoves326337.m390 v10133/EN.Certificate.Ro\
      wMoves326337.m412;v10120/EN.Certificate.RowMoves326337.m393 v11349/EN.Certificate.RowMov\
      es326337.m415;v10167/EN.Certificate.RowMoves326337.m393 v11390/EN.Certificate.RowMoves32\
      6337.m415;v10153/EN.Certificate.RowMoves326337.m393 v11369/EN.Certificate.RowMoves326337\
      .m415;v10080/EN.Certificate.RowMoves326337.m392 v11309/EN.Certificate.RowMoves326337.m41\
      5;v10147/EN.Certificate.RowMoves326337.m392 v11355/EN.Certificate.RowMoves326337.m415;v1\
      0073/EN.Certificate.RowMoves326337.m393 v11270/EN.Certificate.RowMoves326337.m415;v10160\
      /EN.Certificate.RowMoves326337.m393 v11376/EN.Certificate.RowMoves326337.m415;v07686/EN.\
      Certificate.RowMoves326337.m396 v10489/EN.Certificate.RowMoves326337.m416;v07697/EN.Cert\
      ificate.RowMoves326337.m396 v10510/EN.Certificate.RowMoves326337.m416;v07638/EN.Certific\
      ate.RowMoves326337.m396 v10419/EN.Certificate.RowMoves326337.m416;v07655/EN.Certificate.\
      RowMoves326337.m396 v10482/EN.Certificate.RowMoves326337.m416;v07666/EN.Certificate.RowM\
      oves326337.m397 v10496/EN.Certificate.RowMoves326337.m416;v07701/EN.Certificate.RowMoves\
      326337.m396 v10524/EN.Certificate.RowMoves326337.m416;v10491/EN.Certificate.RowMoves3263\
      37.m398 v11534/EN.Certificate.RowMoves326337.m419;v10596/EN.Certificate.RowMoves326337.m\
      398 v11572/EN.Certificate.RowMoves326337.m419;v10610/EN.Certificate.RowMoves326337.m398 \
      v11553/EN.Certificate.RowMoves326337.m419;v10435/EN.Certificate.RowMoves326337.m398 v114\
      89/EN.Certificate.RowMoves326337.m419;v10540/EN.Certificate.RowMoves326337.m398 v11540/E\
      N.Certificate.RowMoves326337.m419;v10589/EN.Certificate.RowMoves326337.m398 v11507/EN.Ce\
      rtificate.RowMoves326337.m420;v10617/EN.Certificate.RowMoves326337.m398 v11558/EN.Certif\
      icate.RowMoves326337.m419;v07989/EN.Certificate.RowMoves326337.m400 v10801/EN.Certificat\
      e.RowMoves326337.m421;v08009/EN.Certificate.RowMoves326337.m400 v10819/EN.Certificate.Ro\
      wMoves326337.m422;v07886/EN.Certificate.RowMoves326337.m400 v10739/EN.Certificate.RowMov\
      es326337.m422;v07956/EN.Certificate.RowMoves326337.m400 v10800/EN.Certificate.RowMoves32\
      6337.m422;v07924/EN.Certificate.RowMoves326337.m400 v10740/EN.Certificate.RowMoves326337\
      .m421;v07995/EN.Certificate.RowMoves326337.m400 v10807/EN.Certificate.RowMoves326337.m42\
      2;v08016/EN.Certificate.RowMoves326337.m400 v10820/EN.Certificate.RowMoves326337.m421;v1\
      0802/EN.Certificate.RowMoves326337.m402 v11689/EN.Certificate.RowMoves326337.m425;v10861\
      /EN.Certificate.RowMoves326337.m402 v11727/EN.Certificate.RowMoves326337.m425;v10847/EN.\
      Certificate.RowMoves326337.m402 v11708/EN.Certificate.RowMoves326337.m425;v10755/EN.Cert\
      ificate.RowMoves326337.m401 v11644/EN.Certificate.RowMoves326337.m425;v10834/EN.Certific\
      ate.RowMoves326337.m401 v11695/EN.Certificate.RowMoves326337.m425;v10748/EN.Certificate.\
      RowMoves326337.m402 v11619/EN.Certificate.RowMoves326337.m425;v10840/EN.Certificate.RowM\
      oves326337.m402 v11662/EN.Certificate.RowMoves326337.m426;v10854/EN.Certificate.RowMoves\
      326337.m402 v11713/EN.Certificate.RowMoves326337.m425;v01544/EN.Certificate.RowMoves3263\
      37.m15;v01602/EN.Certificate.RowMoves326337.m15;v01465/EN.Certificate.RowMoves326337.m15\
      \x3bv01560/EN.Certificate.RowMoves326337.m15"

/-- The block column at an offset from column 000 in row 047. -/
noncomputable def Row047From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 047 from column 000. -/
def Row047From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 47) (Row047From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row047From000Witnesses[j.val]?.getD []) (Row047From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 047 from column 000. -/
abbrev Row047From000Claim (j : Fin 116) : Prop := Row047From000Test j = true

theorem Row047From000Tail : ∀ j : Fin 69, Row047From000Claim (indexAfter (n := 116) 47 j) := by
  exact RowCheck326337.sound (fun j : Fin 69 => Row047From000Test (indexAfter (n := 116) 47 j))
    (by checked_rfl)

theorem Row047From000Check : ∀ j : Fin 116, 47 ≤ j.val + 0 → Row047From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 47) Row047From000Tail j hupper


theorem Row047From000OK (j : Fin 116) (hupper : 47 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 47).val] = some F ∧
      decodeFlag root block.flags[(Row047From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row047From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row047From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows040From000
end
end
end
