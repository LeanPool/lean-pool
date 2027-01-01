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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P024
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P026
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block310Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock310.B0002
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock310.B0004
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock310.B0006

/-! Check gluing witnesses and row contributions for certificate block 310. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows000From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03816 v04821;v03822 v04801;v00859;v03828 v04827;v00784;v03881 v05007;v00821;v0388\
      7 v05050;v00858;v03896 v05054;v03896 v05035;v03985 v05240;v04029 v05345;v04010 v05282;v0\
      4049 v05359;v04042 v05352;v00783;v03909 v05427;v00820;v03928 v05453;v00857;v03941 v05465\
      \x3bv03948 v05458;v04085 v05559;v04103 v05622;v04085 v05517;v04115 v05643;v04115 v05629;\
      v04502 v06227;v04519 v06304;v04531 v06332;v04531 v06311;v04537 v06318;v04577 v06479;v046\
      01 v06556;v04577 v06430;v04619 v06584;v04612 v06563;v04619 v06570;v00782;v04705 v07023;v\
      00819;v04700 v07043;v00856;v04726 v07070;v04719 v07056;v04763 v07141;v04788 v07161;v0479\
      4 v07115;v04808 v07188;v04815 v07174;v05000 v07419;v05018 v07444;v05036 v07468;v05029 v0\
      7430;v05043 v07456;v05233 v07509;v05310 v07534;v05275 v07491;v05331 v07558;v05324 v07520\
      \x3bv05338 v07546;v05420 v07576;v05415 v07600;v05441 v07622;v05434 v07586;v05448 v07611;\
      v05552 v07660;v05587 v07684;v05510 v07643;v05615 v07706;v05601 v07670;v05608 v07695;v062\
      20 v07833;v06262 v07846;v06297 v07859;v06276 v07741;v06283 v07773;v06290 v07806;v06472 v\
      08033;v06514 v08046;v06423 v07903;v06549 v08059;v06528 v07941;v06535 v07973;v06542 v0800\
      6;v00780;v00817;v00854"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03816/m10290 v04821/m10329;v03822/m10291 v04801/m10330;v00859/m10097;v03828/m10290 v048\
    27/m10329;v00784/m10097;v03881/m10295 v05007/m10331;v00821/m10097;v03887/m10295 v05050/m10331;\
    v00858/m10097;v03896/m10297 v05054/m10332;v03896/m10299 v05035/m10332;v03985/m10301 v05240/m10\
    333;v04029/m10301 v05345/m10333;v04010/m10301 v05282/m10333;v04049/m10301 v05359/m10333;v04042\
    /m10301 v05352/m10333;v00783/m10097;v03909/m10303 v05427/m10334;v00820/m10097;v03928/m10303 v0\
    5453/m10335;v00857/m10097;v03941/m10303 v05465/m10335;v03948/m10303 v05458/m10335;v04085/m1030\
    5 v05559/m10336;v04103/m10305 v05622/m10336;v04085/m10307 v05517/m10336;v04115/m10305 v05643/m\
    10336;v04115/m10307 v05629/m10336;v04502/m10309 v06227/m10337;v04519/m10309 v06304/m10337;v045\
    31/m10309 v06332/m10337;v04531/m10311 v06311/m10337;v04537/m10309 v06318/m10337;v04577/m10313 \
    v06479/m10338;v04601/m10313 v06556/m10338;v04577/m10315 v06430/m10338;v04619/m10313 v06584/m10\
    338;v04612/m10313 v06563/m10338;v04619/m10315 v06570/m10338;v00782/m10097;v04705/m10317 v07023\
    /m10339;v00819/m10097;v04700/m10318 v07043/m10339;v00856/m10097;v04726/m10318 v07070/m10339;v0\
    4719/m10318 v07056/m10339;v04763/m10319 v07141/m10341;v04788/m10319 v07161/m10341;v04794/m1031\
    9 v07115/m10341;v04808/m10319 v07188/m10341;v04815/m10319 v07174/m10341;v05000/m10321 v07419/m\
    10343;v05018/m10321 v07444/m10343;v05036/m10321 v07468/m10343;v05029/m10322 v07430/m10345;v050\
    43/m10321 v07456/m10345;v05233/m10323 v07509/m10347;v05310/m10323 v07534/m10347;v05275/m10323 \
    v07491/m10347;v05331/m10323 v07558/m10347;v05324/m10323 v07520/m10349;v05338/m10323 v07546/m10\
    349;v05420/m10325 v07576/m10351;v05415/m10325 v07600/m10351;v05441/m10325 v07622/m10351;v05434\
    /m10325 v07586/m10353;v05448/m10325 v07611/m10353;v05552/m10326 v07660/m10355;v05587/m10326 v0\
    7684/m10355;v05510/m10326 v07643/m10355;v05615/m10326 v07706/m10355;v05601/m10326 v07670/m1035\
    7;v05608/m10326 v07695/m10357;v06220/m10327 v07833/m10359;v06262/m10327 v07846/m10359;v06297/m\
    10327 v07859/m10359;v06276/m10327 v07741/m10359;v06283/m10327 v07773/m10359;v06290/m10327 v078\
    06/m10359;v06472/m10328 v08033/m10361;v06514/m10328 v08046/m10361;v06423/m10328 v07903/m10361;\
    v06549/m10328 v08059/m10361;v06528/m10328 v07941/m10361;v06535/m10328 v07973/m10361;v06542/m10\
    328 v08006/m10361;v00780/m10097;v00817/m10097;v00854/m10097"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 006 from column 000. -/
def Row006From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 95) : Prop := Row006From000Test j = true

theorem Row006From000Tail : ∀ j : Fin 89, Row006From000Claim (indexAfter (n := 95) 6 j) := by
  exact RowCheck000325.sound (fun j : Fin 89 => Row006From000Test (indexAfter (n := 95) 6 j))
    (by checked_rfl)

theorem Row006From000Check : ∀ j : Fin 95, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 95) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v03822 v04794;v00859;v03828 v04808;v00784;v03881 v05000;v00837;v03892 v05025;v0085\
      8;v03896 v05036;v03896 v05029;v03985 v05233;v04035 v05317;v04010 v05275;v04049 v05331;v0\
      4042 v05324;v00783;v03909 v05420;v00836;v03934 v05427;v00857;v03941 v05441;v03948 v05434\
      \x3bv04085 v05552;v04108 v05594;v04085 v05510;v04115 v05615;v04115 v05601;v04502 v06220;\
      v04524 v06269;v04531 v06297;v04531 v06276;v04537 v06283;v04577 v06472;v04606 v06521;v045\
      77 v06423;v04619 v06549;v04612 v06528;v04619 v06535;v00781;v04712 v07023;v00835;v04712 v\
      07049;v00855;v04738 v07070;v04738 v07063;v04769 v07141;v04801 v07167;v04801 v07115;v0482\
      7 v07188;v04833 v07181;v05007 v07419;v05025 v07450;v05054 v07468;v05035 v07430;v05061 v0\
      7461;v05240 v07509;v05317 v07540;v05282 v07491;v05359 v07558;v05352 v07520;v05366 v07551\
      \x3bv05427 v07576;v05427 v07606;v05465 v07622;v05458 v07586;v05465 v07615;v05559 v07660;\
      v05594 v07690;v05517 v07643;v05643 v07706;v05629 v07670;v05636 v07699;v06227 v07833;v062\
      69 v07852;v06332 v07859;v06311 v07741;v06318 v07773;v06325 v07813;v06479 v08033;v06521 v\
      08052;v06430 v07903;v06584 v08059;v06563 v07941;v06570 v07973;v06577 v08013;v00780;v0083\
      4;v00854"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03822/m10294 v04794/m10329;v00859/m10098;v03828/m10292 v04808/m10329;v00784/m10098;v03\
    881/m10296 v05000/m10331;v00837/m10097;v03892/m10295 v05025/m10331;v00858/m10098;v03896/m1029\
    8 v05036/m10331;v03896/m10300 v05029/m10332;v03985/m10302 v05233/m10333;v04035/m10301 v05317/m\
    10333;v04010/m10302 v05275/m10333;v04049/m10302 v05331/m10333;v04042/m10302 v05324/m10333;v007\
    83/m10098;v03909/m10304 v05420/m10335;v00836/m10097;v03934/m10303 v05427/m10335;v00857/m10098;\
    v03941/m10304 v05441/m10335;v03948/m10304 v05434/m10335;v04085/m10306 v05552/m10336;v04108/m10\
    305 v05594/m10336;v04085/m10308 v05510/m10336;v04115/m10306 v05615/m10336;v04115/m10308 v05601\
    /m10336;v04502/m10310 v06220/m10337;v04524/m10309 v06269/m10337;v04531/m10310 v06297/m10337;v0\
    4531/m10312 v06276/m10337;v04537/m10310 v06283/m10337;v04577/m10314 v06472/m10338;v04606/m1031\
    3 v06521/m10338;v04577/m10316 v06423/m10338;v04619/m10314 v06549/m10338;v04612/m10314 v06528/m\
    10338;v04619/m10316 v06535/m10338;v00781/m10098;v04712/m10317 v07023/m10340;v00835/m10098;v047\
    12/m10318 v07049/m10339;v00855/m10098;v04738/m10317 v07070/m10340;v04738/m10318 v07063/m10340;\
    v04769/m10319 v07141/m10342;v04801/m10319 v07167/m10341;v04801/m10320 v07115/m10342;v04827/m10\
    319 v07188/m10342;v04833/m10319 v07181/m10342;v05007/m10321 v07419/m10344;v05025/m10321 v07450\
    /m10343;v05054/m10322 v07468/m10344;v05035/m10322 v07430/m10346;v05061/m10321 v07461/m10345;v0\
    5240/m10323 v07509/m10348;v05317/m10323 v07540/m10347;v05282/m10323 v07491/m10348;v05359/m1032\
    3 v07558/m10348;v05352/m10323 v07520/m10350;v05366/m10323 v07551/m10349;v05427/m10324 v07576/m\
    10352;v05427/m10325 v07606/m10351;v05465/m10325 v07622/m10352;v05458/m10325 v07586/m10354;v054\
    65/m10324 v07615/m10353;v05559/m10326 v07660/m10356;v05594/m10326 v07690/m10355;v05517/m10326 \
    v07643/m10356;v05643/m10326 v07706/m10356;v05629/m10326 v07670/m10358;v05636/m10326 v07699/m10\
    357;v06227/m10327 v07833/m10360;v06269/m10327 v07852/m10359;v06332/m10327 v07859/m10360;v06311\
    /m10327 v07741/m10360;v06318/m10327 v07773/m10360;v06325/m10327 v07813/m10359;v06479/m10328 v0\
    8033/m10362;v06521/m10328 v08052/m10361;v06430/m10328 v07903/m10362;v06584/m10328 v08059/m1036\
    2;v06563/m10328 v07941/m10362;v06570/m10328 v07973/m10362;v06577/m10328 v08013/m10361;v00780/m\
    10098;v00834/m10097;v00854/m10098"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 007 from column 000. -/
def Row007From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 95) : Prop := Row007From000Test j = true

theorem Row007From000Tail : ∀ j : Fin 88, Row007From000Claim (indexAfter (n := 95) 7 j) := by
  exact RowCheck000325.sound (fun j : Fin 88 => Row007From000Test (indexAfter (n := 95) 7 j))
    (by checked_rfl)

theorem Row007From000Check : ∀ j : Fin 95, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 95) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows008From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00234;v00875;v00209;v00779;v00268;v00853;v00244;v00816;v00833;v01155;v01270;v01237;v0\
    1252;v01197;v00197;v01050;v00263;v01066;v00232;v01011;v01032;v01350;v01408;v01371;v01429;v0144\
    5;v01884;v01937;v01974;v01990;v02011;v02127;v02201;v02148;v02259;v02238;v02275;v00198;v01027;v\
    00264;v01061;v00233;v01082;v01100;v01858;v01931;v01931;v01911;v01948;v01318;v01397;v01377;v013\
    14;v01393;v02079;v02195;v02174;v02158;v02074;v02190;v02528;v02544;v02515;v02533;v02541;v02716;\
    v02771;v02618;v02783;v02710;v02765;v02646;v02756;v02722;v02591;v02743;v02684;v03043;v03083;v02\
    917;v03064;v02891;v03014;v02988;v00196;v00262;v00231"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00234/m10074;v00875/m10097;v00209/m10074;v00779/m10099;v00268/m10074;v00853/m10099;v0\
    0244/m10074;v00816/m10099;v00833/m10099;v01155/m10102;v01270/m10102;v01237/m10101;v01252/m1010\
    2;v01197/m10102;v00197/m10074;v01050/m10104;v00263/m10074;v01066/m10104;v00232/m10074;v01011/m\
    10104;v01032/m10104;v01350/m10105;v01408/m10105;v01371/m10106;v01429/m10105;v01445/m10105;v018\
    84/m10107;v01937/m10107;v01974/m10107;v01990/m10107;v02011/m10107;v02127/m10109;v02201/m10109;\
    v02148/m10110;v02259/m10109;v02238/m10109;v02275/m10109;v00198/m10074;v01027/m10287;v00264/m10\
    074;v01061/m10288;v00233/m10074;v01082/m10287;v01100/m10287;v01858/m10111;v01931/m10111;v01931\
    /m10112;v01911/m10111;v01948/m10111;v01318/m10113;v01397/m10113;v01377/m10114;v01314/m10114;v0\
    1393/m10114;v02079/m10115;v02195/m10115;v02174/m10116;v02158/m10116;v02074/m10116;v02190/m1011\
    6;v02528/m10123;v02544/m10122;v02515/m10123;v02533/m10120;v02541/m10289;v02716/m10124;v02771/m\
    10124;v02618/m10125;v02783/m10125;v02710/m10125;v02765/m10125;v02646/m10127;v02756/m10127;v027\
    22/m10127;v02591/m10127;v02743/m10127;v02684/m10126;v03043/m10129;v03083/m10129;v02917/m10128;\
    v03064/m10129;v02891/m10129;v03014/m10128;v02988/m10129;v00196/m10074;v00262/m10074;v00231/m10\
    074"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 008 from column 000. -/
def Row008From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 95) : Prop := Row008From000Test j = true

theorem Row008From000Tail : ∀ j : Fin 87, Row008From000Claim (indexAfter (n := 95) 8 j) := by
  exact RowCheck000325.sound (fun j : Fin 87 => Row008From000Test (indexAfter (n := 95) 8 j))
    (by checked_rfl)

theorem Row008From000Check : ∀ j : Fin 95, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 95) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v03833 v04839;v00800;v03880 v05006;v00858;v03896 v05054;v00874;v03886 v05049;v03\
      891 v05024;v03997 v05254;v04049 v05359;v04022 v05296;v04067 v05394;v04061 v05380;v00799;\
      v03915 v05448;v00857;v03941 v05465;v00873;v03954 v05484;v03960 v05477;v04091 v05580;v041\
      15 v05643;v04097 v05538;v04121 v05685;v04126 v05664;v04508 v06255;v04531 v06332;v04543 v\
      06402;v04548 v06360;v04554 v06381;v04589 v06507;v04619 v06584;v04595 v06458;v04636 v0665\
      4;v04630 v06612;v04641 v06633;v00798;v04719 v07036;v00856;v04726 v07070;v00872;v04745 v0\
      7096;v04750 v07090;v04775 v07154;v04808 v07188;v04808 v07128;v04839 v07214;v04845 v07208\
      \x3bv05006 v07437;v05036 v07468;v05049 v07473;v05024 v07436;v05060 v07467;v05254 v07527;\
      v05331 v07558;v05296 v07496;v05394 v07563;v05380 v07526;v05401 v07557;v05448 v07593;v054\
      41 v07622;v05484 v07626;v05477 v07592;v05489 v07621;v05580 v07677;v05615 v07706;v05538 v\
      07647;v05685 v07710;v05664 v07676;v05678 v07705;v06255 v07839;v06297 v07859;v06402 v0786\
      5;v06360 v07747;v06381 v07779;v06395 v07820;v06507 v08039;v06549 v08059;v06458 v07909;v0\
      6654 v08065;v06612 v07947;v06633 v07979;v06647 v08020;v00797;v00854;v00871"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03833/m10290 v04839/m10329;v00800/m10097;v03880/m10297 v05006/m10332;v00858/m10097;v\
    03896/m10297 v05054/m10332;v00874/m10097;v03886/m10297 v05049/m10332;v03891/m10297 v05024/m103\
    32;v03997/m10301 v05254/m10333;v04049/m10301 v05359/m10333;v04022/m10301 v05296/m10333;v04067/\
    m10301 v05394/m10333;v04061/m10301 v05380/m10333;v00799/m10097;v03915/m10303 v05448/m10334;v00\
    857/m10097;v03941/m10303 v05465/m10335;v00873/m10097;v03954/m10303 v05484/m10335;v03960/m1030\
    3 v05477/m10335;v04091/m10305 v05580/m10336;v04115/m10305 v05643/m10336;v04097/m10307 v05538/m\
    10336;v04121/m10305 v05685/m10336;v04126/m10305 v05664/m10336;v04508/m10309 v06255/m10337;v045\
    31/m10309 v06332/m10337;v04543/m10309 v06402/m10337;v04548/m10309 v06360/m10337;v04554/m10309 \
    v06381/m10337;v04589/m10313 v06507/m10338;v04619/m10313 v06584/m10338;v04595/m10315 v06458/m10\
    338;v04636/m10313 v06654/m10338;v04630/m10313 v06612/m10338;v04641/m10313 v06633/m10338;v00798\
    /m10098;v04719/m10317 v07036/m10339;v00856/m10097;v04726/m10318 v07070/m10339;v00872/m10098;v0\
    4745/m10317 v07096/m10339;v04750/m10317 v07090/m10339;v04775/m10319 v07154/m10341;v04808/m1031\
    9 v07188/m10341;v04808/m10320 v07128/m10341;v04839/m10319 v07214/m10341;v04845/m10319 v07208/m\
    10341;v05006/m10322 v07437/m10343;v05036/m10321 v07468/m10343;v05049/m10322 v07473/m10345;v050\
    24/m10322 v07436/m10345;v05060/m10322 v07467/m10345;v05254/m10323 v07527/m10347;v05331/m10323 \
    v07558/m10347;v05296/m10323 v07496/m10349;v05394/m10323 v07563/m10349;v05380/m10323 v07526/m10\
    349;v05401/m10323 v07557/m10349;v05448/m10324 v07593/m10351;v05441/m10325 v07622/m10351;v05484\
    /m10325 v07626/m10353;v05477/m10325 v07592/m10353;v05489/m10325 v07621/m10353;v05580/m10326 v0\
    7677/m10355;v05615/m10326 v07706/m10355;v05538/m10326 v07647/m10357;v05685/m10326 v07710/m1035\
    7;v05664/m10326 v07676/m10357;v05678/m10326 v07705/m10357;v06255/m10327 v07839/m10359;v06297/m\
    10327 v07859/m10359;v06402/m10327 v07865/m10359;v06360/m10327 v07747/m10359;v06381/m10327 v077\
    79/m10359;v06395/m10327 v07820/m10359;v06507/m10328 v08039/m10361;v06549/m10328 v08059/m10361;\
    v06458/m10328 v07909/m10361;v06654/m10328 v08065/m10361;v06612/m10328 v07947/m10361;v06633/m10\
    328 v07979/m10361;v06647/m10328 v08020/m10361;v00797/m10097;v00854/m10097;v00871/m10097"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 009 from column 000. -/
def Row009From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 95) : Prop := Row009From000Test j = true

theorem Row009From000Tail : ∀ j : Fin 86, Row009From000Claim (indexAfter (n := 95) 9 j) := by
  exact RowCheck000325.sound (fun j : Fin 86 => Row009From000Test (indexAfter (n := 95) 9 j))
    (by checked_rfl)

theorem Row009From000Check : ∀ j : Fin 95, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 95) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows008From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00179;v00763;v00209;v00800;v00213;v00784;v00784;v01119;v01160;v01139;v01160;v0\
      1139;v00178;v01015;v00208;v01036;v00207;v01049;v01070;v01290;v01327;v01306;v01348;v01369\
      \x3bv01846;v01862;v01883;v01883;v01899;v02047;v02084;v02063;v02126;v02105;v02147;v00178;\
      v01015;v00207;v01049;v00208;v01036;v01070;v01846;v01883;v01883;v01862;v01899;v01290;v013\
      48;v01327;v01306;v01369;v02047;v02126;v02105;v02084;v02063;v02147;v02525;v02536;v02536;v\
      02549;v02549;v02637;v02658;v02582;v02713;v02672;v02692;v02637;v02713;v02658;v02582;v0269\
      2;v02672;v03029;v03047;v02874;v03047;v02874;v02971;v02971;v00177;v00206;v00206"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00179/m10073;v00763/m10099;v00209/m10073;v00800/m10099;v00213/m10074;v00784/m10099;\
    v00784/m10100;v01119/m10101;v01160/m10101;v01139/m10101;v01160/m10102;v01139/m10102;v00178/m10\
    074;v01015/m10103;v00208/m10073;v01036/m10103;v00207/m10074;v01049/m10104;v01070/m10103;v01290\
    /m10105;v01327/m10105;v01306/m10106;v01348/m10105;v01369/m10105;v01846/m10107;v01862/m10107;v0\
    1883/m10107;v01883/m10108;v01899/m10107;v02047/m10109;v02084/m10109;v02063/m10110;v02126/m1010\
    9;v02105/m10109;v02147/m10109;v00178/m10073;v01015/m10287;v00207/m10073;v01049/m10288;v00208/m\
    10074;v01036/m10287;v01070/m10287;v01846/m10111;v01883/m10111;v01883/m10112;v01862/m10111;v018\
    99/m10111;v01290/m10113;v01348/m10113;v01327/m10113;v01306/m10114;v01369/m10113;v02047/m10115;\
    v02126/m10115;v02105/m10115;v02084/m10115;v02063/m10116;v02147/m10115;v02525/m10363;v02536/m10\
    117;v02536/m10123;v02549/m10118;v02549/m10364;v02637/m10124;v02658/m10124;v02582/m10124;v02713\
    /m10124;v02672/m10125;v02692/m10124;v02637/m10127;v02713/m10127;v02658/m10127;v02582/m10127;v0\
    2692/m10127;v02672/m10126;v03029/m10128;v03047/m10128;v02874/m10128;v03047/m10129;v02874/m1012\
    9;v02971/m10128;v02971/m10129;v00177/m10074;v00206/m10073;v00206/m10074"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 010 from column 000. -/
def Row010From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 95) : Prop := Row010From000Test j = true

theorem Row010From000Tail : ∀ j : Fin 85, Row010From000Claim (indexAfter (n := 95) 10 j) := by
  exact RowCheck000325.sound (fun j : Fin 85 => Row010From000Test (indexAfter (n := 95) 10 j))
    (by checked_rfl)

theorem Row010From000Check : ∀ j : Fin 95, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 95) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v03798 v04755;v00800;v03809 v04774;v00784;v03804 v04768;v03804 v04762;v03971 v\
      05218;v03996 v05253;v03990 v05246;v03984 v05239;v03977 v05225;v00757;v04699 v07014;v0079\
      4;v04718 v07034;v00777;v04704 v07021;v04725 v07028;v04993 v07410;v05007 v07435;v05000 v0\
      7423;v04999 v07417;v05011 v07429;v04755 v07132;v04774 v07152;v04762 v07139;v04762 v07106\
      \x3bv04780 v07146;v05218 v07500;v05253 v07525;v05246 v07513;v05232 v07507;v05225 v07482;\
      v05260 v07519;v00758;v03900 v05412;v00795;v03913 v05445;v00778;v03907 v05424;v03919 v054\
      31;v04495 v06211;v04507 v06253;v04507 v06232;v04501 v06225;v04512 v06239;v04071 v05542;v\
      04089 v05577;v04083 v05556;v04076 v05500;v04095 v05563;v04564 v06463;v04588 v06505;v0458\
      2 v06484;v04576 v06477;v04569 v06414;v04594 v06491;v05412 v07566;v05445 v07590;v05418 v0\
      7573;v05438 v07584;v05431 v07579;v06211 v07825;v06253 v07838;v06232 v07733;v06218 v07832\
      \x3bv06246 v07798;v06239 v07765;v05542 v07650;v05577 v07674;v05549 v07657;v05500 v07633;\
      v05570 v07668;v05563 v07663;v06463 v08025;v06505 v08038;v06484 v07933;v06470 v08032;v064\
      14 v07895;v06498 v07998;v06491 v07965;v00756;v00793;v00775"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v03798/m10365 v04755/m10388;v00800/m10099;v03809/m10365 v04774/m10388;v00784/m\
      10099;v03804/m10365 v04768/m10388;v03804/m10367 v04762/m10389;v03971/m10368 v05218/m1039\
      0;v03996/m10368 v05253/m10390;v03990/m10368 v05246/m10390;v03984/m10368 v05239/m10390;v0\
      3977/m10368 v05225/m10390;v00757/m10100;v04699/m10369 v07014/m10391;v00794/m10100;v04718\
      /m10369 v07034/m10391;v00777/m10099;v04704/m10370 v07021/m10391;v04725/m10369 v07028/m10\
      391;v04993/m10372 v07410/m10392;v05007/m10371 v07435/m10392;v05000/m10371 v07423/m10392;\
      v04999/m10372 v07417/m10392;v05011/m10372 v07429/m10392;v04755/m10373 v07132/m10394;v047\
      74/m10373 v07152/m10394;v04762/m10373 v07139/m10394;v04762/m10374 v07106/m10394;v04780/m\
      10373 v07146/m10394;v05218/m10375 v07500/m10395;v05253/m10375 v07525/m10395;v05246/m1037\
      5 v07513/m10395;v05232/m10375 v07507/m10395;v05225/m10375 v07482/m10395;v05260/m10375 v0\
      7519/m10395;v00758/m10099;v03900/m10376 v05412/m10397;v00795/m10099;v03913/m10376 v05445\
      /m10397;v00778/m10099;v03907/m10376 v05424/m10397;v03919/m10376 v05431/m10397;v04495/m10\
      377 v06211/m10399;v04507/m10377 v06253/m10399;v04507/m10378 v06232/m10399;v04501/m10377 \
      v06225/m10399;v04512/m10377 v06239/m10399;v04071/m10379 v05542/m10400;v04089/m10379 v055\
      77/m10400;v04083/m10379 v05556/m10400;v04076/m10380 v05500/m10400;v04095/m10379 v05563/m\
      10400;v04564/m10381 v06463/m10401;v04588/m10381 v06505/m10401;v04582/m10381 v06484/m1040\
      1;v04576/m10381 v06477/m10401;v04569/m10382 v06414/m10401;v04594/m10381 v06491/m10401;v0\
      5412/m10383 v07566/m10403;v05445/m10383 v07590/m10403;v05418/m10384 v07573/m10403;v05438\
      /m10383 v07584/m10403;v05431/m10383 v07579/m10403;v06211/m10385 v07825/m10404;v06253/m10\
      385 v07838/m10404;v06232/m10385 v07733/m10404;v06218/m10385 v07832/m10404;v06246/m10385 \
      v07798/m10404;v06239/m10385 v07765/m10404;v05542/m10386 v07650/m10406;v05577/m10386 v076\
      74/m10406;v05549/m10386 v07657/m10406;v05500/m10386 v07633/m10406;v05570/m10386 v07668/m\
      10406;v05563/m10386 v07663/m10406;v06463/m10387 v08025/m10407;v06505/m10387 v08038/m1040\
      7;v06484/m10387 v07933/m10407;v06470/m10387 v08032/m10407;v06414/m10387 v07895/m10407;v0\
      6498/m10387 v07998/m10407;v06491/m10387 v07965/m10407;v00756/m10099;v00793/m10099;v00775\
      /m10099"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 011 from column 000. -/
def Row011From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 95) : Prop := Row011From000Test j = true

theorem Row011From000Tail : ∀ j : Fin 84, Row011From000Claim (indexAfter (n := 95) 11 j) := by
  exact RowCheck000325.sound (fun j : Fin 84 => Row011From000Test (indexAfter (n := 95) 11 j))
    (by checked_rfl)

theorem Row011From000Check : ∀ j : Fin 95, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 95) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows008From000

end
