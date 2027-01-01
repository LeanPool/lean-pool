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
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock310.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows024From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00240;v01092;v00258;v01071;v01106;v01328;v01386;v01328;v01407;v0\
      1407;v01861;v01914;v01935;v01934;v01951;v02082;v02162;v02082;v02198;v02178;v02198;v00204\
      \x3bv01044;v00239;v01005;v00260;v01060;v01026;v01875;v01965;v01983;v01928;v02002;v01337;\
      v01416;v01395;v01355;v01434;v02118;v02250;v02229;v02192;v02135;v02267;v02537;v02523;v025\
      48;v02551;v02531;v02659;v02735;v02604;v02769;v02687;v02747;v02700;v02776;v02755;v02611;v\
      02758;v02703;v03046;v03067;v02894;v03081;v02910;v02991;v03007;v00203;v00238;v00257"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00240/m10073;v01092/m10103;v00258/m10074;v01071/m10104;v01106/m10103;\
    v01328/m10105;v01386/m10105;v01328/m10106;v01407/m10105;v01407/m10106;v01861/m10108;v01914/m10\
    108;v01935/m10107;v01934/m10108;v01951/m10108;v02082/m10109;v02162/m10109;v02082/m10110;v02198\
    /m10109;v02178/m10109;v02198/m10110;v00204/m10073;v01044/m10287;v00239/m10073;v01005/m10288;v0\
    0260/m10074;v01060/m10288;v01026/m10288;v01875/m10111;v01965/m10111;v01983/m10111;v01928/m1011\
    1;v02002/m10111;v01337/m10113;v01416/m10113;v01395/m10113;v01355/m10114;v01434/m10114;v02118/m\
    10115;v02250/m10115;v02229/m10115;v02192/m10115;v02135/m10116;v02267/m10116;v02537/m10363;v025\
    23/m10122;v02548/m10122;v02551/m10119;v02531/m10289;v02659/m10124;v02735/m10124;v02604/m10124;\
    v02769/m10124;v02687/m10125;v02747/m10125;v02700/m10127;v02776/m10127;v02755/m10127;v02611/m10\
    127;v02758/m10126;v02703/m10126;v03046/m10128;v03067/m10128;v02894/m10128;v03081/m10129;v02910\
    /m10129;v02991/m10128;v03007/m10129;v00203/m10073;v00238/m10073;v00257/m10074"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 95) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 71, Row024From000Claim (indexAfter (n := 95) 24 j) := by
  exact RowCheck000325.sound (fun j : Fin 71 => Row024From000Test (indexAfter (n := 95) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 95, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 95) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v03965 v06004;v01071;v03920 v06017;v03947 v06011;v04228 v06269;v0425\
    0 v06304;v04228 v06227;v04243 v06325;v04243 v06311;v05183 v08549;v05197 v08575;v05099 v08588;v\
    05204 v08588;v05134 v08581;v05840 v08725;v05869 v08767;v05840 v08676;v05855 v08795;v05879 v087\
    81;v05855 v08774;v01034;v04964 v09500;v01089;v04939 v09494;v01064;v04952 v09505;v04946 v09497;\
    v06042 v09547;v06029 v09580;v06035 v09526;v05985 v09599;v06049 v09585;v07052 v09787;v07073 v09\
    793;v07026 v09775;v07058 v09755;v07079 v09789;v08628 v09993;v08648 v10014;v08614 v09839;v0856\
    8 v10021;v08640 v09888;v08654 v09965;v05476 v09610;v05469 v09604;v05432 v09564;v05433 v09531;v\
    05475 v09571;v06373 v09718;v06366 v09737;v06345 v09650;v06282 v09729;v06240 v09663;v06380 v097\
    03;v08327 v10041;v08334 v10048;v08269 v10006;v08310 v09901;v08271 v09852;v08329 v09943;v08898 \
    v10190;v08905 v10209;v08835 v10096;v08758 v10201;v08863 v10136;v08709 v10109;v08884 v10175;v01\
    033;v01088;v01062"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v03965/m10419 v06004/m10483;v01071/m10104;v03920/m10419 v06017/m\
      10483;v03947/m10420 v06011/m10484;v04228/m10421 v06269/m10485;v04250/m10421 v06304/m1048\
      5;v04228/m10523 v06227/m10485;v04243/m10422 v06325/m10485;v04243/m10423 v06311/m10485;v0\
      5183/m10424 v08549/m10486;v05197/m10424 v08575/m10486;v05099/m10424 v08588/m10486;v05204\
      /m10424 v08588/m10487;v05134/m10424 v08581/m10486;v05840/m10425 v08725/m10488;v05869/m10\
      425 v08767/m10488;v05840/m10531 v08676/m10488;v05855/m10426 v08795/m10488;v05879/m10425 \
      v08781/m10488;v05855/m10427 v08774/m10488;v01034/m10103;v04964/m10441 v09500/m10496;v010\
      89/m10103;v04939/m10441 v09494/m10564;v01064/m10104;v04952/m10441 v09505/m10498;v04946/m\
      10441 v09497/m10499;v06042/m10442 v09547/m10500;v06029/m10442 v09580/m10500;v06035/m1044\
      2 v09526/m10500;v05985/m10442 v09599/m10500;v06049/m10442 v09585/m10569;v07052/m10444 v0\
      9787/m10501;v07073/m10444 v09793/m10502;v07026/m10444 v09775/m10502;v07058/m10445 v09755\
      /m10502;v07079/m10445 v09789/m10571;v08628/m10446 v09993/m10503;v08648/m10446 v10014/m10\
      503;v08614/m10446 v09839/m10503;v08568/m10446 v10021/m10503;v08640/m10447 v09888/m10503;\
      v08654/m10447 v09965/m10503;v05476/m10460 v09610/m10517;v05469/m10461 v09604/m10517;v054\
      32/m10461 v09564/m10517;v05433/m10460 v09531/m10517;v05475/m10461 v09571/m10516;v06373/m\
      10462 v09718/m10518;v06366/m10462 v09737/m10518;v06345/m10462 v09650/m10518;v06282/m1046\
      2 v09729/m10519;v06240/m10462 v09663/m10519;v06380/m10462 v09703/m10519;v08327/m10464 v1\
      0041/m10520;v08334/m10464 v10048/m10520;v08269/m10464 v10006/m10520;v08310/m10464 v09901\
      /m10520;v08271/m10463 v09852/m10520;v08329/m10463 v09943/m10520;v08898/m10465 v10190/m10\
      521;v08905/m10465 v10209/m10521;v08835/m10465 v10096/m10521;v08758/m10465 v10201/m10522;\
      v08863/m10465 v10136/m10521;v08709/m10465 v10109/m10522;v08884/m10465 v10175/m10522;v010\
      33/m10103;v01088/m10103;v01062/m10104"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 95) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 70, Row025From000Claim (indexAfter (n := 95) 25 j) := by
  exact RowCheck000325.sound (fun j : Fin 70 => Row025From000Test (indexAfter (n := 95) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 95, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 95) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows024From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00227;v01016;v01037;v01349;v01407;v01370;v01428;v01444;v01882;v0193\
    5;v01972;v01988;v02009;v02124;v02198;v02145;v02256;v02235;v02273;v00194;v01025;v00260;v01060;v\
    00229;v01080;v01099;v01856;v01928;v01928;v01909;v01946;v01316;v01395;v01376;v01313;v01392;v020\
    76;v02192;v02172;v02156;v02072;v02188;v02529;v02548;v02517;v02537;v02543;v02714;v02769;v02616;\
    v02781;v02708;v02763;v02645;v02755;v02721;v02590;v02742;v02682;v03041;v03081;v02915;v03062;v02\
    889;v03012;v02986;v00191;v00257;v00226"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00227/m10074;v01016/m10104;v01037/m10104;v01349/m10105;v01407/m1010\
    5;v01370/m10106;v01428/m10105;v01444/m10105;v01882/m10107;v01935/m10107;v01972/m10107;v01988/m\
    10108;v02009/m10107;v02124/m10109;v02198/m10109;v02145/m10110;v02256/m10109;v02235/m10109;v022\
    73/m10109;v00194/m10074;v01025/m10287;v00260/m10074;v01060/m10288;v00229/m10074;v01080/m10287;\
    v01099/m10287;v01856/m10111;v01928/m10111;v01928/m10112;v01909/m10111;v01946/m10111;v01316/m10\
    113;v01395/m10113;v01376/m10114;v01313/m10114;v01392/m10114;v02076/m10115;v02192/m10115;v02172\
    /m10116;v02156/m10116;v02072/m10116;v02188/m10116;v02529/m10123;v02548/m10122;v02517/m10123;v0\
    2537/m10120;v02543/m10123;v02714/m10124;v02769/m10124;v02616/m10125;v02781/m10125;v02708/m1012\
    5;v02763/m10125;v02645/m10127;v02755/m10127;v02721/m10127;v02590/m10127;v02742/m10127;v02682/m\
    10126;v03041/m10129;v03081/m10129;v02915/m10128;v03062/m10129;v02889/m10129;v03012/m10128;v029\
    86/m10129;v00191/m10074;v00257/m10074;v00226/m10074"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 95) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 69, Row026From000Claim (indexAfter (n := 95) 26 j) := by
  exact RowCheck000325.sound (fun j : Fin 69 => Row026From000Test (indexAfter (n := 95) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 95, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 95) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v03901 v06056;v03908 v06043;v04233 v06290;v04243 v06325;v0423\
      7 v06248;v04214 v06388;v04220 v06353;v05092 v08562;v05099 v08588;v05071 v08622;v05106 v0\
      8635;v05078 v08608;v05845 v08753;v05855 v08795;v05849 v08704;v05826 v08893;v05862 v08858\
      \x3bv05832 v08830;v01048;v04965 v09497;v01064;v04952 v09505;v01009;v04940 v09493;v04958 \
      v09502;v05991 v09573;v05985 v09599;v05985 v09532;v05972 v09605;v05997 v09591;v07019 v097\
      66;v07026 v09775;v07012 v09759;v07018 v09748;v07025 v09771;v08561 v10000;v08568 v10021;v\
      08554 v09846;v08542 v10035;v08560 v09895;v08567 v09972;v05446 v09571;v05432 v09564;v0541\
      3 v09538;v05419 v09517;v05439 v09551;v06289 v09723;v06282 v09729;v06275 v09657;v06261 v0\
      9710;v06219 v09642;v06296 v09682;v08255 v09999;v08269 v10006;v08229 v09985;v08248 v09880\
      \x3bv08236 v09831;v08262 v09922;v08751 v10195;v08758 v10201;v08730 v10103;v08716 v10182;\
      v08737 v10128;v08667 v10088;v08744 v10154;v01046;v01062;v01007"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v03901/m10419 v06056/m10483;v03908/m10420 v06043/m10484;v04233/m104\
    22 v06290/m10485;v04243/m10422 v06325/m10485;v04237/m10422 v06248/m10485;v04214/m10422 v06388/\
    m10485;v04220/m10422 v06353/m10485;v05092/m10424 v08562/m10486;v05099/m10424 v08588/m10486;v05\
    071/m10424 v08622/m10486;v05106/m10424 v08635/m10486;v05078/m10424 v08608/m10486;v05845/m1042\
    6 v08753/m10488;v05855/m10426 v08795/m10488;v05849/m10426 v08704/m10488;v05826/m10426 v08893/m\
    10488;v05862/m10426 v08858/m10488;v05832/m10426 v08830/m10488;v01048/m10104;v04965/m10440 v094\
    97/m10498;v01064/m10104;v04952/m10441 v09505/m10498;v01009/m10104;v04940/m10440 v09493/m10498;\
    v04958/m10440 v09502/m10498;v05991/m10442 v09573/m10500;v05985/m10442 v09599/m10500;v05985/m10\
    443 v09532/m10569;v05972/m10442 v09605/m10569;v05997/m10442 v09591/m10569;v07019/m10444 v09766\
    /m10502;v07026/m10444 v09775/m10502;v07012/m10445 v09759/m10502;v07018/m10445 v09748/m10502;v0\
    7025/m10445 v09771/m10502;v08561/m10446 v10000/m10503;v08568/m10446 v10021/m10503;v08554/m1044\
    7 v09846/m10503;v08542/m10447 v10035/m10503;v08560/m10447 v09895/m10503;v08567/m10447 v09972/m\
    10503;v05446/m10461 v09571/m10517;v05432/m10461 v09564/m10517;v05413/m10461 v09538/m10517;v054\
    19/m10461 v09517/m10517;v05439/m10461 v09551/m10517;v06289/m10462 v09723/m10519;v06282/m10462 \
    v09729/m10519;v06275/m10462 v09657/m10518;v06261/m10462 v09710/m10519;v06219/m10462 v09642/m10\
    519;v06296/m10462 v09682/m10519;v08255/m10464 v09999/m10520;v08269/m10464 v10006/m10520;v08229\
    /m10464 v09985/m10520;v08248/m10464 v09880/m10520;v08236/m10464 v09831/m10520;v08262/m10464 v0\
    9922/m10520;v08751/m10465 v10195/m10522;v08758/m10465 v10201/m10522;v08730/m10465 v10103/m1052\
    1;v08716/m10465 v10182/m10522;v08737/m10465 v10128/m10522;v08667/m10465 v10088/m10522;v08744/m\
    10465 v10154/m10522;v01046/m10104;v01062/m10104;v01007/m10104"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 95) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 68, Row027From000Claim (indexAfter (n := 95) 27 j) := by
  exact RowCheck000325.sound (fun j : Fin 68 => Row027From000Test (indexAfter (n := 95) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 95, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 95) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows024From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v03933 v06036;v04244 v06283;v04254 v06318;v04244 v06241;v04227 v06\
    374;v04227 v06346;v05155 v08569;v05162 v08595;v05085 v08629;v05169 v08642;v05120 v08615;v0585\
    6 v08760;v05873 v08802;v05856 v08711;v05839 v08900;v05878 v08865;v05839 v08837;v01068;v04983 v\
    09506;v01103;v04957 v09503;v01030;v04947 v09499;v04977 v09507;v06016 v09566;v06010 v09592;v060\
    10 v09533;v05978 v09611;v06022 v09598;v07066 v09776;v07086 v09797;v07032 v09786;v07065 v09756;\
    v07085 v09778;v08587 v10007;v08594 v10028;v08580 v09853;v08548 v10042;v08586 v09902;v08593 v09\
    979;v05464 v09597;v05457 v09590;v05425 v09545;v05426 v09524;v05463 v09557;v06324 v09730;v0631\
    7 v09742;v06310 v09664;v06268 v09717;v06226 v09649;v06331 v09689;v08286 v10020;v08293 v10027;v\
    08241 v09992;v08281 v09887;v08243 v09838;v08288 v09929;v08793 v10202;v08800 v10214;v08772 v101\
    10;v08723 v10189;v08779 v10135;v08674 v10095;v08786 v10161;v01067;v01101;v01028"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v03933/m10419 v06036/m10483;v04244/m10421 v06283/m10485;v04254/m10\
    422 v06318/m10485;v04244/m10523 v06241/m10485;v04227/m10422 v06374/m10485;v04227/m10423 v06346\
    /m10485;v05155/m10424 v08569/m10486;v05162/m10424 v08595/m10486;v05085/m10424 v08629/m10486;v0\
    5169/m10424 v08642/m10487;v05120/m10424 v08615/m10486;v05856/m10425 v08760/m10488;v05873/m1042\
    6 v08802/m10488;v05856/m10531 v08711/m10488;v05839/m10426 v08900/m10488;v05878/m10426 v08865/m\
    10488;v05839/m10427 v08837/m10488;v01068/m10103;v04983/m10440 v09506/m10497;v01103/m10104;v049\
    57/m10441 v09503/m10564;v01030/m10104;v04947/m10440 v09499/m10562;v04977/m10441 v09507/m10563;\
    v06016/m10442 v09566/m10500;v06010/m10442 v09592/m10500;v06010/m10443 v09533/m10500;v05978/m10\
    442 v09611/m10569;v06022/m10442 v09598/m10569;v07066/m10444 v09776/m10501;v07086/m10444 v09797\
    /m10502;v07032/m10445 v09786/m10502;v07065/m10445 v09756/m10501;v07085/m10445 v09778/m10571;v0\
    8587/m10446 v10007/m10503;v08594/m10446 v10028/m10503;v08580/m10447 v09853/m10503;v08548/m1044\
    7 v10042/m10503;v08586/m10447 v09902/m10503;v08593/m10447 v09979/m10503;v05464/m10460 v09597/m\
    10517;v05457/m10461 v09590/m10517;v05425/m10461 v09545/m10517;v05426/m10460 v09524/m10517;v054\
    63/m10461 v09557/m10516;v06324/m10462 v09730/m10518;v06317/m10462 v09742/m10519;v06310/m10462 \
    v09664/m10518;v06268/m10462 v09717/m10519;v06226/m10462 v09649/m10519;v06331/m10462 v09689/m10\
    519;v08286/m10464 v10020/m10520;v08293/m10464 v10027/m10520;v08241/m10464 v09992/m10520;v08281\
    /m10464 v09887/m10520;v08243/m10463 v09838/m10520;v08288/m10463 v09929/m10520;v08793/m10465 v1\
    0202/m10521;v08800/m10465 v10214/m10522;v08772/m10465 v10110/m10521;v08723/m10465 v10189/m1052\
    2;v08779/m10465 v10135/m10522;v08674/m10465 v10095/m10522;v08786/m10465 v10161/m10522;v01067/m\
    10103;v01101/m10104;v01028/m10104"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 95) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 67, Row028From000Claim (indexAfter (n := 95) 28 j) := by
  exact RowCheck000325.sound (fun j : Fin 67 => Row028From000Test (indexAfter (n := 95) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 95, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 95) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04323 v06715;v04335 v06721;v04329 v06674;v04341 v06734;v04348 v0\
    6728;v06213 v09093;v06227 v09104;v06234 v09117;v06255 v09117;v06241 v09110;v06661 v09223;v0668\
    1 v09236;v06667 v09190;v06688 v09264;v06709 v09250;v06695 v09243;v01288;v07043 v09764;v01325;v\
    07023 v09769;v01346;v07056 v09791;v07070 v09780;v07251 v09910;v07232 v09917;v07232 v09819;v072\
    62 v09945;v07274 v09931;v09746 v10932;v09753 v10945;v09750 v10942;v09750 v10935;v09757 v10955;\
    v09861 v11001;v09875 v11014;v09812 v10982;v09896 v11039;v09882 v11020;v09889 v11032;v07600 v10\
    313;v07576 v10318;v07611 v10353;v07586 v10325;v07622 v10339;v07787 v10536;v07761 v10543;v0772\
    9 v10431;v07807 v10578;v07800 v10550;v07821 v10564;v10280 v11201;v10287 v11214;v10299 v11221;v\
    10299 v11140;v10292 v11100;v10306 v11181;v10480 v11426;v10494 v11439;v10424 v11286;v10522 v114\
    46;v10508 v11365;v10501 v11325;v10515 v11406;v01287;v01324;v01345"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04323/m10524 v06715/m10554;v04335/m10524 v06721/m10554;v043\
      29/m10525 v06674/m10555;v04341/m10524 v06734/m10554;v04348/m10525 v06728/m10555;v06213/m\
      10530 v09093/m10556;v06227/m10530 v09104/m10556;v06234/m10530 v09117/m10556;v06255/m1053\
      0 v09117/m10557;v06241/m10530 v09110/m10556;v06661/m10532 v09223/m10560;v06681/m10532 v0\
      9236/m10560;v06667/m10532 v09190/m10560;v06688/m10532 v09264/m10560;v06709/m10532 v09250\
      /m10560;v06695/m10532 v09243/m10560;v01288/m10105;v07043/m10534 v09764/m10565;v01325/m10\
      105;v07023/m10534 v09769/m10566;v01346/m10105;v07056/m10534 v09791/m10565;v07070/m10534 \
      v09780/m10565;v07251/m10536 v09910/m10570;v07232/m10536 v09917/m10570;v07232/m10537 v098\
      19/m10570;v07262/m10536 v09945/m10570;v07274/m10536 v09931/m10570;v09746/m10542 v10932/m\
      10575;v09753/m10540 v10945/m10572;v09750/m10542 v10942/m10575;v09750/m10543 v10935/m1057\
      7;v09757/m10542 v10955/m10572;v09861/m10544 v11001/m10578;v09875/m10544 v11014/m10578;v0\
      9812/m10544 v10982/m10578;v09896/m10544 v11039/m10578;v09882/m10544 v11020/m10580;v09889\
      /m10544 v11032/m10578;v07600/m10545 v10313/m10581;v07576/m10545 v10318/m10582;v07611/m10\
      547 v10353/m10581;v07586/m10547 v10325/m10581;v07622/m10545 v10339/m10581;v07787/m10549 \
      v10536/m10583;v07761/m10549 v10543/m10583;v07729/m10549 v10431/m10583;v07807/m10549 v105\
      78/m10583;v07800/m10549 v10550/m10583;v07821/m10549 v10564/m10583;v10280/m10551 v11201/m\
      10584;v10287/m10551 v11214/m10584;v10299/m10551 v11221/m10584;v10299/m10552 v11140/m1058\
      4;v10292/m10551 v11100/m10584;v10306/m10552 v11181/m10584;v10480/m10553 v11426/m10586;v1\
      0494/m10553 v11439/m10586;v10424/m10553 v11286/m10586;v10522/m10553 v11446/m10586;v10508\
      /m10553 v11365/m10586;v10501/m10553 v11325/m10586;v10515/m10553 v11406/m10586;v01287/m10\
      105;v01324/m10105;v01345/m10105"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 95) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 66, Row029From000Claim (indexAfter (n := 95) 29 j) := by
  exact RowCheck000325.sound (fun j : Fin 66 => Row029From000Test (indexAfter (n := 95) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 95, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 95) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows024From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04353 v06746;v04335 v06681;v04359 v06759;v04359 v06753;v06\
      227 v09104;v06304 v09129;v06311 v09141;v06332 v09141;v06318 v09134;v06681 v09236;v06746 \
      v09277;v06681 v09196;v06753 v09297;v06765 v09290;v06753 v09283;v01325;v07023 v09769;v013\
      84;v07016 v09764;v01404;v07030 v09780;v07036 v09791;v07232 v09917;v07220 v09952;v07225 v\
      09826;v07239 v09980;v07245 v09966;v09753 v10945;v09764 v10961;v09773 v10970;v09784 v1095\
      4;v09791 v10966;v09875 v11014;v09952 v11052;v09826 v10988;v09973 v11064;v09959 v11031;v0\
      9966 v11057;v07576 v10318;v07569 v10313;v07587 v10339;v07580 v10325;v07593 v10353;v0776\
      1 v10543;v07754 v10585;v07722 v10438;v07774 v10620;v07767 v10592;v07780 v10606;v10287 v1\
      1214;v10313 v11234;v10332 v11241;v10346 v11154;v10325 v11106;v10353 v11187;v10494 v11439\
      \x3bv10585 v11459;v10438 v11292;v10613 v11466;v10599 v11379;v10592 v11331;v10606 v11412;\
      v01324;v01383;v01403"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04353/m10524 v06746/m10554;v04335/m10527 v06681/m10555;v04359/m\
    10524 v06759/m10554;v04359/m10527 v06753/m10555;v06227/m10530 v09104/m10556;v06304/m10530 v091\
    29/m10556;v06311/m10530 v09141/m10556;v06332/m10530 v09141/m10557;v06318/m10530 v09134/m10556;\
    v06681/m10532 v09236/m10560;v06746/m10532 v09277/m10560;v06681/m10533 v09196/m10560;v06753/m10\
    532 v09297/m10560;v06765/m10532 v09290/m10560;v06753/m10533 v09283/m10560;v01325/m10105;v07023\
    /m10534 v09769/m10566;v01384/m10105;v07016/m10534 v09764/m10566;v01404/m10105;v07030/m10534 v0\
    9780/m10566;v07036/m10534 v09791/m10566;v07232/m10536 v09917/m10570;v07220/m10536 v09952/m1057\
    0;v07225/m10536 v09826/m10570;v07239/m10536 v09980/m10570;v07245/m10536 v09966/m10570;v09753/m\
    10540 v10945/m10572;v09764/m10540 v10961/m10572;v09773/m10542 v10970/m10575;v09784/m10543 v109\
    54/m10574;v09791/m10540 v10966/m10574;v09875/m10544 v11014/m10578;v09952/m10544 v11052/m10578;\
    v09826/m10544 v10988/m10578;v09973/m10544 v11064/m10578;v09959/m10544 v11031/m10580;v09966/m10\
    544 v11057/m10580;v07576/m10545 v10318/m10582;v07569/m10545 v10313/m10582;v07587/m10545 v10339\
    /m10582;v07580/m10547 v10325/m10582;v07593/m10545 v10353/m10582;v07761/m10549 v10543/m10583;v0\
    7754/m10549 v10585/m10583;v07722/m10549 v10438/m10583;v07774/m10549 v10620/m10583;v07767/m1054\
    9 v10592/m10583;v07780/m10549 v10606/m10583;v10287/m10551 v11214/m10584;v10313/m10551 v11234/m\
    10584;v10332/m10551 v11241/m10584;v10346/m10551 v11154/m10584;v10325/m10551 v11106/m10584;v103\
    53/m10551 v11187/m10584;v10494/m10553 v11439/m10586;v10585/m10553 v11459/m10586;v10438/m10553 \
    v11292/m10586;v10613/m10553 v11466/m10586;v10599/m10553 v11379/m10586;v10592/m10553 v11331/m10\
    586;v10606/m10553 v11412/m10586;v01324/m10105;v01383/m10105;v01403/m10105"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 95) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 65, Row030From000Claim (indexAfter (n := 95) 30 j) := by
  exact RowCheck000325.sound (fun j : Fin 65 => Row030From000Test (indexAfter (n := 95) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 95, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 95) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04329 v06667;v04348 v06702;v04348 v06695;v06220 v09098;v0\
      6269 v09104;v06276 v09124;v06297 v09124;v06283 v09110;v06674 v09229;v06721 v09236;v0667\
      4 v09190;v06728 v09271;v06740 v09257;v06728 v09243;v01305;v07049 v09753;v01325;v07023 v0\
      9753;v01367;v07063 v09757;v07070 v09757;v07256 v09868;v07232 v09875;v07232 v09812;v0726\
      8 v09903;v07274 v09889;v09753 v10938;v09769 v10945;v09784 v10952;v09773 v10948;v09780 v1\
      0955;v09868 v11007;v09917 v11014;v09819 v10982;v09938 v11046;v09924 v11025;v09931 v11032\
      \x3bv07606 v10287;v07576 v10287;v07615 v10306;v07586 v10292;v07622 v10306;v07793 v10487;\
      v07761 v10494;v07729 v10424;v07814 v10529;v07800 v10501;v07821 v10515;v10287 v11207;v103\
      18 v11214;v10346 v11228;v10332 v11147;v10325 v11100;v10339 v11181;v10487 v11432;v10543 v\
      11439;v10431 v11286;v10571 v11453;v10557 v11372;v10550 v11325;v10564 v11406;v01304;v0132\
      4;v01366"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04329/m10529 v06667/m10554;v04348/m10526 v06702/m10554;v0\
      4348/m10528 v06695/m10554;v06220/m10530 v09098/m10556;v06269/m10530 v09104/m10558;v06276\
      /m10530 v09124/m10558;v06297/m10530 v09124/m10559;v06283/m10530 v09110/m10558;v06674/m10\
      532 v09229/m10560;v06721/m10532 v09236/m10561;v06674/m10533 v09190/m10561;v06728/m10532 \
      v09271/m10561;v06740/m10532 v09257/m10561;v06728/m10533 v09243/m10561;v01305/m10105;v070\
      49/m10534 v09753/m10565;v01325/m10106;v07023/m10535 v09753/m10566;v01367/m10106;v07063/m\
      10535 v09757/m10567;v07070/m10535 v09757/m10568;v07256/m10536 v09868/m10570;v07232/m1053\
      8 v09875/m10570;v07232/m10539 v09812/m10570;v07268/m10538 v09903/m10570;v07274/m10538 v0\
      9889/m10570;v09753/m10541 v10938/m10572;v09769/m10540 v10945/m10573;v09784/m10542 v10952\
      /m10576;v09773/m10543 v10948/m10577;v09780/m10541 v10955/m10573;v09868/m10544 v11007/m10\
      578;v09917/m10544 v11014/m10579;v09819/m10544 v10982/m10579;v09938/m10544 v11046/m10579;\
      v09924/m10544 v11025/m10580;v09931/m10544 v11032/m10579;v07606/m10545 v10287/m10581;v075\
      76/m10546 v10287/m10582;v07615/m10547 v10306/m10582;v07586/m10548 v10292/m10582;v07622/m\
      10546 v10306/m10581;v07793/m10549 v10487/m10583;v07761/m10550 v10494/m10583;v07729/m1055\
      0 v10424/m10583;v07814/m10550 v10529/m10583;v07800/m10550 v10501/m10583;v07821/m10550 v1\
      0515/m10583;v10287/m10552 v11207/m10584;v10318/m10551 v11214/m10585;v10346/m10552 v11228\
      /m10585;v10332/m10552 v11147/m10584;v10325/m10552 v11100/m10585;v10339/m10552 v11181/m10\
      585;v10487/m10553 v11432/m10586;v10543/m10553 v11439/m10587;v10431/m10553 v11286/m10587;\
      v10571/m10553 v11453/m10587;v10557/m10553 v11372/m10586;v10550/m10553 v11325/m10587;v105\
      64/m10553 v11406/m10587;v01304/m10105;v01324/m10106;v01366/m10106"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 95) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 64, Row031From000Claim (indexAfter (n := 95) 31 j) := by
  exact RowCheck000325.sound (fun j : Fin 64 => Row031From000Test (indexAfter (n := 95) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 95, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 95) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows032From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04365 v06798;v04371 v06785;v06234 v09117;v06311 v09141;v0633\
    9 v09160;v06360 v09172;v06346 v09153;v06688 v09264;v06753 v09297;v06695 v09216;v06772 v09351;v\
    06792 v09337;v06778 v09317;v01346;v07056 v09791;v01404;v07030 v09780;v01425;v07077 v09795;v070\
    90 v09798;v07262 v09945;v07239 v09980;v07239 v09854;v07280 v10050;v07291 v10029;v09750 v10942;\
    v09773 v10970;v09761 v10958;v09767 v10941;v09777 v10969;v09896 v11039;v09973 v11064;v09847 v10\
    994;v10036 v11070;v10001 v11038;v10022 v11063;v07611 v10353;v07587 v10339;v07599 v10405;v0757\
    5 v10372;v07621 v10410;v07807 v10578;v07774 v10620;v07742 v10473;v07847 v10725;v07834 v10655;v\
    07860 v10704;v10299 v11221;v10332 v11241;v10379 v11248;v10391 v11161;v10365 v11113;v10398 v111\
    94;v10522 v11446;v10613 v11466;v10466 v11299;v10711 v11473;v10676 v11386;v10648 v11338;v10697 \
    v11419;v01345;v01403;v01424"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04365/m10524 v06798/m10554;v04371/m10525 v06785/m10555;v06234\
    /m10530 v09117/m10556;v06311/m10530 v09141/m10556;v06339/m10530 v09160/m10556;v06360/m10530 v0\
    9172/m10556;v06346/m10530 v09153/m10556;v06688/m10532 v09264/m10560;v06753/m10532 v09297/m1056\
    0;v06695/m10533 v09216/m10560;v06772/m10532 v09351/m10560;v06792/m10532 v09337/m10560;v06778/m\
    10532 v09317/m10560;v01346/m10105;v07056/m10534 v09791/m10565;v01404/m10105;v07030/m10534 v097\
    80/m10566;v01425/m10105;v07077/m10534 v09795/m10567;v07090/m10534 v09798/m10568;v07262/m10536 \
    v09945/m10570;v07239/m10536 v09980/m10570;v07239/m10537 v09854/m10570;v07280/m10536 v10050/m10\
    570;v07291/m10536 v10029/m10570;v09750/m10542 v10942/m10575;v09773/m10542 v10970/m10575;v09761\
    /m10542 v10958/m10577;v09767/m10542 v10941/m10577;v09777/m10542 v10969/m10577;v09896/m10544 v1\
    1039/m10578;v09973/m10544 v11064/m10578;v09847/m10544 v10994/m10580;v10036/m10544 v11070/m1058\
    0;v10001/m10544 v11038/m10580;v10022/m10544 v11063/m10580;v07611/m10547 v10353/m10581;v07587/m\
    10545 v10339/m10582;v07599/m10547 v10405/m10582;v07575/m10547 v10372/m10582;v07621/m10547 v104\
    10/m10582;v07807/m10549 v10578/m10583;v07774/m10549 v10620/m10583;v07742/m10549 v10473/m10583;\
    v07847/m10549 v10725/m10583;v07834/m10549 v10655/m10583;v07860/m10549 v10704/m10583;v10299/m10\
    551 v11221/m10584;v10332/m10551 v11241/m10584;v10379/m10551 v11248/m10584;v10391/m10551 v11161\
    /m10584;v10365/m10551 v11113/m10584;v10398/m10551 v11194/m10584;v10522/m10553 v11446/m10586;v1\
    0613/m10553 v11466/m10586;v10466/m10553 v11299/m10586;v10711/m10553 v11473/m10586;v10676/m1055\
    3 v11386/m10586;v10648/m10553 v11338/m10586;v10697/m10553 v11419/m10586;v01345/m10105;v01403/m\
    10105;v01424/m10105"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 95) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 63, Row032From000Claim (indexAfter (n := 95) 32 j) := by
  exact RowCheck000325.sound (fun j : Fin 63 => Row032From000Test (indexAfter (n := 95) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 95, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 95) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04371 v06778;v06248 v09124;v06325 v09141;v06353 v09166;v0639\
    5 v09177;v06374 v09153;v06702 v09271;v06759 v09297;v06702 v09216;v06785 v09357;v06804 v09344;v\
    06785 v09317;v01367;v07063 v09784;v01404;v07030 v09773;v01442;v07083 v09788;v07090 v09777;v072\
    68 v09938;v07239 v09973;v07239 v09847;v07285 v10043;v07291 v10022;v09757 v10952;v09780 v10970;\
    v09788 v10964;v09777 v10951;v09798 v10969;v09903 v11046;v09980 v11064;v09854 v10994;v10043 v11\
    075;v10008 v11045;v10029 v11063;v07615 v10346;v07587 v10332;v07605 v10386;v07575 v10365;v0762\
    1 v10398;v07814 v10571;v07774 v10613;v07742 v10466;v07853 v10718;v07834 v10648;v07860 v10697;v\
    10306 v11228;v10339 v11241;v10386 v11254;v10398 v11168;v10372 v11113;v10410 v11194;v10529 v114\
    53;v10620 v11466;v10473 v11299;v10718 v11479;v10683 v11393;v10655 v11338;v10704 v11419;v01366;\
    v01403;v01441"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04371/m10529 v06778/m10554;v06248/m10530 v09124/m10556;v0632\
    5/m10530 v09141/m10558;v06353/m10530 v09166/m10556;v06395/m10530 v09177/m10558;v06374/m10530 v\
    09153/m10558;v06702/m10532 v09271/m10560;v06759/m10532 v09297/m10561;v06702/m10533 v09216/m105\
    61;v06785/m10532 v09357/m10560;v06804/m10532 v09344/m10560;v06785/m10533 v09317/m10561;v01367/\
    m10105;v07063/m10534 v09784/m10568;v01404/m10106;v07030/m10535 v09773/m10568;v01442/m10105;v07\
    083/m10534 v09788/m10568;v07090/m10535 v09777/m10568;v07268/m10536 v09938/m10570;v07239/m1053\
    8 v09973/m10570;v07239/m10539 v09847/m10570;v07285/m10536 v10043/m10570;v07291/m10538 v10022/m\
    10570;v09757/m10543 v10952/m10575;v09780/m10540 v10970/m10576;v09788/m10542 v10964/m10577;v097\
    77/m10543 v10951/m10577;v09798/m10542 v10969/m10650;v09903/m10544 v11046/m10578;v09980/m10544 \
    v11064/m10579;v09854/m10544 v10994/m10651;v10043/m10544 v11075/m10580;v10008/m10544 v11045/m10\
    580;v10029/m10544 v11063/m10651;v07615/m10548 v10346/m10581;v07587/m10546 v10332/m10582;v07605\
    /m10547 v10386/m10582;v07575/m10548 v10365/m10582;v07621/m10548 v10398/m10582;v07814/m10549 v1\
    0571/m10583;v07774/m10550 v10613/m10583;v07742/m10550 v10466/m10583;v07853/m10549 v10718/m1058\
    3;v07834/m10550 v10648/m10583;v07860/m10550 v10697/m10583;v10306/m10551 v11228/m10584;v10339/m\
    10551 v11241/m10585;v10386/m10551 v11254/m10584;v10398/m10552 v11168/m10584;v10372/m10551 v111\
    13/m10585;v10410/m10551 v11194/m10585;v10529/m10553 v11453/m10586;v10620/m10553 v11466/m10587;\
    v10473/m10553 v11299/m10587;v10718/m10553 v11479/m10586;v10683/m10553 v11393/m10586;v10655/m10\
    553 v11338/m10587;v10704/m10553 v11419/m10587;v01366/m10105;v01403/m10106;v01441/m10105"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 95) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 62, Row033From000Claim (indexAfter (n := 95) 33 j) := by
  exact RowCheck000325.sound (fun j : Fin 62 => Row033From000Test (indexAfter (n := 95) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 95, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 95) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows032From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07132 v11947;v07152 v11952;v07106 v11958;v07139 v11958\
      \x3bv07146 v11964;v08662 v12024;v08676 v12035;v08669 v12029;v08683 v12048;v08690 v12041;\
      v08704 v12055;v01844;v06053 v09536;v01860;v05989 v09569;v01880;v06039 v09543;v06014 v095\
      62;v12321 v12547;v12297 v12555;v12297 v12527;v12295 v12552;v12326 v12565;v07248 v09906;v\
      07259 v09941;v07228 v09913;v07253 v09864;v07265 v09934;v12376 v12674;v12399 v12706;v1239\
      3 v12619;v12345 v12681;v12381 v12653;v12405 v12699;v09536 v12797;v09569 v12807;v09515 v1\
      2760;v09550 v12771;v09562 v12803;v12547 v12964;v12555 v12970;v12527 v12853;v12524 v12977\
      \x3bv12558 v12899;v12565 v12939;v09906 v13106;v09941 v13116;v09815 v13069;v09864 v13042;\
      v09920 v13080;v09934 v13112;v12674 v13323;v12706 v13329;v12619 v13168;v12603 v13336;v126\
      53 v13212;v12687 v13258;v12699 v13298;v01843;v01859;v01879"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07132/m10588 v11947/m10631;v07152/m10588 v11952/m10631;v071\
    06/m10588 v11958/m10631;v07139/m10589 v11958/m10634;v07146/m10589 v11964/m10632;v08662/m10590 \
    v12024/m10636;v08676/m10590 v12035/m10636;v08669/m10590 v12029/m10636;v08683/m10590 v12048/m10\
    636;v08690/m10590 v12041/m10636;v08704/m10590 v12055/m10636;v01844/m10107;v06053/m10593 v09536\
    /m10643;v01860/m10107;v05989/m10593 v09569/m10643;v01880/m10107;v06039/m10593 v09543/m10643;v0\
    6014/m10593 v09562/m10643;v12321/m10598 v12547/m10648;v12297/m10596 v12555/m10645;v12297/m1059\
    7 v12527/m10645;v12295/m10598 v12552/m10648;v12326/m10596 v12565/m10645;v07248/m10604 v09906/m\
    10652;v07259/m10604 v09941/m10652;v07228/m10604 v09913/m10652;v07253/m10606 v09864/m10652;v072\
    65/m10604 v09934/m10652;v12376/m10609 v12674/m10656;v12399/m10609 v12706/m10656;v12393/m10609 \
    v12619/m10655;v12345/m10609 v12681/m10656;v12381/m10611 v12653/m10656;v12405/m10609 v12699/m10\
    656;v09536/m10616 v12797/m10661;v09569/m10616 v12807/m10661;v09515/m10616 v12760/m10661;v09550\
    /m10616 v12771/m10660;v09562/m10616 v12803/m10661;v12547/m10622 v12964/m10665;v12555/m10619 v1\
    2970/m10665;v12527/m10619 v12853/m10665;v12524/m10622 v12977/m10665;v12558/m10622 v12899/m1066\
    5;v12565/m10619 v12939/m10665;v09906/m10624 v13106/m10670;v09941/m10624 v13116/m10670;v09815/m\
    10624 v13069/m10670;v09864/m10624 v13042/m10670;v09920/m10624 v13080/m10669;v09934/m10624 v131\
    12/m10670;v12674/m10628 v13323/m10673;v12706/m10628 v13329/m10673;v12619/m10627 v13168/m10673;\
    v12603/m10628 v13336/m10673;v12653/m10628 v13212/m10673;v12687/m10628 v13258/m10673;v12699/m10\
    628 v13298/m10673;v01843/m10107;v01859/m10107;v01879/m10107"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 034 from column 000. -/
def Row034From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 95) : Prop := Row034From000Test j = true

theorem Row034From000Tail : ∀ j : Fin 61, Row034From000Claim (indexAfter (n := 95) 34 j) := by
  exact RowCheck000325.sound (fun j : Fin 61 => Row034From000Test (indexAfter (n := 95) 34 j))
    (by checked_rfl)

theorem Row034From000Check : ∀ j : Fin 95, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 95) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07212 v11969;v07126 v11975;v07186 v11975;v07206 v1198\
      1;v08676 v12035;v08767 v12066;v08725 v12035;v08774 v12078;v08781 v12071;v08795 v12078;v0\
      1860;v05989 v09569;v01913;v05970 v09603;v01933;v05982 v09595;v05976 v09609;v12297 v12555\
      \x3bv12291 v12572;v12302 v12534;v12312 v12584;v12308 v12577;v07259 v09941;v07277 v10046;\
      v07235 v09976;v07264 v09899;v07282 v10039;v12399 v12706;v12438 v12740;v12432 v12626;v123\
      69 v12731;v12404 v12669;v12443 v12722;v09569 v12807;v09603 v12819;v09530 v12774;v09563 v\
      12778;v09609 v12810;v12555 v12970;v12572 v12989;v12534 v12859;v12542 v12996;v12564 v1290\
      6;v12577 v12945;v09941 v13116;v10046 v13128;v09850 v13083;v09899 v13048;v10004 v13087;v1\
      0039 v13119;v12706 v13329;v12740 v13348;v12626 v13174;v12642 v13355;v12669 v13218;v1269\
      4 v13265;v12722 v13304;v01859;v01912;v01932"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07212/m10588 v11969/m10631;v07126/m10588 v11975/m10631;v07\
    186/m10589 v11975/m10634;v07206/m10589 v11981/m10632;v08676/m10590 v12035/m10636;v08767/m1059\
    0 v12066/m10636;v08725/m10590 v12035/m10638;v08774/m10590 v12078/m10636;v08781/m10590 v12071/m\
    10636;v08795/m10590 v12078/m10638;v01860/m10107;v05989/m10593 v09569/m10643;v01913/m10107;v059\
    70/m10593 v09603/m10642;v01933/m10107;v05982/m10593 v09595/m10643;v05976/m10593 v09609/m10643;\
    v12297/m10596 v12555/m10645;v12291/m10596 v12572/m10645;v12302/m10596 v12534/m10645;v12312/m10\
    598 v12584/m10648;v12308/m10596 v12577/m10646;v07259/m10604 v09941/m10652;v07277/m10604 v10046\
    /m10652;v07235/m10604 v09976/m10652;v07264/m10606 v09899/m10652;v07282/m10606 v10039/m10652;v1\
    2399/m10609 v12706/m10656;v12438/m10609 v12740/m10655;v12432/m10609 v12626/m10655;v12369/m1060\
    9 v12731/m10656;v12404/m10611 v12669/m10655;v12443/m10611 v12722/m10655;v09569/m10616 v12807/m\
    10661;v09603/m10615 v12819/m10661;v09530/m10615 v12774/m10661;v09563/m10615 v12778/m10660;v096\
    09/m10616 v12810/m10660;v12555/m10619 v12970/m10665;v12572/m10619 v12989/m10665;v12534/m10619 \
    v12859/m10665;v12542/m10621 v12996/m10665;v12564/m10620 v12906/m10665;v12577/m10620 v12945/m10\
    665;v09941/m10624 v13116/m10670;v10046/m10624 v13128/m10670;v09850/m10624 v13083/m10670;v09899\
    /m10624 v13048/m10670;v10004/m10624 v13087/m10669;v10039/m10624 v13119/m10669;v12706/m10628 v1\
    3329/m10673;v12740/m10627 v13348/m10673;v12626/m10627 v13174/m10673;v12642/m10628 v13355/m1067\
    3;v12669/m10627 v13218/m10673;v12694/m10627 v13265/m10673;v12722/m10627 v13304/m10673;v01859/m\
    10107;v01912/m10107;v01932/m10107"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 035 from column 000. -/
def Row035From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 95) : Prop := Row035From000Test j = true

theorem Row035From000Tail : ∀ j : Fin 60, Row035From000Claim (indexAfter (n := 95) 35 j) := by
  exact RowCheck000325.sound (fun j : Fin 60 => Row035From000Test (indexAfter (n := 95) 35 j))
    (by checked_rfl)

theorem Row035From000Check : ∀ j : Fin 95, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 95) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows032From000
end
end
end

/- ENReplay.Batches.GluingBlock310.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows032From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07100 v11987;v07113 v11993;v07120 v12000;v08683 v120\
      48;v08774 v12078;v08732 v12055;v08809 v12107;v08816 v12095;v08830 v12119;v01880;v06039 v\
      09543;v01933;v05982 v09595;v01970;v06026 v09576;v06007 v09588;v12295 v12552;v12312 v1258\
      4;v12312 v12543;v12289 v12569;v12316 v12580;v07228 v09913;v07235 v09976;v07216 v09948;v0\
      7227 v09871;v07234 v09969;v12345 v12681;v12369 v12731;v12362 v12637;v12338 v12713;v1234\
      4 v12660;v12368 v12726;v09515 v12760;v09530 v12774;v09510 v12747;v09516 v12781;v09529 v1\
      2767;v12524 v12977;v12542 v12996;v12537 v12866;v12519 v13009;v12525 v12913;v12541 v12952\
      \x3bv09815 v13069;v09850 v13083;v09801 v13056;v09808 v13035;v09829 v13090;v09843 v13076;\
      v12603 v13336;v12642 v13355;v12630 v13181;v12589 v13368;v12596 v13225;v12617 v13272;v126\
      35 v13311;v01879;v01932;v01969"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07100/m10588 v11987/m10631;v07113/m10589 v11993/m10632;v0\
    7120/m10589 v12000/m10632;v08683/m10590 v12048/m10636;v08774/m10590 v12078/m10636;v08732/m1059\
    0 v12055/m10638;v08809/m10590 v12107/m10636;v08816/m10590 v12095/m10636;v08830/m10590 v12119/m\
    10636;v01880/m10107;v06039/m10593 v09543/m10643;v01933/m10107;v05982/m10593 v09595/m10643;v019\
    70/m10107;v06026/m10593 v09576/m10643;v06007/m10593 v09588/m10643;v12295/m10598 v12552/m10648;\
    v12312/m10598 v12584/m10648;v12312/m10599 v12543/m10646;v12289/m10598 v12569/m10648;v12316/m10\
    598 v12580/m10648;v07228/m10604 v09913/m10652;v07235/m10604 v09976/m10652;v07216/m10606 v09948\
    /m10652;v07227/m10606 v09871/m10652;v07234/m10606 v09969/m10652;v12345/m10609 v12681/m10656;v1\
    2369/m10609 v12731/m10656;v12362/m10611 v12637/m10655;v12338/m10611 v12713/m10656;v12344/m1061\
    1 v12660/m10656;v12368/m10611 v12726/m10656;v09515/m10616 v12760/m10661;v09530/m10615 v12774/m\
    10661;v09510/m10616 v12747/m10661;v09516/m10615 v12781/m10661;v09529/m10616 v12767/m10661;v125\
    24/m10622 v12977/m10665;v12542/m10621 v12996/m10665;v12537/m10622 v12866/m10665;v12519/m10622 \
    v13009/m10665;v12525/m10621 v12913/m10665;v12541/m10622 v12952/m10665;v09815/m10624 v13069/m10\
    670;v09850/m10624 v13083/m10670;v09801/m10624 v13056/m10670;v09808/m10624 v13035/m10670;v09829\
    /m10624 v13090/m10670;v09843/m10624 v13076/m10670;v12603/m10628 v13336/m10673;v12642/m10628 v1\
    3355/m10673;v12630/m10628 v13181/m10673;v12589/m10628 v13368/m10673;v12596/m10628 v13225/m1067\
    3;v12617/m10628 v13272/m10673;v12635/m10628 v13311/m10673;v01879/m10107;v01932/m10107;v01969/m\
    10107"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 95) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 59, Row036From000Claim (indexAfter (n := 95) 36 j) := by
  exact RowCheck000325.sound (fun j : Fin 59 => Row036From000Test (indexAfter (n := 95) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 95, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 95) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07165 v11993;v07179 v12006;v08697 v12048;v08788 v12078;v\
    08746 v12055;v08823 v12113;v08851 v12095;v08879 v12124;v01880;v06039 v09515;v01933;v05982 v095\
    30;v01987;v06033 v09522;v06007 v09529;v12295 v12524;v12312 v12542;v12312 v12537;v12301 v12531;\
    v12316 v12541;v07228 v09815;v07235 v09850;v07222 v09822;v07227 v09808;v07234 v09843;v12345 v12\
    603;v12369 v12642;v12362 v12630;v12351 v12610;v12344 v12596;v12368 v12635;v09543 v12760;v0959\
    5 v12774;v09522 v12754;v09556 v12786;v09588 v12767;v12552 v12977;v12584 v12996;v12543 v12866;v\
    12531 v13015;v12563 v12920;v12580 v12952;v09913 v13069;v09976 v13083;v09822 v13063;v09871 v130\
    35;v09955 v13095;v09969 v13076;v12681 v13336;v12731 v13355;v12637 v13181;v12610 v13374;v12660 \
    v13225;v12701 v13279;v12726 v13311;v01879;v01932;v01986"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07165/m10588 v11993/m10635;v07179/m10588 v12006/m10\
      633;v08697/m10590 v12048/m10637;v08788/m10590 v12078/m10637;v08746/m10590 v12055/m10639;\
      v08823/m10590 v12113/m10636;v08851/m10590 v12095/m10637;v08879/m10590 v12124/m10637;v018\
      80/m10108;v06039/m10594 v09515/m10643;v01933/m10108;v05982/m10594 v09530/m10642;v01987/m\
      10107;v06033/m10593 v09522/m10643;v06007/m10594 v09529/m10643;v12295/m10600 v12524/m1064\
      8;v12312/m10600 v12542/m10647;v12312/m10601 v12537/m10648;v12301/m10598 v12531/m10648;v1\
      2316/m10600 v12541/m10648;v07228/m10605 v09815/m10652;v07235/m10605 v09850/m10652;v07222\
      /m10606 v09822/m10652;v07227/m10607 v09808/m10652;v07234/m10607 v09843/m10652;v12345/m10\
      610 v12603/m10656;v12369/m10610 v12642/m10656;v12362/m10612 v12630/m10656;v12351/m10611 \
      v12610/m10656;v12344/m10612 v12596/m10656;v12368/m10612 v12635/m10656;v09543/m10616 v127\
      60/m10662;v09595/m10616 v12774/m10662;v09522/m10616 v12754/m10661;v09556/m10615 v12786/m\
      10662;v09588/m10616 v12767/m10662;v12552/m10622 v12977/m10666;v12584/m10622 v12996/m1066\
      6;v12543/m10620 v12866/m10666;v12531/m10622 v13015/m10665;v12563/m10621 v12920/m10665;v1\
      2580/m10622 v12952/m10666;v09913/m10624 v13069/m10671;v09976/m10624 v13083/m10671;v09822\
      /m10624 v13063/m10670;v09871/m10624 v13035/m10671;v09955/m10624 v13095/m10671;v09969/m10\
      624 v13076/m10671;v12681/m10628 v13336/m10674;v12731/m10628 v13355/m10674;v12637/m10627 \
      v13181/m10674;v12610/m10628 v13374/m10673;v12660/m10628 v13225/m10674;v12701/m10627 v132\
      79/m10673;v12726/m10628 v13311/m10674;v01879/m10108;v01932/m10108;v01986/m10107"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 95) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 58, Row037From000Claim (indexAfter (n := 95) 37 j) := by
  exact RowCheck000325.sound (fun j : Fin 58 => Row037From000Test (indexAfter (n := 95) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 95, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 95) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows032From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07199 v12018;v08711 v12061;v08802 v12083;v08760 v1\
      2061;v08837 v12131;v08865 v12100;v08900 v12131;v01897;v06059 v09555;v01950;v05995 v09589\
      \x3bv02007;v06046 v09583;v06020 v09596;v12325 v12562;v12318 v12581;v12318 v12544;v12306 \
      v12576;v12334 v12585;v07271 v09927;v07288 v10025;v07241 v09962;v07270 v09885;v07287 v100\
      18;v12387 v12692;v12421 v12744;v12415 v12644;v12356 v12720;v12386 v12667;v12420 v12733;v\
      09555 v12813;v09589 v12823;v09523 v12790;v09544 v12794;v09596 v12816;v12562 v12983;v1258\
      1 v13002;v12544 v12872;v12532 v13022;v12553 v12927;v12585 v12958;v09927 v13122;v10025 v1\
      3132;v09836 v13099;v09885 v13052;v09990 v13103;v10018 v13125;v12692 v13342;v12744 v13361\
      \x3bv12644 v13187;v12624 v13381;v12667 v13231;v12708 v13286;v12733 v13317;v01896;v01949;\
      v02006"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07199/m10588 v12018/m10631;v08711/m10590 v12061/m10636;\
    v08802/m10590 v12083/m10636;v08760/m10590 v12061/m10638;v08837/m10590 v12131/m10636;v08865/m10\
    590 v12100/m10636;v08900/m10590 v12131/m10638;v01897/m10107;v06059/m10593 v09555/m10643;v01950\
    /m10107;v05995/m10593 v09589/m10642;v02007/m10107;v06046/m10593 v09583/m10643;v06020/m10593 v0\
    9596/m10642;v12325/m10598 v12562/m10648;v12318/m10596 v12581/m10647;v12318/m10597 v12544/m1064\
    5;v12306/m10598 v12576/m10648;v12334/m10598 v12585/m10647;v07271/m10604 v09927/m10652;v07288/m\
    10604 v10025/m10652;v07241/m10606 v09962/m10652;v07270/m10606 v09885/m10652;v07287/m10606 v100\
    18/m10652;v12387/m10609 v12692/m10656;v12421/m10609 v12744/m10656;v12415/m10611 v12644/m10655;\
    v12356/m10611 v12720/m10656;v12386/m10611 v12667/m10656;v12420/m10611 v12733/m10655;v09555/m10\
    616 v12813/m10661;v09589/m10615 v12823/m10661;v09523/m10615 v12790/m10661;v09544/m10615 v12794\
    /m10660;v09596/m10615 v12816/m10660;v12562/m10622 v12983/m10665;v12581/m10621 v13002/m10665;v1\
    2544/m10619 v12872/m10665;v12532/m10621 v13022/m10665;v12553/m10621 v12927/m10665;v12585/m1062\
    1 v12958/m10665;v09927/m10624 v13122/m10670;v10025/m10624 v13132/m10670;v09836/m10624 v13099/m\
    10670;v09885/m10624 v13052/m10670;v09990/m10624 v13103/m10669;v10018/m10624 v13125/m10669;v126\
    92/m10628 v13342/m10673;v12744/m10628 v13361/m10673;v12644/m10627 v13187/m10673;v12624/m10628 \
    v13381/m10673;v12667/m10628 v13231/m10673;v12708/m10627 v13286/m10673;v12733/m10627 v13317/m10\
    673;v01896/m10107;v01949/m10107;v02006/m10107"

/-- The block column at an offset from column 000 in row 038. -/
noncomputable def Row038From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 038 from column 000. -/
def Row038From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 38) (Row038From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row038From000Witnesses[j.val]?.getD []) (Row038From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 038 from column 000. -/
abbrev Row038From000Claim (j : Fin 95) : Prop := Row038From000Test j = true

theorem Row038From000Tail : ∀ j : Fin 57, Row038From000Claim (indexAfter (n := 95) 38 j) := by
  exact RowCheck000325.sound (fun j : Fin 57 => Row038From000Test (indexAfter (n := 95) 38 j))
    (by checked_rfl)

theorem Row038From000Check : ∀ j : Fin 95, 38 ≤ j.val + 0 → Row038From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 38) Row038From000Tail j hupper


theorem Row038From000OK (j : Fin 95) (hupper : 38 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 38).val] = some F ∧
      decodeFlag root block.flags[(Row038From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row038From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row038From000Check j hupper)



/-- The pattern keys and flag relabelings for row 039 starting at column 000. -/
noncomputable def Row039From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09183 v12142;v09196 v12154;v09190 v12148;v09202 v\
      12167;v09209 v12161;v09216 v12180;v02044;v08619 v09984;v02081;v08559 v09998;v02123;v0862\
      6 v09991;v08585 v10005;v12377 v12677;v12347 v12684;v12347 v12606;v12400 v12709;v12388 v1\
      2695;v09858 v10998;v09893 v11036;v09872 v11011;v09865 v11004;v09900 v11043;v12649 v13419\
      \x3bv12663 v13432;v12599 v13400;v12661 v13430;v12654 v13423;v12670 v13442;v12752 v13525;\
      v12765 v13532;v12784 v13565;v12772 v13537;v12779 v13544;v12880 v13728;v12893 v13735;v128\
      42 v13641;v12914 v13768;v12900 v13740;v12907 v13747;v13464 v13970;v13478 v13983;v13504 v\
      13997;v13483 v13858;v13490 v13912;v13497 v13944;v13667 v14246;v13681 v14259;v13634 v1408\
      1;v13707 v14273;v13686 v14134;v13693 v14188;v13700 v14220;v02043;v02080;v02122"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09183/m10591 v12142/m10640;v09196/m10591 v12154/m\
      10640;v09190/m10592 v12148/m10641;v09202/m10591 v12167/m10640;v09209/m10592 v12161/m1064\
      1;v09216/m10592 v12180/m10641;v02044/m10109;v08619/m10595 v09984/m10644;v02081/m10109;v0\
      8559/m10595 v09998/m10644;v02123/m10109;v08626/m10595 v09991/m10644;v08585/m10595 v10005\
      /m10644;v12377/m10602 v12677/m10649;v12347/m10602 v12684/m10649;v12347/m10603 v12606/m10\
      649;v12400/m10602 v12709/m10649;v12388/m10602 v12695/m10649;v09858/m10608 v10998/m10653;\
      v09893/m10608 v11036/m10653;v09872/m10608 v11011/m10653;v09865/m10608 v11004/m10654;v099\
      00/m10608 v11043/m10653;v12649/m10614 v13419/m10658;v12663/m10613 v13432/m10657;v12599/m\
      10613 v13400/m10657;v12661/m10614 v13430/m10658;v12654/m10614 v13423/m10659;v12670/m1061\
      3 v13442/m10657;v12752/m10617 v13525/m10663;v12765/m10617 v13532/m10663;v12784/m10618 v1\
      3565/m10663;v12772/m10617 v13537/m10664;v12779/m10617 v13544/m10663;v12880/m10623 v13728\
      /m10667;v12893/m10623 v13735/m10667;v12842/m10623 v13641/m10667;v12914/m10623 v13768/m10\
      667;v12900/m10623 v13740/m10668;v12907/m10623 v13747/m10667;v13464/m10625 v13970/m10672;\
      v13478/m10625 v13983/m10672;v13504/m10625 v13997/m10672;v13483/m10626 v13858/m10672;v134\
      90/m10625 v13912/m10672;v13497/m10625 v13944/m10672;v13667/m10629 v14246/m10675;v13681/m\
      10629 v14259/m10675;v13634/m10629 v14081/m10675;v13707/m10629 v14273/m10675;v13686/m1063\
      0 v14134/m10675;v13693/m10629 v14188/m10675;v13700/m10629 v14220/m10675;v02043/m10109;v0\
      2080/m10109;v02122/m10109"

/-- The block column at an offset from column 000 in row 039. -/
noncomputable def Row039From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 039 from column 000. -/
def Row039From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 39) (Row039From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row039From000Witnesses[j.val]?.getD []) (Row039From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 039 from column 000. -/
abbrev Row039From000Claim (j : Fin 95) : Prop := Row039From000Test j = true

theorem Row039From000Tail : ∀ j : Fin 56, Row039From000Claim (indexAfter (n := 95) 39 j) := by
  exact RowCheck000325.sound (fun j : Fin 56 => Row039From000Test (indexAfter (n := 95) 39 j))
    (by checked_rfl)

theorem Row039From000Check : ∀ j : Fin 95, 39 ≤ j.val + 0 → Row039From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 39) Row039From000Tail j hupper


theorem Row039From000OK (j : Fin 95) (hupper : 39 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 39).val] = some F ∧
      decodeFlag root block.flags[(Row039From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row039From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row039From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows040From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09277 v12185;v09236 v12154;v09283 v12197;v09290 \
      v12191;v09297 v12197;v02081;v08559 v09998;v02161;v08541 v10033;v02197;v08566 v10019;v085\
      47 v10040;v12347 v12684;v12340 v12716;v12352 v12613;v12371 v12734;v12358 v12723;v09893 v\
      11036;v10033 v11068;v09970 v11061;v09935 v11042;v10040 v11073;v12663 v13432;v12716 v1344\
      8;v12613 v13406;v12727 v13457;v12700 v13441;v12723 v13453;v12765 v13532;v12801 v13572;v1\
      2770 v13598;v12805 v13543;v12811 v13577;v12893 v13735;v12934 v13775;v12848 v13648;v1295\
      3 v13801;v12940 v13746;v12946 v13780;v13478 v13983;v13572 v14010;v13584 v14023;v13496 v1\
      3872;v13543 v13918;v13577 v13950;v13681 v14259;v13775 v14286;v13648 v14087;v13787 v14299\
      \x3bv13699 v14148;v13746 v14194;v13780 v14226;v02080;v02160;v02196"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09277/m10591 v12185/m10640;v09236/m10592 v12154/m1069\
    8;v09283/m10591 v12197/m10640;v09290/m10592 v12191/m10641;v09297/m10592 v12197/m10698;v02081/m\
    10109;v08559/m10595 v09998/m10644;v02161/m10109;v08541/m10595 v10033/m10644;v02197/m10109;v085\
    66/m10595 v10019/m10644;v08547/m10595 v10040/m10644;v12347/m10602 v12684/m10649;v12340/m10602 \
    v12716/m10649;v12352/m10602 v12613/m10649;v12371/m10602 v12734/m10649;v12358/m10602 v12723/m10\
    649;v09893/m10608 v11036/m10653;v10033/m10608 v11068/m10653;v09970/m10608 v11061/m10653;v09935\
    /m10608 v11042/m10654;v10040/m10608 v11073/m10654;v12663/m10613 v13432/m10657;v12716/m10613 v1\
    3448/m10657;v12613/m10613 v13406/m10657;v12727/m10614 v13457/m10658;v12700/m10614 v13441/m1070\
    5;v12723/m10613 v13453/m10705;v12765/m10617 v13532/m10663;v12801/m10617 v13572/m10663;v12770/m\
    10618 v13598/m10663;v12805/m10618 v13543/m10664;v12811/m10617 v13577/m10664;v12893/m10623 v137\
    35/m10667;v12934/m10623 v13775/m10667;v12848/m10623 v13648/m10667;v12953/m10623 v13801/m10667;\
    v12940/m10623 v13746/m10668;v12946/m10623 v13780/m10668;v13478/m10625 v13983/m10672;v13572/m10\
    625 v14010/m10672;v13584/m10625 v14023/m10672;v13496/m10626 v13872/m10672;v13543/m10626 v13918\
    /m10672;v13577/m10626 v13950/m10672;v13681/m10629 v14259/m10675;v13775/m10629 v14286/m10675;v1\
    3648/m10629 v14087/m10675;v13787/m10629 v14299/m10675;v13699/m10630 v14148/m10675;v13746/m1063\
    0 v14194/m10675;v13780/m10630 v14226/m10675;v02080/m10109;v02160/m10109;v02196/m10109"

/-- The block column at an offset from column 000 in row 040. -/
noncomputable def Row040From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 040 from column 000. -/
def Row040From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 40) (Row040From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row040From000Witnesses[j.val]?.getD []) (Row040From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 040 from column 000. -/
abbrev Row040From000Claim (j : Fin 95) : Prop := Row040From000Test j = true

theorem Row040From000Tail : ∀ j : Fin 55, Row040From000Claim (indexAfter (n := 95) 40 j) := by
  exact RowCheck000325.sound (fun j : Fin 55 => Row040From000Test (indexAfter (n := 95) 40 j))
    (by checked_rfl)

theorem Row040From000Check : ∀ j : Fin 95, 40 ≤ j.val + 0 → Row040From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 40) Row040From000Tail j hupper


theorem Row040From000OK (j : Fin 95) (hupper : 40 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 40).val] = some F ∧
      decodeFlag root block.flags[(Row040From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row040From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row040From000Check j hupper)



/-- The pattern keys and flag relabelings for row 041 starting at column 000. -/
noncomputable def Row041From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09229 v12148;v09243 v12180;v09257 v12173;v09271 v121\
    80;v02061;v08633 v09879;v02081;v08559 v09893;v02144;v08639 v09886;v08585 v09900;v12382 v12656;\
    v12347 v12663;v12347 v12599;v12406 v12668;v12388 v12670;v09879 v11018;v09998 v11036;v09956 v11\
    029;v09921 v11023;v10005 v11043;v12656 v13425;v12684 v13432;v12606 v13400;v12702 v13440;v1268\
    8 v13435;v12695 v13442;v12758 v13471;v12765 v13478;v12788 v13518;v12772 v13490;v12779 v13497;v\
    12886 v13674;v12893 v13681;v12842 v13634;v12921 v13721;v12900 v13693;v12907 v13700;v13471 v139\
    76;v13532 v13983;v13551 v14004;v13489 v13865;v13537 v13912;v13544 v13944;v13674 v14252;v13735 \
    v14259;v13641 v14081;v13754 v14280;v13692 v14141;v13740 v14188;v13747 v14220;v02060;v02080;v02\
    143"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09229/m10591 v12148/m10700;v09243/m10591 v12180/m106\
    97;v09257/m10591 v12173/m10697;v09271/m10591 v12180/m10699;v02061/m10109;v08633/m10595 v09879/\
    m10644;v02081/m10110;v08559/m10676 v09893/m10644;v02144/m10110;v08639/m10676 v09886/m10644;v08\
    585/m10676 v09900/m10644;v12382/m10602 v12656/m10649;v12347/m10677 v12663/m10649;v12347/m1067\
    8 v12599/m10649;v12406/m10677 v12668/m10701;v12388/m10677 v12670/m10649;v09879/m10608 v11018/m\
    10653;v09998/m10608 v11036/m10702;v09956/m10608 v11029/m10702;v09921/m10608 v11023/m10654;v100\
    05/m10608 v11043/m10702;v12656/m10613 v13425/m10657;v12684/m10613 v13432/m10704;v12606/m10613 \
    v13400/m10704;v12702/m10613 v13440/m10707;v12688/m10614 v13435/m10659;v12695/m10613 v13442/m10\
    704;v12758/m10617 v13471/m10663;v12765/m10679 v13478/m10663;v12788/m10618 v13518/m10663;v12772\
    /m10679 v13490/m10663;v12779/m10679 v13497/m10663;v12886/m10623 v13674/m10667;v12893/m10681 v1\
    3681/m10667;v12842/m10681 v13634/m10667;v12921/m10681 v13721/m10667;v12900/m10681 v13693/m1066\
    7;v12907/m10681 v13700/m10667;v13471/m10625 v13976/m10672;v13532/m10625 v13983/m10709;v13551/m\
    10625 v14004/m10709;v13489/m10626 v13865/m10672;v13537/m10626 v13912/m10709;v13544/m10625 v139\
    44/m10709;v13674/m10629 v14252/m10675;v13735/m10629 v14259/m10710;v13641/m10629 v14081/m10710;\
    v13754/m10629 v14280/m10710;v13692/m10630 v14141/m10675;v13740/m10630 v14188/m10710;v13747/m10\
    629 v14220/m10710;v02060/m10109;v02080/m10110;v02143/m10110"

/-- The block column at an offset from column 000 in row 041. -/
noncomputable def Row041From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 041 from column 000. -/
def Row041From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 41) (Row041From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row041From000Witnesses[j.val]?.getD []) (Row041From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 041 from column 000. -/
abbrev Row041From000Claim (j : Fin 95) : Prop := Row041From000Test j = true

theorem Row041From000Tail : ∀ j : Fin 54, Row041From000Claim (indexAfter (n := 95) 41 j) := by
  exact RowCheck000325.sound (fun j : Fin 54 => Row041From000Test (indexAfter (n := 95) 41 j))
    (by checked_rfl)

theorem Row041From000Check : ∀ j : Fin 95, 41 ≤ j.val + 0 → Row041From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 41) Row041From000Tail j hupper


theorem Row041From000OK (j : Fin 95) (hupper : 41 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 41).val] = some F ∧
      decodeFlag root block.flags[(Row041From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row041From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row041From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows040From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09303 v12228;v09310 v12216;v09317 v12234;v0212\
      3;v08626 v09991;v02197;v08566 v10019;v02255;v08646 v10012;v08592 v10026;v12400 v12709;v1\
      2371 v12734;v12371 v12645;v12439 v12739;v12422 v12745;v09872 v11011;v09970 v11061;v0994\
      9 v11049;v09914 v11010;v09977 v11060;v12661 v13430;v12727 v13457;v12638 v13415;v12714 v1\
      3446;v12682 v13429;v12732 v13456;v12784 v13565;v12770 v13598;v12750 v13622;v12763 v13564\
      \x3bv12777 v13597;v12914 v13768;v12953 v13801;v12867 v13660;v13010 v13825;v12978 v13767;\
      v12997 v13800;v13504 v13997;v13584 v14023;v13605 v14043;v13510 v13886;v13557 v13931;v135\
      90 v13963;v13707 v14273;v13787 v14299;v13655 v14100;v13808 v14319;v13713 v14162;v13760 v\
      14207;v13793 v14239;v02122;v02196;v02254"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09303/m10591 v12228/m10640;v09310/m10592 v12216/m10\
    641;v09317/m10592 v12234/m10641;v02123/m10109;v08626/m10595 v09991/m10644;v02197/m10109;v08566\
    /m10595 v10019/m10644;v02255/m10109;v08646/m10595 v10012/m10644;v08592/m10595 v10026/m10644;v1\
    2400/m10602 v12709/m10649;v12371/m10602 v12734/m10649;v12371/m10603 v12645/m10649;v12439/m1060\
    2 v12739/m10701;v12422/m10602 v12745/m10701;v09872/m10608 v11011/m10653;v09970/m10608 v11061/m\
    10653;v09949/m10608 v11049/m10654;v09914/m10608 v11010/m10654;v09977/m10608 v11060/m10654;v126\
    61/m10614 v13430/m10658;v12727/m10614 v13457/m10658;v12638/m10613 v13415/m10705;v12714/m10614 \
    v13446/m10659;v12682/m10614 v13429/m10659;v12732/m10614 v13456/m10659;v12784/m10618 v13565/m10\
    663;v12770/m10618 v13598/m10663;v12750/m10618 v13622/m10664;v12763/m10618 v13564/m10664;v12777\
    /m10618 v13597/m10664;v12914/m10623 v13768/m10667;v12953/m10623 v13801/m10667;v12867/m10623 v1\
    3660/m10668;v13010/m10623 v13825/m10668;v12978/m10623 v13767/m10668;v12997/m10623 v13800/m1066\
    8;v13504/m10625 v13997/m10672;v13584/m10625 v14023/m10672;v13605/m10625 v14043/m10672;v13510/m\
    10626 v13886/m10672;v13557/m10626 v13931/m10672;v13590/m10626 v13963/m10672;v13707/m10629 v142\
    73/m10675;v13787/m10629 v14299/m10675;v13655/m10629 v14100/m10675;v13808/m10629 v14319/m10675;\
    v13713/m10630 v14162/m10675;v13760/m10630 v14207/m10675;v13793/m10630 v14239/m10675;v02122/m10\
    109;v02196/m10109;v02254/m10109"

/-- The block column at an offset from column 000 in row 042. -/
noncomputable def Row042From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 042 from column 000. -/
def Row042From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 42) (Row042From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row042From000Witnesses[j.val]?.getD []) (Row042From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 042 from column 000. -/
abbrev Row042From000Claim (j : Fin 95) : Prop := Row042From000Test j = true

theorem Row042From000Tail : ∀ j : Fin 53, Row042From000Claim (indexAfter (n := 95) 42 j) := by
  exact RowCheck000325.sound (fun j : Fin 53 => Row042From000Test (indexAfter (n := 95) 42 j))
    (by checked_rfl)

theorem Row042From000Check : ∀ j : Fin 95, 42 ≤ j.val + 0 → Row042From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 42) Row042From000Tail j hupper


theorem Row042From000OK (j : Fin 95) (hupper : 42 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 42).val] = some F ∧
      decodeFlag root block.flags[(Row042From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row042From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row042From000Check j hupper)



/-- The pattern keys and flag relabelings for row 043 starting at column 000. -/
noncomputable def Row043From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09330 v12209;v09344 v12222;v02102;v08605 v09830;v0\
    2177;v08553 v09844;v02234;v08612 v09837;v08579 v09851;v12394 v12618;v12364 v12636;v12364 v1263\
    1;v12433 v12625;v12416 v12643;v09809 v10979;v09844 v10992;v09823 v10985;v09816 v10978;v09851 v\
    10991;v12597 v13398;v12636 v13414;v12631 v13409;v12611 v13404;v12604 v13397;v12643 v13413;v127\
    95 v13558;v12817 v13591;v12793 v13616;v12815 v13550;v12825 v13583;v12928 v13761;v12959 v13794;\
    v12873 v13654;v13023 v13819;v12984 v13753;v13003 v13786;v13511 v13990;v13591 v14016;v13610 v14\
    036;v13503 v13879;v13550 v13924;v13583 v13956;v13714 v14266;v13794 v14292;v13654 v14093;v1381\
    3 v14312;v13706 v14155;v13753 v14200;v13786 v14232;v02101;v02176;v02233"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09330/m10591 v12209/m10640;v09344/m10591 v12222/m1\
    0640;v02102/m10109;v08605/m10595 v09830/m10644;v02177/m10109;v08553/m10595 v09844/m10644;v0223\
    4/m10109;v08612/m10595 v09837/m10644;v08579/m10595 v09851/m10644;v12394/m10602 v12618/m10701;v\
    12364/m10602 v12636/m10701;v12364/m10603 v12631/m10701;v12433/m10602 v12625/m10701;v12416/m106\
    02 v12643/m10701;v09809/m10608 v10979/m10653;v09844/m10608 v10992/m10653;v09823/m10608 v10985/\
    m10654;v09816/m10608 v10978/m10654;v09851/m10608 v10991/m10654;v12597/m10614 v13398/m10658;v12\
    636/m10614 v13414/m10658;v12631/m10614 v13409/m10659;v12611/m10614 v13404/m10659;v12604/m1061\
    4 v13397/m10659;v12643/m10614 v13413/m10659;v12795/m10617 v13558/m10663;v12817/m10617 v13591/m\
    10663;v12793/m10618 v13616/m10664;v12815/m10618 v13550/m10664;v12825/m10618 v13583/m10664;v129\
    28/m10623 v13761/m10667;v12959/m10623 v13794/m10667;v12873/m10623 v13654/m10668;v13023/m10623 \
    v13819/m10668;v12984/m10623 v13753/m10668;v13003/m10623 v13786/m10668;v13511/m10625 v13990/m10\
    672;v13591/m10625 v14016/m10672;v13610/m10626 v14036/m10672;v13503/m10626 v13879/m10672;v13550\
    /m10626 v13924/m10672;v13583/m10626 v13956/m10672;v13714/m10629 v14266/m10675;v13794/m10629 v1\
    4292/m10675;v13654/m10630 v14093/m10675;v13813/m10630 v14312/m10675;v13706/m10630 v14155/m1067\
    5;v13753/m10630 v14200/m10675;v13786/m10630 v14232/m10675;v02101/m10109;v02176/m10109;v02233/m\
    10109"

/-- The block column at an offset from column 000 in row 043. -/
noncomputable def Row043From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 043 from column 000. -/
def Row043From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 43) (Row043From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row043From000Witnesses[j.val]?.getD []) (Row043From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 043 from column 000. -/
abbrev Row043From000Claim (j : Fin 95) : Prop := Row043From000Test j = true

theorem Row043From000Tail : ∀ j : Fin 52, Row043From000Claim (indexAfter (n := 95) 43 j) := by
  exact RowCheck000325.sound (fun j : Fin 52 => Row043From000Test (indexAfter (n := 95) 43 j))
    (by checked_rfl)

theorem Row043From000Check : ∀ j : Fin 95, 43 ≤ j.val + 0 → Row043From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 43) Row043From000Tail j hupper


theorem Row043From000OK (j : Fin 95) (hupper : 43 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 43).val] = some F ∧
      decodeFlag root block.flags[(Row043From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row043From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row043From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows040From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09357 v12234;v02144;v08639 v09956;v02197;v08\
      566 v09970;v02272;v08653 v09963;v08592 v09977;v12406 v12702;v12371 v12727;v12371 v12638;\
      v12444 v12721;v12422 v12732;v09886 v11029;v10019 v11061;v09963 v11055;v09928 v11028;v100\
      26 v11060;v12668 v13440;v12734 v13457;v12645 v13415;v12721 v13452;v12693 v13439;v12745 v\
      13456;v12788 v13551;v12770 v13584;v12756 v13617;v12763 v13557;v12777 v13590;v12921 v1375\
      4;v12953 v13787;v12867 v13655;v13016 v13820;v12978 v13760;v12997 v13793;v13518 v14004;v1\
      3598 v14023;v13617 v14049;v13517 v13893;v13564 v13931;v13597 v13963;v13721 v14280;v1380\
      1 v14299;v13660 v14100;v13820 v14325;v13720 v14169;v13767 v14207;v13800 v14239;v02143;v0\
      2196;v02271"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09357/m10591 v12234/m10700;v02144/m10109;v08639/m\
    10595 v09956/m10644;v02197/m10110;v08566/m10676 v09970/m10644;v02272/m10109;v08653/m10595 v099\
    63/m10644;v08592/m10676 v09977/m10644;v12406/m10602 v12702/m10649;v12371/m10677 v12727/m10701;\
    v12371/m10678 v12638/m10649;v12444/m10602 v12721/m10701;v12422/m10677 v12732/m10701;v09886/m10\
    608 v11029/m10653;v10019/m10608 v11061/m10702;v09963/m10608 v11055/m10654;v09928/m10608 v11028\
    /m10654;v10026/m10608 v11060/m10703;v12668/m10614 v13440/m10658;v12734/m10613 v13457/m10707;v1\
    2645/m10613 v13415/m10706;v12721/m10614 v13452/m10659;v12693/m10614 v13439/m10659;v12745/m1061\
    4 v13456/m10708;v12788/m10680 v13551/m10663;v12770/m10680 v13584/m10663;v12756/m10618 v13617/m\
    10663;v12763/m10680 v13557/m10664;v12777/m10680 v13590/m10664;v12921/m10623 v13754/m10667;v129\
    53/m10681 v13787/m10667;v12867/m10681 v13655/m10667;v13016/m10623 v13820/m10667;v12978/m10681 \
    v13760/m10668;v12997/m10681 v13793/m10668;v13518/m10625 v14004/m10672;v13598/m10625 v14023/m10\
    709;v13617/m10625 v14049/m10672;v13517/m10626 v13893/m10672;v13564/m10626 v13931/m10709;v13597\
    /m10626 v13963/m10709;v13721/m10629 v14280/m10675;v13801/m10629 v14299/m10710;v13660/m10630 v1\
    4100/m10710;v13820/m10629 v14325/m10675;v13720/m10630 v14169/m10675;v13767/m10630 v14207/m1071\
    0;v13800/m10630 v14239/m10710;v02143/m10109;v02196/m10110;v02271/m10109"

/-- The block column at an offset from column 000 in row 044. -/
noncomputable def Row044From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 044 from column 000. -/
def Row044From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 44) (Row044From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row044From000Witnesses[j.val]?.getD []) (Row044From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 044 from column 000. -/
abbrev Row044From000Claim (j : Fin 95) : Prop := Row044From000Test j = true

theorem Row044From000Tail : ∀ j : Fin 51, Row044From000Claim (indexAfter (n := 95) 44 j) := by
  exact RowCheck000325.sound (fun j : Fin 51 => Row044From000Test (indexAfter (n := 95) 44 j))
    (by checked_rfl)

theorem Row044From000Check : ∀ j : Fin 95, 44 ≤ j.val + 0 → Row044From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 44) Row044From000Tail j hupper


theorem Row044From000OK (j : Fin 95) (hupper : 44 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 44).val] = some F ∧
      decodeFlag root block.flags[(Row044From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row044From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row044From000Check j hupper)



/-- The pattern keys and flag relabelings for row 045 starting at column 000. -/
noncomputable def Row045From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00172;v01010;v00202;v01049;v00195;v01031;v0\
      1065;v01841;v01877;v01876;v01857;v01894;v01285;v01343;v01322;v01302;v01364;v02040;v02119\
      \x3bv02098;v02077;v02057;v02140;v02520;v02536;v02532;v02547;v02545;v02636;v02657;v02581;\
      v02712;v02670;v02691;v02628;v02704;v02649;v02573;v02683;v02668;v03027;v03045;v02872;v030\
      42;v02869;v02969;v02966;v00170;v00201;v00193"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00172/m10074;v01010/m10287;v00202/m10073;v0\
      1049/m10287;v00195/m10074;v01031/m10287;v01065/m10287;v01841/m10112;v01877/m10111;v01876\
      /m10112;v01857/m10112;v01894/m10112;v01285/m10113;v01343/m10113;v01322/m10113;v01302/m10\
      114;v01364/m10113;v02040/m10115;v02119/m10115;v02098/m10115;v02077/m10115;v02057/m10116;\
      v02140/m10115;v02520/m10121;v02536/m10363;v02532/m10121;v02547/m10118;v02545/m10121;v026\
      36/m10124;v02657/m10124;v02581/m10124;v02712/m10124;v02670/m10125;v02691/m10124;v02628/m\
      10127;v02704/m10127;v02649/m10127;v02573/m10127;v02683/m10127;v02668/m10127;v03027/m1012\
      9;v03045/m10128;v02872/m10128;v03042/m10129;v02869/m10129;v02969/m10128;v02966/m10129;v0\
      0170/m10074;v00201/m10073;v00193/m10074"

/-- The block column at an offset from column 000 in row 045. -/
noncomputable def Row045From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 045 from column 000. -/
def Row045From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 45) (Row045From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row045From000Witnesses[j.val]?.getD []) (Row045From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 045 from column 000. -/
abbrev Row045From000Claim (j : Fin 95) : Prop := Row045From000Test j = true

theorem Row045From000Tail : ∀ j : Fin 50, Row045From000Claim (indexAfter (n := 95) 45 j) := by
  exact RowCheck000325.sound (fun j : Fin 50 => Row045From000Test (indexAfter (n := 95) 45 j))
    (by checked_rfl)

theorem Row045From000Check : ∀ j : Fin 95, 45 ≤ j.val + 0 → Row045From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 45) Row045From000Tail j hupper


theorem Row045From000OK (j : Fin 95) (hupper : 45 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 45).val] = some F ∧
      decodeFlag root block.flags[(Row045From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row045From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row045From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows040From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03952 v05970;v01049;v03913 v05989;v01031;v\
      03958 v05976;v03939 v05982;v05175 v08541;v05091 v08559;v05189 v08559;v05182 v08547;v0512\
      6 v08553;v04213 v06258;v04232 v06286;v04226 v06265;v04219 v06216;v04236 v06272;v05825 v0\
      8715;v05844 v08750;v05861 v08736;v05838 v08722;v05831 v08666;v05848 v08729;v05480 v09603\
      \x3bv05445 v09569;v05473 v09609;v05487 v09563;v05437 v09530;v08318 v10033;v08258 v09998;\
      v08306 v09893;v08330 v10040;v08323 v09935;v08263 v09844;v06384 v09709;v06286 v09722;v063\
      70 v09716;v06349 v09641;v06391 v09695;v06244 v09655;v08890 v10181;v08750 v10194;v08855 v\
      10127;v08897 v10188;v08827 v10087;v08876 v10167;v08701 v10101;v01003;v01043;v01024"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03952/m10682 v05970/m10711;v01049/m10287;v03913\
    /m10682 v05989/m10711;v01031/m10287;v03958/m10682 v05976/m10711;v03939/m10683 v05982/m10712;v0\
    5175/m10684 v08541/m10713;v05091/m10684 v08559/m10713;v05189/m10684 v08559/m10714;v05182/m1068\
    4 v08547/m10713;v05126/m10684 v08553/m10713;v04213/m10685 v06258/m10715;v04232/m10685 v06286/m\
    10715;v04226/m10685 v06265/m10715;v04219/m10686 v06216/m10715;v04236/m10687 v06272/m10715;v058\
    25/m10688 v08715/m10716;v05844/m10688 v08750/m10716;v05861/m10688 v08736/m10716;v05838/m10688 \
    v08722/m10716;v05831/m10689 v08666/m10716;v05848/m10690 v08729/m10716;v05480/m10692 v09603/m10\
    717;v05445/m10691 v09569/m10718;v05473/m10692 v09609/m10718;v05487/m10692 v09563/m10717;v05437\
    /m10692 v09530/m10717;v08318/m10693 v10033/m10719;v08258/m10693 v09998/m10719;v08306/m10693 v0\
    9893/m10719;v08330/m10693 v10040/m10719;v08323/m10694 v09935/m10719;v08263/m10694 v09844/m1071\
    9;v06384/m10695 v09709/m10720;v06286/m10695 v09722/m10720;v06370/m10695 v09716/m10720;v06349/m\
    10695 v09641/m10720;v06391/m10695 v09695/m10721;v06244/m10695 v09655/m10721;v08890/m10696 v101\
    81/m10722;v08750/m10696 v10194/m10722;v08855/m10696 v10127/m10722;v08897/m10696 v10188/m10722;\
    v08827/m10696 v10087/m10722;v08876/m10696 v10167/m10723;v08701/m10696 v10101/m10723;v01003/m10\
    287;v01043/m10287;v01024/m10287"

/-- The block column at an offset from column 000 in row 046. -/
noncomputable def Row046From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 046 from column 000. -/
def Row046From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 46) (Row046From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row046From000Witnesses[j.val]?.getD []) (Row046From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 046 from column 000. -/
abbrev Row046From000Claim (j : Fin 95) : Prop := Row046From000Test j = true

theorem Row046From000Tail : ∀ j : Fin 49, Row046From000Claim (indexAfter (n := 95) 46 j) := by
  exact RowCheck000325.sound (fun j : Fin 49 => Row046From000Test (indexAfter (n := 95) 46 j))
    (by checked_rfl)

theorem Row046From000Check : ∀ j : Fin 95, 46 ≤ j.val + 0 → Row046From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 46) Row046From000Tail j hupper


theorem Row046From000OK (j : Fin 95) (hupper : 46 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 46).val] = some F ∧
      decodeFlag root block.flags[(Row046From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row046From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row046From000Check j hupper)



/-- The pattern keys and flag relabelings for row 047 starting at column 000. -/
noncomputable def Row047From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00237;v01015;v00261;v01070;v01036;v01877;v0196\
    7;v01984;v01930;v02004;v01343;v01422;v01401;v01363;v01439;v02119;v02251;v02230;v02193;v02136;v\
    02268;v02536;v02525;v02549;v02549;v02536;v02657;v02733;v02602;v02767;v02686;v02746;v02704;v027\
    78;v02759;v02613;v02759;v02704;v03045;v03066;v02893;v03082;v02911;v02990;v03008;v00201;v00236;\
    v00259"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00237/m10073;v01015/m10288;v00261/m10074;\
      v01070/m10288;v01036/m10288;v01877/m10111;v01967/m10111;v01984/m10112;v01930/m10111;v020\
      04/m10111;v01343/m10113;v01422/m10113;v01401/m10113;v01363/m10114;v01439/m10114;v02119/m\
      10115;v02251/m10115;v02230/m10115;v02193/m10115;v02136/m10116;v02268/m10116;v02536/m1036\
      3;v02525/m10122;v02549/m10120;v02549/m10119;v02536/m10289;v02657/m10124;v02733/m10124;v0\
      2602/m10124;v02767/m10124;v02686/m10125;v02746/m10125;v02704/m10127;v02778/m10127;v02759\
      /m10127;v02613/m10127;v02759/m10126;v02704/m10126;v03045/m10128;v03066/m10128;v02893/m10\
      128;v03082/m10129;v02911/m10129;v02990/m10128;v03008/m10129;v00201/m10073;v00236/m10073;\
      v00259/m10074"

/-- The block column at an offset from column 000 in row 047. -/
noncomputable def Row047From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 047 from column 000. -/
def Row047From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 47) (Row047From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row047From000Witnesses[j.val]?.getD []) (Row047From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 047 from column 000. -/
abbrev Row047From000Claim (j : Fin 95) : Prop := Row047From000Test j = true

theorem Row047From000Tail : ∀ j : Fin 48, Row047From000Claim (indexAfter (n := 95) 47 j) := by
  exact RowCheck000325.sound (fun j : Fin 48 => Row047From000Test (indexAfter (n := 95) 47 j))
    (by checked_rfl)

theorem Row047From000Check : ∀ j : Fin 95, 47 ≤ j.val + 0 → Row047From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 47) Row047From000Tail j hupper


theorem Row047From000OK (j : Fin 95) (hupper : 47 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 47).val] = some F ∧
      decodeFlag root block.flags[(Row047From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row047From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row047From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows040From000
end
end
end
