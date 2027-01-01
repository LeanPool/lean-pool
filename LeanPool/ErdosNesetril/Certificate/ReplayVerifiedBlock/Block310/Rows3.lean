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

namespace EN.Certificate.ReplayGluingRows.Block310.Rows008From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v00244;v00874;v00268;v00858;v00858;v01160;v01257;v01202;v01271;v01236;v00208;\
      v01036;v00243;v01091;v00267;v01065;v01104;v01327;v01385;v01326;v01406;v01405;v01862;v019\
      15;v01936;v01936;v01952;v02084;v02163;v02083;v02200;v02179;v02199;v00207;v01049;v00242;v\
      01010;v00267;v01065;v01031;v01883;v01973;v01989;v01936;v02010;v01348;v01427;v01406;v0136\
      8;v01443;v02126;v02258;v02237;v02200;v02146;v02274;v02536;v02520;v02545;v02547;v02532;v0\
      2658;v02734;v02603;v02768;v02688;v02748;v02713;v02782;v02768;v02617;v02764;v02709;v03047\
      \x3bv03068;v02895;v03084;v02916;v02992;v03013;v00206;v00241;v00266"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v00244/m10073;v00874/m10099;v00268/m10073;v00858/m10099;v00858/m10100;v01160/m1010\
    1;v01257/m10101;v01202/m10101;v01271/m10101;v01236/m10102;v00208/m10073;v01036/m10103;v00243/m\
    10073;v01091/m10103;v00267/m10074;v01065/m10104;v01104/m10104;v01327/m10105;v01385/m10106;v013\
    26/m10106;v01406/m10105;v01405/m10106;v01862/m10107;v01915/m10107;v01936/m10107;v01936/m10108;\
    v01952/m10107;v02084/m10109;v02163/m10110;v02083/m10110;v02200/m10109;v02179/m10110;v02199/m10\
    110;v00207/m10073;v01049/m10288;v00242/m10073;v01010/m10288;v00267/m10073;v01065/m10288;v01031\
    /m10288;v01883/m10111;v01973/m10111;v01989/m10111;v01936/m10111;v02010/m10111;v01348/m10113;v0\
    1427/m10113;v01406/m10113;v01368/m10114;v01443/m10114;v02126/m10115;v02258/m10115;v02237/m1011\
    5;v02200/m10115;v02146/m10116;v02274/m10116;v02536/m10117;v02520/m10122;v02545/m10120;v02547/m\
    10119;v02532/m10122;v02658/m10124;v02734/m10124;v02603/m10124;v02768/m10124;v02688/m10125;v027\
    48/m10125;v02713/m10127;v02782/m10126;v02768/m10127;v02617/m10126;v02764/m10126;v02709/m10126;\
    v03047/m10128;v03068/m10128;v02895/m10128;v03084/m10128;v02916/m10129;v02992/m10128;v03013/m10\
    129;v00206/m10073;v00241/m10073;v00266/m10074"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 95) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 83, Row012From000Claim (indexAfter (n := 95) 12 j) := by
  exact RowCheck000325.sound (fun j : Fin 83 => Row012From000Test (indexAfter (n := 95) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 95, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 95) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v03832 v04838;v00858;v03827 v04826;v03827 v04807;v03996 v05253;v04066 v05393\
      \x3bv04060 v05379;v04048 v05358;v04021 v05295;v00794;v04718 v07034;v00868;v04744 v07094;\
      v00851;v04724 v07068;v04749 v07088;v05007 v07435;v05050 v07472;v05025 v07435;v05035 v074\
      66;v05061 v07466;v04774 v07152;v04838 v07212;v04807 v07186;v04807 v07126;v04844 v07206;v\
      05253 v07525;v05393 v07562;v05379 v07525;v05330 v07556;v05295 v07495;v05400 v07556;v0079\
      5;v03913 v05445;v00869;v03952 v05480;v00852;v03939 v05461;v03958 v05473;v04507 v06253;v0\
      4542 v06400;v04547 v06358;v04530 v06330;v04553 v06379;v04089 v05577;v04119 v05682;v0411\
      3 v05640;v04094 v05535;v04124 v05661;v04588 v06505;v04635 v06652;v04629 v06610;v04618 v0\
      6582;v04593 v06456;v04640 v06631;v05445 v07590;v05480 v07625;v05437 v07619;v05487 v07620\
      \x3bv05473 v07591;v06253 v07838;v06400 v07864;v06358 v07746;v06295 v07858;v06393 v07819;\
      v06379 v07778;v05577 v07674;v05682 v07709;v05612 v07703;v05535 v07646;v05675 v07704;v056\
      61 v07675;v06505 v08038;v06652 v08064;v06610 v07946;v06547 v08058;v06456 v07908;v06645 v\
      08019;v06631 v07978;v00793;v00867;v00849"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v03832/m10365 v04838/m10388;v00858/m10099;v03827/m10365 v04826/m10388;v03827\
      /m10367 v04807/m10389;v03996/m10368 v05253/m10390;v04066/m10368 v05393/m10390;v04060/m10\
      368 v05379/m10390;v04048/m10368 v05358/m10390;v04021/m10368 v05295/m10390;v00794/m10100;\
      v04718/m10369 v07034/m10391;v00868/m10100;v04744/m10369 v07094/m10391;v00851/m10099;v047\
      24/m10370 v07068/m10391;v04749/m10370 v07088/m10391;v05007/m10371 v07435/m10392;v05050/m\
      10371 v07472/m10392;v05025/m10371 v07435/m10393;v05035/m10372 v07466/m10392;v05061/m1037\
      1 v07466/m10393;v04774/m10373 v07152/m10394;v04838/m10373 v07212/m10394;v04807/m10373 v0\
      7186/m10394;v04807/m10374 v07126/m10394;v04844/m10373 v07206/m10394;v05253/m10375 v07525\
      /m10395;v05393/m10375 v07562/m10395;v05379/m10375 v07525/m10396;v05330/m10375 v07556/m10\
      395;v05295/m10375 v07495/m10395;v05400/m10375 v07556/m10396;v00795/m10099;v03913/m10376 \
      v05445/m10397;v00869/m10099;v03952/m10376 v05480/m10398;v00852/m10099;v03939/m10376 v054\
      61/m10398;v03958/m10376 v05473/m10398;v04507/m10377 v06253/m10399;v04542/m10377 v06400/m\
      10399;v04547/m10377 v06358/m10399;v04530/m10377 v06330/m10399;v04553/m10377 v06379/m1039\
      9;v04089/m10379 v05577/m10400;v04119/m10379 v05682/m10400;v04113/m10379 v05640/m10400;v0\
      4094/m10380 v05535/m10400;v04124/m10380 v05661/m10400;v04588/m10381 v06505/m10401;v04635\
      /m10381 v06652/m10401;v04629/m10381 v06610/m10401;v04618/m10381 v06582/m10401;v04593/m10\
      382 v06456/m10401;v04640/m10382 v06631/m10401;v05445/m10383 v07590/m10403;v05480/m10384 \
      v07625/m10403;v05437/m10384 v07619/m10403;v05487/m10384 v07620/m10402;v05473/m10384 v075\
      91/m10402;v06253/m10385 v07838/m10404;v06400/m10385 v07864/m10404;v06358/m10385 v07746/m\
      10404;v06295/m10385 v07858/m10404;v06393/m10385 v07819/m10404;v06379/m10385 v07778/m1040\
      4;v05577/m10386 v07674/m10406;v05682/m10386 v07709/m10406;v05612/m10386 v07703/m10406;v0\
      5535/m10386 v07646/m10406;v05675/m10386 v07704/m10405;v05661/m10386 v07675/m10405;v06505\
      /m10387 v08038/m10407;v06652/m10387 v08064/m10407;v06610/m10387 v07946/m10407;v06547/m10\
      387 v08058/m10407;v06456/m10387 v07908/m10407;v06645/m10387 v08019/m10407;v06631/m10387 \
      v07978/m10407;v00793/m10099;v00867/m10099;v00849/m10099"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 95) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 82, Row013From000Claim (indexAfter (n := 95) 13 j) := by
  exact RowCheck000325.sound (fun j : Fin 82 => Row013From000Test (indexAfter (n := 95) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 95, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 95) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows008From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v00248;v00821;v00837;v01160;v01271;v01236;v01257;v01202;v00207;v01049;v0026\
      7;v01065;v00242;v01010;v01031;v01348;v01406;v01368;v01427;v01443;v01883;v01936;v01973;v0\
      1989;v02010;v02126;v02200;v02146;v02258;v02237;v02274;v00208;v01036;v00267;v01065;v00243\
      \x3bv01091;v01104;v01862;v01936;v01936;v01915;v01952;v01327;v01406;v01385;v01326;v01405;\
      v02084;v02200;v02179;v02163;v02083;v02199;v02536;v02545;v02520;v02532;v02547;v02713;v027\
      68;v02617;v02782;v02709;v02764;v02658;v02768;v02734;v02603;v02748;v02688;v03047;v03084;v\
      02916;v03068;v02895;v03013;v02992;v00206;v00266;v00241"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v00248/m10074;v00821/m10099;v00837/m10099;v01160/m10102;v01271/m10101;v01236/m10\
    101;v01257/m10102;v01202/m10102;v00207/m10074;v01049/m10104;v00267/m10074;v01065/m10104;v00242\
    /m10074;v01010/m10104;v01031/m10104;v01348/m10105;v01406/m10105;v01368/m10106;v01427/m10105;v0\
    1443/m10106;v01883/m10107;v01936/m10107;v01973/m10107;v01989/m10107;v02010/m10107;v02126/m1010\
    9;v02200/m10109;v02146/m10110;v02258/m10109;v02237/m10109;v02274/m10110;v00208/m10074;v01036/m\
    10287;v00267/m10073;v01065/m10288;v00243/m10074;v01091/m10287;v01104/m10288;v01862/m10111;v019\
    36/m10111;v01936/m10112;v01915/m10111;v01952/m10111;v01327/m10113;v01406/m10113;v01385/m10114;\
    v01326/m10114;v01405/m10114;v02084/m10115;v02200/m10115;v02179/m10116;v02163/m10116;v02083/m10\
    116;v02199/m10116;v02536/m10123;v02545/m10120;v02520/m10120;v02532/m10120;v02547/m10289;v02713\
    /m10124;v02768/m10124;v02617/m10125;v02782/m10125;v02709/m10125;v02764/m10125;v02658/m10127;v0\
    2768/m10127;v02734/m10127;v02603/m10127;v02748/m10126;v02688/m10126;v03047/m10129;v03084/m1012\
    8;v02916/m10128;v03068/m10129;v02895/m10129;v03013/m10128;v02992/m10129;v00206/m10074;v00266/m\
    10074;v00241/m10074"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 95) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 81, Row014From000Claim (indexAfter (n := 95) 14 j) := by
  exact RowCheck000325.sound (fun j : Fin 81 => Row014From000Test (indexAfter (n := 95) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 95, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 95) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v03815 v04820;v03821 v04800;v03984 v05239;v04048 v05358;v04041 v05351;v040\
      28 v05344;v04009 v05281;v00777;v04704 v07021;v00851;v04724 v07068;v00814;v04698 v07041;v\
      04717 v07054;v04999 v07417;v05035 v07466;v05029 v07429;v05017 v07442;v05042 v07455;v0476\
      2 v07139;v04807 v07186;v04787 v07159;v04793 v07113;v04814 v07172;v05232 v07507;v05330 v0\
      7556;v05323 v07519;v05309 v07532;v05274 v07489;v05337 v07545;v00778;v03907 v05424;v00852\
      \x3bv03939 v05461;v00815;v03926 v05451;v03946 v05456;v04501 v06225;v04530 v06330;v04530 \
      v06309;v04518 v06302;v04536 v06316;v04083 v05556;v04113 v05640;v04101 v05619;v04082 v055\
      14;v04112 v05626;v04576 v06477;v04618 v06582;v04611 v06561;v04600 v06554;v04575 v06428;v\
      04617 v06568;v05418 v07573;v05437 v07619;v05411 v07597;v05444 v07610;v05430 v07585;v0621\
      8 v07832;v06295 v07858;v06274 v07740;v06260 v07845;v06288 v07805;v06281 v07772;v05549 v0\
      7657;v05612 v07703;v05584 v07681;v05507 v07640;v05605 v07694;v05598 v07669;v06470 v08032\
      \x3bv06547 v08058;v06526 v07940;v06512 v08045;v06421 v07902;v06540 v08005;v06533 v07972;\
      v00775;v00849;v00812"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v03815/m10365 v04820/m10388;v03821/m10366 v04800/m10389;v03984/m10368 v05239/m1\
    0390;v04048/m10368 v05358/m10390;v04041/m10368 v05351/m10390;v04028/m10368 v05344/m10390;v0400\
    9/m10368 v05281/m10390;v00777/m10099;v04704/m10370 v07021/m10391;v00851/m10099;v04724/m10370 v\
    07068/m10391;v00814/m10099;v04698/m10370 v07041/m10391;v04717/m10370 v07054/m10391;v04999/m103\
    72 v07417/m10392;v05035/m10372 v07466/m10392;v05029/m10372 v07429/m10393;v05017/m10372 v07442/\
    m10392;v05042/m10372 v07455/m10392;v04762/m10373 v07139/m10394;v04807/m10373 v07186/m10394;v04\
    787/m10373 v07159/m10394;v04793/m10373 v07113/m10394;v04814/m10373 v07172/m10394;v05232/m1037\
    5 v07507/m10395;v05330/m10375 v07556/m10395;v05323/m10375 v07519/m10396;v05309/m10375 v07532/m\
    10395;v05274/m10375 v07489/m10395;v05337/m10375 v07545/m10395;v00778/m10099;v03907/m10376 v054\
    24/m10397;v00852/m10099;v03939/m10376 v05461/m10398;v00815/m10099;v03926/m10376 v05451/m10398;\
    v03946/m10376 v05456/m10398;v04501/m10377 v06225/m10399;v04530/m10377 v06330/m10399;v04530/m10\
    378 v06309/m10399;v04518/m10377 v06302/m10399;v04536/m10377 v06316/m10399;v04083/m10379 v05556\
    /m10400;v04113/m10379 v05640/m10400;v04101/m10380 v05619/m10400;v04082/m10380 v05514/m10400;v0\
    4112/m10380 v05626/m10400;v04576/m10381 v06477/m10401;v04618/m10381 v06582/m10401;v04611/m1038\
    2 v06561/m10401;v04600/m10382 v06554/m10401;v04575/m10382 v06428/m10401;v04617/m10382 v06568/m\
    10401;v05418/m10384 v07573/m10403;v05437/m10384 v07619/m10403;v05411/m10384 v07597/m10403;v054\
    44/m10384 v07610/m10403;v05430/m10384 v07585/m10402;v06218/m10385 v07832/m10404;v06295/m10385 \
    v07858/m10404;v06274/m10385 v07740/m10404;v06260/m10385 v07845/m10404;v06288/m10385 v07805/m10\
    404;v06281/m10385 v07772/m10404;v05549/m10386 v07657/m10406;v05612/m10386 v07703/m10406;v05584\
    /m10386 v07681/m10406;v05507/m10386 v07640/m10406;v05605/m10386 v07694/m10406;v05598/m10386 v0\
    7669/m10405;v06470/m10387 v08032/m10407;v06547/m10387 v08058/m10407;v06526/m10387 v07940/m1040\
    7;v06512/m10387 v08045/m10407;v06421/m10387 v07902/m10407;v06540/m10387 v08005/m10407;v06533/m\
    10387 v07972/m10407;v00775/m10099;v00849/m10099;v00812/m10099"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 95) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 80, Row015From000Claim (indexAfter (n := 95) 15 j) := by
  exact RowCheck000325.sound (fun j : Fin 80 => Row015From000Test (indexAfter (n := 95) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 95, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 95) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows016From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v03821 v04793;v03984 v05232;v04048 v05330;v04041 v05323;v04034 v05316;v04\
      009 v05274;v00776;v04711 v07021;v00850;v04737 v07068;v00831;v04710 v07047;v04736 v07061;\
      v05006 v07417;v05054 v07466;v05036 v07429;v05024 v07448;v05060 v07460;v04768 v07139;v048\
      26 v07186;v04800 v07165;v04800 v07113;v04832 v07179;v05239 v07507;v05358 v07556;v05351 v\
      07519;v05316 v07538;v05281 v07489;v05365 v07550;v00778;v03907 v05418;v00852;v03939 v0543\
      7;v00832;v03932 v05423;v03946 v05430;v04501 v06218;v04530 v06295;v04530 v06274;v04523 v0\
      6267;v04536 v06281;v04083 v05549;v04113 v05612;v04106 v05591;v04082 v05507;v04112 v05598\
      \x3bv04576 v06470;v04618 v06547;v04611 v06526;v04605 v06519;v04575 v06421;v04617 v06533;\
      v05424 v07573;v05461 v07619;v05423 v07603;v05462 v07614;v05456 v07585;v06225 v07832;v063\
      30 v07858;v06309 v07740;v06267 v07851;v06323 v07812;v06316 v07772;v05556 v07657;v05640 v\
      07703;v05591 v07687;v05514 v07640;v05633 v07698;v05626 v07669;v06477 v08032;v06582 v0805\
      8;v06561 v07940;v06519 v08051;v06428 v07902;v06575 v08012;v06568 v07972;v00775;v00849;v0\
      0830"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v03821/m10408 v04793/m10388;v03984/m10409 v05232/m10390;v04048/m10409 v05330/m\
    10390;v04041/m10409 v05323/m10390;v04034/m10368 v05316/m10390;v04009/m10409 v05274/m10390;v007\
    76/m10100;v04711/m10369 v07021/m10470;v00850/m10100;v04737/m10369 v07068/m10470;v00831/m10100;\
    v04710/m10370 v07047/m10391;v04736/m10370 v07061/m10470;v05006/m10372 v07417/m10473;v05054/m10\
    372 v07466/m10473;v05036/m10371 v07429/m10474;v05024/m10372 v07448/m10392;v05060/m10372 v07460\
    /m10473;v04768/m10373 v07139/m10477;v04826/m10373 v07186/m10477;v04800/m10373 v07165/m10394;v0\
    4800/m10374 v07113/m10477;v04832/m10373 v07179/m10477;v05239/m10375 v07507/m10479;v05358/m1037\
    5 v07556/m10479;v05351/m10375 v07519/m10480;v05316/m10375 v07538/m10395;v05281/m10375 v07489/m\
    10479;v05365/m10375 v07550/m10479;v00778/m10100;v03907/m10428 v05418/m10398;v00852/m10100;v039\
    39/m10428 v05437/m10398;v00832/m10099;v03932/m10376 v05423/m10398;v03946/m10428 v05430/m10398;\
    v04501/m10430 v06218/m10399;v04530/m10430 v06295/m10399;v04530/m10431 v06274/m10399;v04523/m10\
    377 v06267/m10399;v04536/m10430 v06281/m10399;v04083/m10434 v05549/m10400;v04113/m10434 v05612\
    /m10400;v04106/m10380 v05591/m10400;v04082/m10435 v05507/m10400;v04112/m10435 v05598/m10400;v0\
    4576/m10437 v06470/m10401;v04618/m10437 v06547/m10401;v04611/m10438 v06526/m10401;v04605/m1038\
    2 v06519/m10401;v04575/m10438 v06421/m10401;v04617/m10438 v06533/m10401;v05424/m10383 v07573/m\
    10505;v05461/m10384 v07619/m10505;v05423/m10384 v07603/m10403;v05462/m10383 v07614/m10505;v054\
    56/m10384 v07585/m10504;v06225/m10385 v07832/m10508;v06330/m10385 v07858/m10508;v06309/m10385 \
    v07740/m10508;v06267/m10385 v07851/m10404;v06323/m10385 v07812/m10404;v06316/m10385 v07772/m10\
    508;v05556/m10386 v07657/m10511;v05640/m10386 v07703/m10511;v05591/m10386 v07687/m10406;v05514\
    /m10386 v07640/m10511;v05633/m10386 v07698/m10511;v05626/m10386 v07669/m10510;v06477/m10387 v0\
    8032/m10513;v06582/m10387 v08058/m10513;v06561/m10387 v07940/m10513;v06519/m10387 v08051/m1040\
    7;v06428/m10387 v07902/m10513;v06575/m10387 v08012/m10407;v06568/m10387 v07972/m10513;v00775/m\
    10100;v00849/m10100;v00830/m10099"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 95) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 79, Row016From000Claim (indexAfter (n := 95) 16 j) := by
  exact RowCheck000325.sound (fun j : Fin 79 => Row016From000Test (indexAfter (n := 95) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 95, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 95) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v04258 v05887;v04271 v05900;v04265 v05894;v04270 v05899;v04264 v05893;v01115;\
    v05072 v08233;v01158;v05086 v08245;v01152;v05093 v08259;v05100 v08273;v05496 v08343;v05517 v08\
    363;v05503 v08349;v05524 v08377;v05538 v08391;v06074 v08662;v06086 v08676;v06093 v08697;v0609\
    3 v08683;v06105 v08711;v06409 v08914;v06430 v08934;v06416 v08920;v06444 v08955;v06437 v08941;v\
    06458 v08969;v01116;v05070 v08232;v01157;v05091 v08258;v01153;v05084 v08244;v05098 v08272;v060\
    73 v08661;v06092 v08696;v06092 v08682;v06085 v08675;v06104 v08710;v05495 v08342;v05523 v08376;\
    v05516 v08362;v05502 v08348;v05537 v08390;v06408 v08913;v06443 v08954;v06436 v08940;v06429 v08\
    933;v06415 v08919;v06457 v08968;v09512 v10357;v09519 v10371;v09518 v10370;v09533 v10324;v0953\
    2 v10323;v09618 v10626;v09630 v10640;v09623 v10444;v09644 v10654;v09658 v10549;v09665 v10591;v\
    09617 v10625;v09643 v10653;v09629 v10639;v09622 v10443;v09664 v10590;v09657 v10548;v10220 v108\
    75;v10232 v10889;v10225 v10764;v10231 v10888;v10224 v10763;v10246 v10842;v10245 v10841;v01114;\
    v01156;v01151"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v04258/m10412 v05887/m10468;v04271/m10410 v05900/m10466;v04265/m10411 v0\
      5894/m10467;v04270/m10412 v05899/m10468;v04264/m10413 v05893/m10469;v01115/m10102;v05072\
      /m10414 v08233/m10471;v01158/m10101;v05086/m10414 v08245/m10471;v01152/m10102;v05093/m10\
      414 v08259/m10471;v05100/m10414 v08273/m10471;v05496/m10415 v08343/m10475;v05517/m10415 \
      v08363/m10475;v05503/m10415 v08349/m10475;v05524/m10415 v08377/m10475;v05538/m10415 v083\
      91/m10475;v06074/m10416 v08662/m10478;v06086/m10416 v08676/m10478;v06093/m10416 v08697/m\
      10478;v06093/m10417 v08683/m10478;v06105/m10416 v08711/m10478;v06409/m10418 v08914/m1048\
      1;v06430/m10418 v08934/m10481;v06416/m10418 v08920/m10481;v06444/m10418 v08955/m10481;v0\
      6437/m10418 v08941/m10481;v06458/m10418 v08969/m10481;v01116/m10102;v05070/m10429 v08232\
      /m10489;v01157/m10101;v05091/m10429 v08258/m10489;v01153/m10102;v05084/m10429 v08244/m10\
      489;v05098/m10429 v08272/m10489;v06073/m10432 v08661/m10491;v06092/m10432 v08696/m10491;\
      v06092/m10433 v08682/m10491;v06085/m10432 v08675/m10491;v06104/m10432 v08710/m10491;v054\
      95/m10436 v08342/m10492;v05523/m10436 v08376/m10492;v05516/m10436 v08362/m10492;v05502/m\
      10436 v08348/m10493;v05537/m10436 v08390/m10492;v06408/m10439 v08913/m10494;v06443/m1043\
      9 v08954/m10494;v06436/m10439 v08940/m10494;v06429/m10439 v08933/m10494;v06415/m10439 v0\
      8919/m10495;v06457/m10439 v08968/m10494;v09512/m10449 v10357/m10507;v09519/m10448 v10371\
      /m10506;v09518/m10449 v10370/m10507;v09533/m10448 v10324/m10506;v09532/m10449 v10323/m10\
      507;v09618/m10450 v10626/m10509;v09630/m10450 v10640/m10509;v09623/m10450 v10444/m10509;\
      v09644/m10450 v10654/m10509;v09658/m10450 v10549/m10509;v09665/m10450 v10591/m10509;v096\
      17/m10452 v10625/m10512;v09643/m10452 v10653/m10512;v09629/m10452 v10639/m10512;v09622/m\
      10453 v10443/m10512;v09664/m10452 v10590/m10512;v09657/m10452 v10548/m10512;v10220/m1045\
      6 v10875/m10515;v10232/m10454 v10889/m10514;v10225/m10454 v10764/m10514;v10231/m10456 v1\
      0888/m10515;v10224/m10458 v10763/m10515;v10246/m10454 v10842/m10514;v10245/m10456 v10841\
      /m10515;v01114/m10102;v01156/m10101;v01151/m10102"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 95) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 78, Row017From000Claim (indexAfter (n := 95) 17 j) := by
  exact RowCheck000325.sound (fun j : Fin 78 => Row017From000Test (indexAfter (n := 95) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 95, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 95) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows016From000

end
