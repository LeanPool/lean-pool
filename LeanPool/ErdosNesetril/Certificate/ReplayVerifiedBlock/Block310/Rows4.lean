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

namespace EN.Certificate.ReplayGluingRows.Block310.Rows016From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v04313 v05953;v04291 v05924;v04317 v05957;v04306 v05939;v01158;v05086 v\
      08245;v01255;v05149 v08278;v01267;v05156 v08290;v05163 v08295;v05517 v08363;v05622 v0842\
      3;v05559 v08363;v05629 v08437;v05643 v08437;v06086 v08676;v06142 v08767;v06149 v08788;v0\
      6149 v08774;v06161 v08802;v06430 v08934;v06556 v09007;v06479 v08934;v06570 v09027;v0656\
      3 v09013;v06584 v09027;v01157;v05091 v08258;v01254;v05175 v08318;v01268;v05154 v08289;v0\
      5182 v08330;v06092 v08696;v06167 v08871;v06173 v08822;v06148 v08787;v06187 v08885;v0552\
      3 v08376;v05649 v08470;v05628 v08436;v05565 v08389;v05663 v08476;v06443 v08954;v06618 v0\
      9080;v06597 v09046;v06569 v09026;v06492 v08967;v06632 v09086;v09519 v10371;v09540 v10404\
      \x3bv09552 v10409;v09566 v10338;v09573 v10351;v09630 v10640;v09672 v10689;v09637 v10458;\
      v09684 v10703;v09698 v10563;v09705 v10605;v09643 v10653;v09711 v10723;v09683 v10702;v096\
      56 v10471;v09730 v10618;v09723 v10576;v10232 v10889;v10253 v10922;v10239 v10778;v10263 v\
      10927;v10244 v10791;v10269 v10856;v10274 v10869;v01156;v01253;v01266"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v04313/m10410 v05953/m10466;v04291/m10411 v05924/m10467;v04317/m10412 v05957\
    /m10468;v04306/m10413 v05939/m10469;v01158/m10101;v05086/m10414 v08245/m10471;v01255/m10101;v0\
    5149/m10414 v08278/m10471;v01267/m10102;v05156/m10414 v08290/m10471;v05163/m10414 v08295/m1047\
    1;v05517/m10415 v08363/m10475;v05622/m10415 v08423/m10475;v05559/m10415 v08363/m10476;v05629/m\
    10415 v08437/m10475;v05643/m10415 v08437/m10476;v06086/m10416 v08676/m10478;v06142/m10416 v087\
    67/m10478;v06149/m10416 v08788/m10478;v06149/m10417 v08774/m10478;v06161/m10416 v08802/m10478;\
    v06430/m10418 v08934/m10481;v06556/m10418 v09007/m10481;v06479/m10418 v08934/m10482;v06570/m10\
    418 v09027/m10481;v06563/m10418 v09013/m10481;v06584/m10418 v09027/m10482;v01157/m10101;v05091\
    /m10429 v08258/m10489;v01254/m10101;v05175/m10429 v08318/m10489;v01268/m10102;v05154/m10429 v0\
    8289/m10489;v05182/m10429 v08330/m10489;v06092/m10432 v08696/m10491;v06167/m10432 v08871/m1049\
    1;v06173/m10432 v08822/m10491;v06148/m10432 v08787/m10491;v06187/m10432 v08885/m10491;v05523/m\
    10436 v08376/m10492;v05649/m10436 v08470/m10492;v05628/m10436 v08436/m10492;v05565/m10436 v083\
    89/m10493;v05663/m10436 v08476/m10493;v06443/m10439 v08954/m10494;v06618/m10439 v09080/m10494;\
    v06597/m10439 v09046/m10494;v06569/m10439 v09026/m10494;v06492/m10439 v08967/m10495;v06632/m10\
    439 v09086/m10495;v09519/m10448 v10371/m10506;v09540/m10448 v10404/m10506;v09552/m10449 v10409\
    /m10507;v09566/m10448 v10338/m10506;v09573/m10448 v10351/m10507;v09630/m10450 v10640/m10509;v0\
    9672/m10450 v10689/m10509;v09637/m10451 v10458/m10509;v09684/m10450 v10703/m10509;v09698/m1045\
    0 v10563/m10509;v09705/m10450 v10605/m10509;v09643/m10452 v10653/m10512;v09711/m10452 v10723/m\
    10512;v09683/m10452 v10702/m10512;v09656/m10453 v10471/m10512;v09730/m10452 v10618/m10512;v097\
    23/m10453 v10576/m10512;v10232/m10454 v10889/m10514;v10253/m10454 v10922/m10514;v10239/m10455 \
    v10778/m10514;v10263/m10456 v10927/m10515;v10244/m10458 v10791/m10515;v10269/m10457 v10856/m10\
    514;v10274/m10459 v10869/m10515;v01156/m10101;v01253/m10101;v01266/m10102"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 95) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 77, Row018From000Claim (indexAfter (n := 95) 18 j) := by
  exact RowCheck000325.sound (fun j : Fin 77 => Row018From000Test (indexAfter (n := 95) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 95, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 95) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v04284 v05917;v04307 v05940;v04300 v05933;v01137;v05079 v08238;v01200;\
      v05121 v08245;v01234;v05128 v08266;v05135 v08273;v05510 v08356;v05594 v08403;v05552 v083\
      56;v05601 v08417;v05615 v08417;v06080 v08669;v06117 v08725;v06124 v08746;v06124 v08732;v\
      06136 v08760;v06423 v08927;v06521 v08981;v06472 v08927;v06535 v09001;v06528 v08987;v0654\
      9 v09001;v01136;v05105 v08251;v01199;v05189 v08306;v01233;v05168 v08282;v05203 v08311;v0\
      6098 v08689;v06180 v08850;v06180 v08815;v06154 v08780;v06199 v08864;v05530 v08369;v0565\
      6 v08450;v05635 v08429;v05572 v08382;v05677 v08463;v06450 v08947;v06625 v09060;v06604 v0\
      9039;v06576 v09019;v06499 v08960;v06646 v09073;v09526 v10364;v09547 v10385;v09558 v10397\
      \x3bv09592 v10331;v09599 v10344;v09637 v10633;v09677 v10668;v09630 v10451;v09698 v10682;\
      v09684 v10556;v09691 v10598;v09650 v10646;v09718 v10716;v09690 v10695;v09663 v10464;v097\
      42 v10611;v09729 v10569;v10239 v10882;v10258 v10903;v10232 v10771;v10269 v10915;v10244 v\
      10784;v10263 v10849;v10270 v10862;v01135;v01198;v01232"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v04284/m10410 v05917/m10466;v04307/m10410 v05940/m10466;v04300/m10413 \
      v05933/m10469;v01137/m10101;v05079/m10414 v08238/m10471;v01200/m10101;v05121/m10414 v082\
      45/m10472;v01234/m10101;v05128/m10414 v08266/m10472;v05135/m10414 v08273/m10472;v05510/m\
      10415 v08356/m10475;v05594/m10415 v08403/m10475;v05552/m10415 v08356/m10476;v05601/m1041\
      5 v08417/m10475;v05615/m10415 v08417/m10476;v06080/m10416 v08669/m10478;v06117/m10416 v0\
      8725/m10478;v06124/m10416 v08746/m10478;v06124/m10417 v08732/m10478;v06136/m10416 v08760\
      /m10478;v06423/m10418 v08927/m10481;v06521/m10418 v08981/m10481;v06472/m10418 v08927/m10\
      482;v06535/m10418 v09001/m10481;v06528/m10418 v08987/m10481;v06549/m10418 v09001/m10482;\
      v01136/m10101;v05105/m10429 v08251/m10489;v01199/m10101;v05189/m10429 v08306/m10489;v012\
      33/m10101;v05168/m10429 v08282/m10490;v05203/m10429 v08311/m10490;v06098/m10432 v08689/m\
      10491;v06180/m10432 v08850/m10491;v06180/m10433 v08815/m10491;v06154/m10432 v08780/m1049\
      1;v06199/m10432 v08864/m10491;v05530/m10436 v08369/m10492;v05656/m10436 v08450/m10492;v0\
      5635/m10436 v08429/m10492;v05572/m10436 v08382/m10493;v05677/m10436 v08463/m10492;v06450\
      /m10439 v08947/m10494;v06625/m10439 v09060/m10494;v06604/m10439 v09039/m10494;v06576/m10\
      439 v09019/m10494;v06499/m10439 v08960/m10495;v06646/m10439 v09073/m10494;v09526/m10448 \
      v10364/m10506;v09547/m10448 v10385/m10506;v09558/m10449 v10397/m10506;v09592/m10448 v103\
      31/m10506;v09599/m10448 v10344/m10507;v09637/m10450 v10633/m10509;v09677/m10450 v10668/m\
      10509;v09630/m10451 v10451/m10509;v09698/m10451 v10682/m10509;v09684/m10451 v10556/m1050\
      9;v09691/m10451 v10598/m10509;v09650/m10452 v10646/m10512;v09718/m10452 v10716/m10512;v0\
      9690/m10452 v10695/m10512;v09663/m10453 v10464/m10512;v09742/m10453 v10611/m10512;v09729\
      /m10453 v10569/m10512;v10239/m10454 v10882/m10514;v10258/m10454 v10903/m10514;v10232/m10\
      455 v10771/m10514;v10269/m10456 v10915/m10514;v10244/m10459 v10784/m10515;v10263/m10457 \
      v10849/m10514;v10270/m10455 v10862/m10515;v01135/m10101;v01198/m10101;v01232/m10101"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 95) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 76, Row019From000Claim (indexAfter (n := 95) 19 j) := by
  exact RowCheck000325.sound (fun j : Fin 76 => Row019From000Test (indexAfter (n := 95) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 95, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 95) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows016From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v04312 v05952;v04290 v05923;v01152;v05093 v08259;v01267;v05156 v08290\
      \x3bv01249;v05177 v08319;v05184 v08331;v05524 v08377;v05629 v08437;v05566 v08391;v05650 \
      v08471;v05664 v08477;v06093 v08697;v06149 v08788;v06168 v08872;v06174 v08823;v06188 v088\
      86;v06444 v08955;v06570 v09027;v06493 v08969;v06619 v09081;v06598 v09047;v06633 v09087;v\
      01153;v05084 v08244;v01268;v05154 v08289;v01250;v05147 v08277;v05161 v08294;v06085 v0867\
      5;v06148 v08787;v06148 v08773;v06141 v08766;v06160 v08801;v05516 v08362;v05628 v08436;v0\
      5621 v08422;v05558 v08361;v05642 v08435;v06429 v08933;v06569 v09026;v06562 v09012;v0655\
      5 v09006;v06478 v08932;v06583 v09025;v09518 v10370;v09552 v10409;v09539 v10403;v09572 v1\
      0352;v09565 v10337;v09644 v10654;v09684 v10703;v09658 v10472;v09712 v10724;v09724 v10577\
      \x3bv09731 v10619;v09629 v10639;v09683 v10702;v09671 v10688;v09635 v10457;v09704 v10604;\
      v09697 v10562;v10231 v10888;v10263 v10927;v10246 v10792;v10252 v10921;v10237 v10777;v102\
      75 v10870;v10268 v10855;v01151;v01266;v01248"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v04312/m10412 v05952/m10468;v04290/m10413 v05923/m10469;v01152/m10102;v050\
    93/m10414 v08259/m10471;v01267/m10102;v05156/m10414 v08290/m10471;v01249/m10102;v05177/m10414 \
    v08319/m10471;v05184/m10414 v08331/m10471;v05524/m10415 v08377/m10475;v05629/m10415 v08437/m10\
    475;v05566/m10415 v08391/m10476;v05650/m10415 v08471/m10475;v05664/m10415 v08477/m10475;v06093\
    /m10416 v08697/m10478;v06149/m10416 v08788/m10478;v06168/m10416 v08872/m10478;v06174/m10416 v0\
    8823/m10478;v06188/m10416 v08886/m10478;v06444/m10418 v08955/m10481;v06570/m10418 v09027/m1048\
    1;v06493/m10418 v08969/m10482;v06619/m10418 v09081/m10481;v06598/m10418 v09047/m10481;v06633/m\
    10418 v09087/m10481;v01153/m10102;v05084/m10429 v08244/m10489;v01268/m10102;v05154/m10429 v082\
    89/m10489;v01250/m10102;v05147/m10429 v08277/m10490;v05161/m10429 v08294/m10490;v06085/m10432 \
    v08675/m10491;v06148/m10432 v08787/m10491;v06148/m10433 v08773/m10491;v06141/m10432 v08766/m10\
    491;v06160/m10432 v08801/m10491;v05516/m10436 v08362/m10492;v05628/m10436 v08436/m10492;v05621\
    /m10436 v08422/m10493;v05558/m10436 v08361/m10493;v05642/m10436 v08435/m10493;v06429/m10439 v0\
    8933/m10494;v06569/m10439 v09026/m10494;v06562/m10439 v09012/m10495;v06555/m10439 v09006/m1049\
    5;v06478/m10439 v08932/m10495;v06583/m10439 v09025/m10495;v09518/m10449 v10370/m10507;v09552/m\
    10449 v10409/m10507;v09539/m10449 v10403/m10507;v09572/m10449 v10352/m10506;v09565/m10449 v103\
    37/m10507;v09644/m10450 v10654/m10509;v09684/m10450 v10703/m10509;v09658/m10451 v10472/m10509;\
    v09712/m10450 v10724/m10509;v09724/m10450 v10577/m10509;v09731/m10450 v10619/m10509;v09629/m10\
    452 v10639/m10512;v09683/m10452 v10702/m10512;v09671/m10452 v10688/m10512;v09635/m10453 v10457\
    /m10512;v09704/m10452 v10604/m10512;v09697/m10452 v10562/m10512;v10231/m10456 v10888/m10515;v1\
    0263/m10456 v10927/m10515;v10246/m10455 v10792/m10514;v10252/m10456 v10921/m10515;v10237/m1045\
    8 v10777/m10515;v10275/m10456 v10870/m10514;v10268/m10459 v10855/m10515;v01151/m10102;v01266/m\
    10102;v01248/m10102"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 95) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 75, Row020From000Claim (indexAfter (n := 95) 20 j) := by
  exact RowCheck000325.sound (fun j : Fin 75 => Row020From000Test (indexAfter (n := 95) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 95, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 95) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v04283 v05916;v01131;v05107 v08252;v01228;v05170 v08283;v01194;v05191 v08\
    307;v05205 v08312;v05531 v08370;v05636 v08430;v05573 v08384;v05657 v08451;v05678 v08464;v0609\
    9 v08690;v06155 v08781;v06181 v08851;v06181 v08816;v06200 v08865;v06451 v08948;v06577 v09020;v\
    06500 v08962;v06626 v09061;v06605 v09040;v06647 v09074;v01132;v05077 v08237;v01229;v05126 v082\
    63;v01195;v05119 v08242;v05133 v08270;v06079 v08668;v06123 v08745;v06123 v08731;v06116 v08724;\
    v06135 v08759;v05509 v08355;v05600 v08416;v05593 v08402;v05551 v08354;v05614 v08415;v06422 v08\
    926;v06534 v09000;v06527 v08986;v06520 v08980;v06471 v08925;v06548 v08999;v09525 v10363;v0955\
    9 v10396;v09546 v10384;v09598 v10345;v09591 v10330;v09651 v10647;v09691 v10696;v09665 v10465;v\
    09719 v10717;v09731 v10570;v09743 v10612;v09636 v10632;v09696 v10681;v09676 v10667;v09628 v104\
    50;v09689 v10597;v09682 v10555;v10238 v10881;v10270 v10914;v10245 v10785;v10257 v10902;v10230 \
    v10770;v10268 v10863;v10262 v10848;v01130;v01227;v01193"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v04283/m10412 v05916/m10468;v01131/m10102;v05107/m10414 v08252/m10471;v01\
    228/m10102;v05170/m10414 v08283/m10471;v01194/m10102;v05191/m10414 v08307/m10471;v05205/m1041\
    4 v08312/m10471;v05531/m10415 v08370/m10475;v05636/m10415 v08430/m10475;v05573/m10415 v08384/m\
    10476;v05657/m10415 v08451/m10475;v05678/m10415 v08464/m10475;v06099/m10416 v08690/m10478;v061\
    55/m10416 v08781/m10478;v06181/m10416 v08851/m10478;v06181/m10417 v08816/m10478;v06200/m10416 \
    v08865/m10478;v06451/m10418 v08948/m10481;v06577/m10418 v09020/m10481;v06500/m10418 v08962/m10\
    482;v06626/m10418 v09061/m10481;v06605/m10418 v09040/m10481;v06647/m10418 v09074/m10481;v01132\
    /m10102;v05077/m10429 v08237/m10490;v01229/m10102;v05126/m10429 v08263/m10490;v01195/m10102;v0\
    5119/m10429 v08242/m10490;v05133/m10429 v08270/m10490;v06079/m10432 v08668/m10491;v06123/m1043\
    2 v08745/m10491;v06123/m10433 v08731/m10491;v06116/m10432 v08724/m10491;v06135/m10432 v08759/m\
    10491;v05509/m10436 v08355/m10492;v05600/m10436 v08416/m10492;v05593/m10436 v08402/m10493;v055\
    51/m10436 v08354/m10493;v05614/m10436 v08415/m10493;v06422/m10439 v08926/m10494;v06534/m10439 \
    v09000/m10494;v06527/m10439 v08986/m10495;v06520/m10439 v08980/m10495;v06471/m10439 v08925/m10\
    495;v06548/m10439 v08999/m10495;v09525/m10449 v10363/m10507;v09559/m10448 v10396/m10507;v09546\
    /m10449 v10384/m10507;v09598/m10449 v10345/m10506;v09591/m10449 v10330/m10507;v09651/m10450 v1\
    0647/m10509;v09691/m10450 v10696/m10509;v09665/m10451 v10465/m10509;v09719/m10450 v10717/m1050\
    9;v09731/m10451 v10570/m10509;v09743/m10450 v10612/m10509;v09636/m10452 v10632/m10512;v09696/m\
    10453 v10681/m10512;v09676/m10453 v10667/m10512;v09628/m10453 v10450/m10512;v09689/m10453 v105\
    97/m10512;v09682/m10453 v10555/m10512;v10238/m10456 v10881/m10515;v10270/m10454 v10914/m10515;\
    v10245/m10457 v10785/m10514;v10257/m10458 v10902/m10515;v10230/m10458 v10770/m10515;v10268/m10\
    458 v10863/m10514;v10262/m10459 v10848/m10515;v01130/m10102;v01227/m10102;v01193/m10102"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 95) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 74, Row021From000Claim (indexAfter (n := 95) 21 j) := by
  exact RowCheck000325.sound (fun j : Fin 74 => Row021From000Test (indexAfter (n := 95) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 95, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 95) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows016From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v00169;v01016;v00205;v01037;v00192;v01051;v01071;v01291;v01328;v01307;v0\
    1349;v01370;v01845;v01861;v01882;v01881;v01898;v02045;v02082;v02062;v02124;v02103;v02145;v0017\
    1;v01004;v00204;v01044;v00194;v01025;v01059;v01840;v01875;v01875;v01856;v01893;v01279;v01337;v\
    01316;v01297;v01358;v02039;v02118;v02097;v02076;v02056;v02139;v02517;v02537;v02529;v02548;v025\
    43;v02638;v02659;v02583;v02714;v02671;v02693;v02624;v02700;v02645;v02569;v02679;v02666;v03026;\
    v03046;v02873;v03041;v02868;v02970;v02965;v00168;v00203;v00191"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v00169/m10074;v01016/m10103;v00205/m10073;v01037/m10103;v00192/m10074;v0\
    1051/m10103;v01071/m10103;v01291/m10105;v01328/m10105;v01307/m10105;v01349/m10105;v01370/m1010\
    5;v01845/m10108;v01861/m10108;v01882/m10107;v01881/m10108;v01898/m10108;v02045/m10109;v02082/m\
    10109;v02062/m10109;v02124/m10109;v02103/m10109;v02145/m10109;v00171/m10074;v01004/m10287;v002\
    04/m10073;v01044/m10287;v00194/m10074;v01025/m10287;v01059/m10287;v01840/m10111;v01875/m10111;\
    v01875/m10112;v01856/m10111;v01893/m10111;v01279/m10113;v01337/m10113;v01316/m10113;v01297/m10\
    114;v01358/m10113;v02039/m10115;v02118/m10115;v02097/m10115;v02076/m10115;v02056/m10116;v02139\
    /m10115;v02517/m10121;v02537/m10363;v02529/m10123;v02548/m10118;v02543/m10121;v02638/m10124;v0\
    2659/m10124;v02583/m10124;v02714/m10124;v02671/m10125;v02693/m10124;v02624/m10127;v02700/m1012\
    7;v02645/m10127;v02569/m10127;v02679/m10127;v02666/m10127;v03026/m10129;v03046/m10128;v02873/m\
    10128;v03041/m10129;v02868/m10129;v02970/m10128;v02965/m10129;v00168/m10074;v00203/m10073;v001\
    91/m10074"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 95) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 73, Row022From000Claim (indexAfter (n := 95) 22 j) := by
  exact RowCheck000325.sound (fun j : Fin 73 => Row022From000Test (indexAfter (n := 95) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 95, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 95) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v03953 v05973;v01037;v03959 v05979;v01051;v03914 v05992;v03940 v05\
      986;v04215 v06262;v04228 v06269;v04221 v06220;v04233 v06290;v04237 v06276;v05176 v08543;\
      v05183 v08549;v05092 v08562;v05190 v08562;v05127 v08555;v05827 v08718;v05840 v08725;v058\
      33 v08669;v05845 v08753;v05863 v08739;v05849 v08732;v01013;v04988 v09494;v01034;v04964 v\
      09500;v01048;v04965 v09497;v04982 v09505;v06055 v09540;v06042 v09547;v06042 v09519;v0599\
      1 v09573;v06061 v09559;v07039 v09760;v07052 v09787;v07019 v09766;v07045 v09749;v07059 v0\
      9783;v08621 v09986;v08628 v09993;v08607 v09832;v08561 v10000;v08634 v09881;v08641 v09958\
      \x3bv05483 v09604;v05476 v09610;v05446 v09571;v05440 v09531;v05488 v09564;v06387 v09711;\
      v06373 v09718;v06352 v09643;v06289 v09723;v06247 v09656;v06394 v09696;v08315 v10034;v083\
      27 v10041;v08255 v09999;v08303 v09894;v08264 v09845;v08322 v09936;v08891 v10183;v08898 v\
      10190;v08828 v10089;v08751 v10195;v08856 v10129;v08702 v10102;v08877 v10168;v01012;v0103\
      3;v01046"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v03953/m10419 v05973/m10483;v01037/m10103;v03959/m10419 v05979/m10\
      483;v01051/m10103;v03914/m10419 v05992/m10483;v03940/m10420 v05986/m10484;v04215/m10421 \
      v06262/m10485;v04228/m10421 v06269/m10485;v04221/m10421 v06220/m10485;v04233/m10422 v062\
      90/m10485;v04237/m10423 v06276/m10485;v05176/m10424 v08543/m10486;v05183/m10424 v08549/m\
      10486;v05092/m10424 v08562/m10486;v05190/m10424 v08562/m10487;v05127/m10424 v08555/m1048\
      6;v05827/m10425 v08718/m10488;v05840/m10425 v08725/m10488;v05833/m10425 v08669/m10488;v0\
      5845/m10426 v08753/m10488;v05863/m10425 v08739/m10488;v05849/m10427 v08732/m10488;v01013\
      /m10103;v04988/m10441 v09494/m10497;v01034/m10103;v04964/m10441 v09500/m10496;v01048/m10\
      104;v04965/m10440 v09497/m10498;v04982/m10441 v09505/m10499;v06055/m10442 v09540/m10500;\
      v06042/m10442 v09547/m10500;v06042/m10443 v09519/m10500;v05991/m10442 v09573/m10500;v060\
      61/m10442 v09559/m10500;v07039/m10444 v09760/m10501;v07052/m10444 v09787/m10501;v07019/m\
      10444 v09766/m10502;v07045/m10445 v09749/m10501;v07059/m10444 v09783/m10501;v08621/m1044\
      6 v09986/m10503;v08628/m10446 v09993/m10503;v08607/m10446 v09832/m10503;v08561/m10446 v1\
      0000/m10503;v08634/m10447 v09881/m10503;v08641/m10446 v09958/m10503;v05483/m10460 v09604\
      /m10516;v05476/m10460 v09610/m10517;v05446/m10461 v09571/m10517;v05440/m10460 v09531/m10\
      516;v05488/m10461 v09564/m10516;v06387/m10462 v09711/m10518;v06373/m10462 v09718/m10518;\
      v06352/m10462 v09643/m10518;v06289/m10462 v09723/m10519;v06247/m10462 v09656/m10519;v063\
      94/m10462 v09696/m10519;v08315/m10464 v10034/m10520;v08327/m10464 v10041/m10520;v08255/m\
      10464 v09999/m10520;v08303/m10464 v09894/m10520;v08264/m10463 v09845/m10520;v08322/m1046\
      4 v09936/m10520;v08891/m10465 v10183/m10521;v08898/m10465 v10190/m10521;v08828/m10465 v1\
      0089/m10521;v08751/m10465 v10195/m10522;v08856/m10465 v10129/m10521;v08702/m10465 v10102\
      /m10522;v08877/m10465 v10168/m10522;v01012/m10103;v01033/m10103;v01046/m10104"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 95) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 72, Row023From000Claim (indexAfter (n := 95) 23 j) := by
  exact RowCheck000325.sound (fun j : Fin 72 => Row023From000Test (indexAfter (n := 95) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 95, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 95) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows016From000

end
