/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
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
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P022

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock327.B0006 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows072From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 072 starting at column 000. -/
noncomputable def Row072From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07404 v12498;v07352 v\
    12461;v07322 v12482;v07382 v12482;v07399 v12502;v10096 v13174;v10209 v13348;v10190 v13329;v101\
    75 v13304;v10109 v13265;v10136 v13218;v10201 v13355;v09701 v12942;v09733 v12986;v09646 v12856;\
    v09661 v12902;v09714 v12967;v09727 v12992;v12925 v14523;v13026 v14533;v13020 v14523;v12924 v14\
    521;v12870 v14528;v13019 v14521;v12981 v14528;v10173 v13301;v10205 v13345;v10092 v13171;v1010\
    7 v13261;v10132 v13215;v10186 v13326;v10199 v13351;v13284 v14584;v13385 v14594;v13379 v14584;v\
    13283 v14582;v13185 v14589;v13229 v14549;v13378 v14582;v13340 v14589;v02468;v02494;v02462;v024\
    80"

/-- The serialization and relabeling witnesses for row 072 from column 000. -/
noncomputable def Row072From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07404/EN.Certificate.\
    RowMoves326337.m568 v12498/EN.Certificate.RowMoves326337.m597;v07352/EN.Certificate.RowMoves32\
    6337.m568 v12461/EN.Certificate.RowMoves326337.m597;v07322/EN.Certificate.RowMoves326337.m568 \
    v12482/EN.Certificate.RowMoves326337.m597;v07382/EN.Certificate.RowMoves326337.m628 v12482/EN.\
    Certificate.RowMoves326337.m648;v07399/EN.Certificate.RowMoves326337.m628 v12502/EN.Certificat\
    e.RowMoves326337.m646;v10096/EN.Certificate.RowMoves326337.m569 v13174/EN.Certificate.RowMoves\
    326337.m598;v10209/EN.Certificate.RowMoves326337.m569 v13348/EN.Certificate.RowMoves326337.m59\
    8;v10190/EN.Certificate.RowMoves326337.m569 v13329/EN.Certificate.RowMoves326337.m598;v10175/E\
    N.Certificate.RowMoves326337.m570 v13304/EN.Certificate.RowMoves326337.m598;v10109/EN.Certific\
    ate.RowMoves326337.m570 v13265/EN.Certificate.RowMoves326337.m598;v10136/EN.Certificate.RowMov\
    es326337.m569 v13218/EN.Certificate.RowMoves326337.m598;v10201/EN.Certificate.RowMoves326337.m\
    570 v13355/EN.Certificate.RowMoves326337.m598;v09701/EN.Certificate.RowMoves326337.m575 v12942\
    /EN.Certificate.RowMoves326337.m612;v09733/EN.Certificate.RowMoves326337.m576 v12986/EN.Certif\
    icate.RowMoves326337.m612;v09646/EN.Certificate.RowMoves326337.m576 v12856/EN.Certificate.RowM\
    oves326337.m612;v09661/EN.Certificate.RowMoves326337.m575 v12902/EN.Certificate.RowMoves326337\
    .m612;v09714/EN.Certificate.RowMoves326337.m576 v12967/EN.Certificate.RowMoves326337.m612;v097\
    27/EN.Certificate.RowMoves326337.m575 v12992/EN.Certificate.RowMoves326337.m612;v12925/EN.Cert\
    ificate.RowMoves326337.m577 v14523/EN.Certificate.RowMoves326337.m613;v13026/EN.Certificate.Ro\
    wMoves326337.m578 v14533/EN.Certificate.RowMoves326337.m616;v13020/EN.Certificate.RowMoves3263\
    37.m577 v14523/EN.Certificate.RowMoves326337.m656;v12924/EN.Certificate.RowMoves326337.m578 v1\
    4521/EN.Certificate.RowMoves326337.m616;v12870/EN.Certificate.RowMoves326337.m578 v14528/EN.Ce\
    rtificate.RowMoves326337.m658;v13019/EN.Certificate.RowMoves326337.m578 v14521/EN.Certificate.\
    RowMoves326337.m617;v12981/EN.Certificate.RowMoves326337.m578 v14528/EN.Certificate.RowMoves32\
    6337.m660;v10173/EN.Certificate.RowMoves326337.m583 v13301/EN.Certificate.RowMoves326337.m622;\
    v10205/EN.Certificate.RowMoves326337.m584 v13345/EN.Certificate.RowMoves326337.m622;v10092/EN.\
    Certificate.RowMoves326337.m584 v13171/EN.Certificate.RowMoves326337.m622;v10107/EN.Certificat\
    e.RowMoves326337.m583 v13261/EN.Certificate.RowMoves326337.m622;v10132/EN.Certificate.RowMoves\
    326337.m584 v13215/EN.Certificate.RowMoves326337.m622;v10186/EN.Certificate.RowMoves326337.m58\
    4 v13326/EN.Certificate.RowMoves326337.m622;v10199/EN.Certificate.RowMoves326337.m583 v13351/E\
    N.Certificate.RowMoves326337.m622;v13284/EN.Certificate.RowMoves326337.m585 v14584/EN.Certific\
    ate.RowMoves326337.m623;v13385/EN.Certificate.RowMoves326337.m586 v14594/EN.Certificate.RowMov\
    es326337.m626;v13379/EN.Certificate.RowMoves326337.m585 v14584/EN.Certificate.RowMoves326337.m\
    670;v13283/EN.Certificate.RowMoves326337.m586 v14582/EN.Certificate.RowMoves326337.m626;v13185\
    /EN.Certificate.RowMoves326337.m586 v14589/EN.Certificate.RowMoves326337.m672;v13229/EN.Certif\
    icate.RowMoves326337.m586 v14549/EN.Certificate.RowMoves326337.m626;v13378/EN.Certificate.RowM\
    oves326337.m586 v14582/EN.Certificate.RowMoves326337.m627;v13340/EN.Certificate.RowMoves326337\
    .m586 v14589/EN.Certificate.RowMoves326337.m674;v02468/EN.Certificate.RowMoves326337.m26;v0249\
    4/EN.Certificate.RowMoves326337.m31;v02462/EN.Certificate.RowMoves326337.m31;v02480/EN.Certifi\
    cate.RowMoves326337.m29"

/-- The block column at an offset from column 000 in row 072. -/
noncomputable def Row072From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 072 from column 000. -/
def Row072From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 72) (Row072From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row072From000Witnesses[j.val]?.getD []) (Row072From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 072 from column 000. -/
abbrev Row072From000Claim (j : Fin 116) : Prop := Row072From000Test j = true

theorem Row072From000Tail : ∀ j : Fin 44, Row072From000Claim (indexAfter (n := 116) 72 j) := by
  exact RowCheck326337.sound (fun j : Fin 44 => Row072From000Test (indexAfter (n := 116) 72 j))
    (by checked_rfl)

theorem Row072From000Check : ∀ j : Fin 116, 72 ≤ j.val + 0 → Row072From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 72) Row072From000Tail j hupper


theorem Row072From000OK (j : Fin 116) (hupper : 72 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 72).val] = some F ∧
      decodeFlag root block.flags[(Row072From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row072From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row072From000Check j hupper)



/-- The pattern keys and flag relabelings for row 073 starting at column 000. -/
noncomputable def Row073From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07327 v12446;v0\
      7304 v12451;v07339 v12451;v07346 v12466;v10082 v13162;v10175 v13304;v10168 v13298;v1014\
      2 v13292;v10074 v13251;v10121 v13206;v10154 v13311;v09632 v12844;v09646 v12856;v09613 v1\
      2831;v09620 v12837;v09639 v12850;v09653 v12862;v12883 v14503;v12924 v14521;v12917 v14517\
      \x3bv12876 v14492;v12838 v14498;v12910 v14508;v12896 v14513;v10078 v13159;v10092 v13171;\
      v10052 v13140;v10059 v13152;v10064 v13146;v10085 v13165;v10099 v13177;v13242 v14564;v132\
      83 v14582;v13276 v14578;v13235 v14553;v13153 v14559;v13197 v14543;v13269 v14569;v13255 v\
      14574;v02450;v02462;v02421;v02437"

/-- The serialization and relabeling witnesses for row 073 from column 000. -/
noncomputable def Row073From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07327/EN.Certificate\
    .RowMoves326337.m568 v12446/EN.Certificate.RowMoves326337.m597;v07304/EN.Certificate.RowMoves3\
    26337.m568 v12451/EN.Certificate.RowMoves326337.m597;v07339/EN.Certificate.RowMoves326337.m62\
    8 v12451/EN.Certificate.RowMoves326337.m648;v07346/EN.Certificate.RowMoves326337.m628 v12466/E\
    N.Certificate.RowMoves326337.m646;v10082/EN.Certificate.RowMoves326337.m569 v13162/EN.Certific\
    ate.RowMoves326337.m598;v10175/EN.Certificate.RowMoves326337.m570 v13304/EN.Certificate.RowMov\
    es326337.m598;v10168/EN.Certificate.RowMoves326337.m570 v13298/EN.Certificate.RowMoves326337.m\
    598;v10142/EN.Certificate.RowMoves326337.m570 v13292/EN.Certificate.RowMoves326337.m598;v10074\
    /EN.Certificate.RowMoves326337.m570 v13251/EN.Certificate.RowMoves326337.m598;v10121/EN.Certif\
    icate.RowMoves326337.m570 v13206/EN.Certificate.RowMoves326337.m598;v10154/EN.Certificate.RowM\
    oves326337.m570 v13311/EN.Certificate.RowMoves326337.m598;v09632/EN.Certificate.RowMoves326337\
    .m576 v12844/EN.Certificate.RowMoves326337.m612;v09646/EN.Certificate.RowMoves326337.m576 v128\
    56/EN.Certificate.RowMoves326337.m612;v09613/EN.Certificate.RowMoves326337.m576 v12831/EN.Cert\
    ificate.RowMoves326337.m612;v09620/EN.Certificate.RowMoves326337.m576 v12837/EN.Certificate.Ro\
    wMoves326337.m612;v09639/EN.Certificate.RowMoves326337.m576 v12850/EN.Certificate.RowMoves3263\
    37.m612;v09653/EN.Certificate.RowMoves326337.m576 v12862/EN.Certificate.RowMoves326337.m612;v1\
    2883/EN.Certificate.RowMoves326337.m578 v14503/EN.Certificate.RowMoves326337.m616;v12924/EN.Ce\
    rtificate.RowMoves326337.m578 v14521/EN.Certificate.RowMoves326337.m616;v12917/EN.Certificate.\
    RowMoves326337.m578 v14517/EN.Certificate.RowMoves326337.m616;v12876/EN.Certificate.RowMoves32\
    6337.m578 v14492/EN.Certificate.RowMoves326337.m616;v12838/EN.Certificate.RowMoves326337.m578 \
    v14498/EN.Certificate.RowMoves326337.m616;v12910/EN.Certificate.RowMoves326337.m578 v14508/EN.\
    Certificate.RowMoves326337.m616;v12896/EN.Certificate.RowMoves326337.m578 v14513/EN.Certificat\
    e.RowMoves326337.m616;v10078/EN.Certificate.RowMoves326337.m584 v13159/EN.Certificate.RowMoves\
    326337.m622;v10092/EN.Certificate.RowMoves326337.m584 v13171/EN.Certificate.RowMoves326337.m62\
    2;v10052/EN.Certificate.RowMoves326337.m584 v13140/EN.Certificate.RowMoves326337.m622;v10059/E\
    N.Certificate.RowMoves326337.m584 v13152/EN.Certificate.RowMoves326337.m622;v10064/EN.Certific\
    ate.RowMoves326337.m584 v13146/EN.Certificate.RowMoves326337.m622;v10085/EN.Certificate.RowMov\
    es326337.m584 v13165/EN.Certificate.RowMoves326337.m622;v10099/EN.Certificate.RowMoves326337.m\
    584 v13177/EN.Certificate.RowMoves326337.m622;v13242/EN.Certificate.RowMoves326337.m586 v14564\
    /EN.Certificate.RowMoves326337.m626;v13283/EN.Certificate.RowMoves326337.m586 v14582/EN.Certif\
    icate.RowMoves326337.m626;v13276/EN.Certificate.RowMoves326337.m586 v14578/EN.Certificate.RowM\
    oves326337.m626;v13235/EN.Certificate.RowMoves326337.m586 v14553/EN.Certificate.RowMoves326337\
    .m626;v13153/EN.Certificate.RowMoves326337.m586 v14559/EN.Certificate.RowMoves326337.m626;v131\
    97/EN.Certificate.RowMoves326337.m586 v14543/EN.Certificate.RowMoves326337.m626;v13269/EN.Cert\
    ificate.RowMoves326337.m586 v14569/EN.Certificate.RowMoves326337.m626;v13255/EN.Certificate.Ro\
    wMoves326337.m586 v14574/EN.Certificate.RowMoves326337.m626;v02450/EN.Certificate.RowMoves3263\
    37.m31;v02462/EN.Certificate.RowMoves326337.m31;v02421/EN.Certificate.RowMoves326337.m31;v0243\
    7/EN.Certificate.RowMoves326337.m31"

/-- The block column at an offset from column 000 in row 073. -/
noncomputable def Row073From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 073 from column 000. -/
def Row073From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 73) (Row073From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row073From000Witnesses[j.val]?.getD []) (Row073From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 073 from column 000. -/
abbrev Row073From000Claim (j : Fin 116) : Prop := Row073From000Test j = true

theorem Row073From000Tail : ∀ j : Fin 43, Row073From000Claim (indexAfter (n := 116) 73 j) := by
  exact RowCheck326337.sound (fun j : Fin 43 => Row073From000Test (indexAfter (n := 116) 73 j))
    (by checked_rfl)

theorem Row073From000Check : ∀ j : Fin 116, 73 ≤ j.val + 0 → Row073From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 73) Row073From000Tail j hupper


theorem Row073From000OK (j : Fin 116) (hupper : 73 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 73).val] = some F ∧
      decodeFlag root block.flags[(Row073From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row073From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row073From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows072From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows072From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 074 starting at column 000. -/
noncomputable def Row074From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07299 v12472;v\
      07311 v12477;v07317 v12487;v10061 v13156;v10109 v13265;v10102 v13258;v10074 v13251;v1005\
      5 v13238;v10067 v13200;v10088 v13272;v09626 v12888;v09661 v12902;v09620 v12837;v09614 v1\
      2875;v09654 v12895;v09640 v12909;v12839 v14499;v12870 v14528;v12864 v14514;v12838 v14498\
      \x3bv12832 v14493;v12863 v14513;v12851 v14509;v10072 v13247;v10107 v13261;v10059 v13152;\
      v10053 v13234;v10065 v13196;v10100 v13254;v10086 v13268;v13154 v14560;v13185 v14589;v131\
      79 v14575;v13153 v14559;v13141 v14554;v13147 v14544;v13178 v14574;v13166 v14570;v02440;v\
      02480;v02437;v02423"

/-- The serialization and relabeling witnesses for row 074 from column 000. -/
noncomputable def Row074From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07299/EN.Certificat\
    e.RowMoves326337.m568 v12472/EN.Certificate.RowMoves326337.m597;v07311/EN.Certificate.RowMoves\
    326337.m628 v12477/EN.Certificate.RowMoves326337.m646;v07317/EN.Certificate.RowMoves326337.m62\
    8 v12487/EN.Certificate.RowMoves326337.m646;v10061/EN.Certificate.RowMoves326337.m570 v13156/E\
    N.Certificate.RowMoves326337.m598;v10109/EN.Certificate.RowMoves326337.m570 v13265/EN.Certific\
    ate.RowMoves326337.m598;v10102/EN.Certificate.RowMoves326337.m570 v13258/EN.Certificate.RowMov\
    es326337.m598;v10074/EN.Certificate.RowMoves326337.m570 v13251/EN.Certificate.RowMoves326337.m\
    598;v10055/EN.Certificate.RowMoves326337.m570 v13238/EN.Certificate.RowMoves326337.m598;v10067\
    /EN.Certificate.RowMoves326337.m570 v13200/EN.Certificate.RowMoves326337.m598;v10088/EN.Certif\
    icate.RowMoves326337.m570 v13272/EN.Certificate.RowMoves326337.m598;v09626/EN.Certificate.RowM\
    oves326337.m575 v12888/EN.Certificate.RowMoves326337.m612;v09661/EN.Certificate.RowMoves326337\
    .m575 v12902/EN.Certificate.RowMoves326337.m612;v09620/EN.Certificate.RowMoves326337.m576 v128\
    37/EN.Certificate.RowMoves326337.m612;v09614/EN.Certificate.RowMoves326337.m575 v12875/EN.Cert\
    ificate.RowMoves326337.m612;v09654/EN.Certificate.RowMoves326337.m575 v12895/EN.Certificate.Ro\
    wMoves326337.m612;v09640/EN.Certificate.RowMoves326337.m575 v12909/EN.Certificate.RowMoves3263\
    37.m612;v12839/EN.Certificate.RowMoves326337.m577 v14499/EN.Certificate.RowMoves326337.m614;v1\
    2870/EN.Certificate.RowMoves326337.m578 v14528/EN.Certificate.RowMoves326337.m658;v12864/EN.Ce\
    rtificate.RowMoves326337.m577 v14514/EN.Certificate.RowMoves326337.m614;v12838/EN.Certificate.\
    RowMoves326337.m578 v14498/EN.Certificate.RowMoves326337.m616;v12832/EN.Certificate.RowMoves32\
    6337.m578 v14493/EN.Certificate.RowMoves326337.m658;v12863/EN.Certificate.RowMoves326337.m578 \
    v14513/EN.Certificate.RowMoves326337.m617;v12851/EN.Certificate.RowMoves326337.m578 v14509/EN.\
    Certificate.RowMoves326337.m658;v10072/EN.Certificate.RowMoves326337.m583 v13247/EN.Certificat\
    e.RowMoves326337.m622;v10107/EN.Certificate.RowMoves326337.m583 v13261/EN.Certificate.RowMoves\
    326337.m622;v10059/EN.Certificate.RowMoves326337.m584 v13152/EN.Certificate.RowMoves326337.m62\
    2;v10053/EN.Certificate.RowMoves326337.m583 v13234/EN.Certificate.RowMoves326337.m622;v10065/E\
    N.Certificate.RowMoves326337.m583 v13196/EN.Certificate.RowMoves326337.m622;v10100/EN.Certific\
    ate.RowMoves326337.m583 v13254/EN.Certificate.RowMoves326337.m622;v10086/EN.Certificate.RowMov\
    es326337.m583 v13268/EN.Certificate.RowMoves326337.m622;v13154/EN.Certificate.RowMoves326337.m\
    585 v14560/EN.Certificate.RowMoves326337.m624;v13185/EN.Certificate.RowMoves326337.m586 v14589\
    /EN.Certificate.RowMoves326337.m672;v13179/EN.Certificate.RowMoves326337.m585 v14575/EN.Certif\
    icate.RowMoves326337.m624;v13153/EN.Certificate.RowMoves326337.m586 v14559/EN.Certificate.RowM\
    oves326337.m626;v13141/EN.Certificate.RowMoves326337.m586 v14554/EN.Certificate.RowMoves326337\
    .m672;v13147/EN.Certificate.RowMoves326337.m586 v14544/EN.Certificate.RowMoves326337.m672;v131\
    78/EN.Certificate.RowMoves326337.m586 v14574/EN.Certificate.RowMoves326337.m627;v13166/EN.Cert\
    ificate.RowMoves326337.m586 v14570/EN.Certificate.RowMoves326337.m672;v02440/EN.Certificate.Ro\
    wMoves326337.m27;v02480/EN.Certificate.RowMoves326337.m29;v02437/EN.Certificate.RowMoves326337\
    .m31;v02423/EN.Certificate.RowMoves326337.m29"

/-- The block column at an offset from column 000 in row 074. -/
noncomputable def Row074From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 074 from column 000. -/
def Row074From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 74) (Row074From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row074From000Witnesses[j.val]?.getD []) (Row074From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 074 from column 000. -/
abbrev Row074From000Claim (j : Fin 116) : Prop := Row074From000Test j = true

theorem Row074From000Tail : ∀ j : Fin 42, Row074From000Claim (indexAfter (n := 116) 74 j) := by
  exact RowCheck326337.sound (fun j : Fin 42 => Row074From000Test (indexAfter (n := 116) 74 j))
    (by checked_rfl)

theorem Row074From000Check : ∀ j : Fin 116, 74 ≤ j.val + 0 → Row074From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 74) Row074From000Tail j hupper


theorem Row074From000OK (j : Fin 116) (hupper : 74 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 74).val] = some F ∧
      decodeFlag root block.flags[(Row074From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row074From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row074From000Check j hupper)



/-- The pattern keys and flag relabelings for row 075 starting at column 000. -/
noncomputable def Row075From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07364 v12477;\
      v07376 v12493;v10075 v13156;v10162 v13265;v10155 v13258;v10148 v13251;v10081 v13244;v101\
      22 v13200;v10169 v13279;v09674 v12888;v09686 v12902;v09625 v12837;v09633 v12882;v09679 v\
      12895;v09693 v12916;v12890 v14499;v12956 v14528;v12950 v14514;v12889 v14498;v12845 v1450\
      4;v12949 v14513;v12937 v14518;v10146 v13247;v10158 v13261;v10071 v13152;v10079 v13241;v1\
      0118 v13196;v10151 v13254;v10165 v13275;v13249 v14560;v13315 v14589;v13309 v14575;v1324\
      8 v14559;v13160 v14565;v13204 v14544;v13308 v14574;v13296 v14579;v02440;v02480;v02437;v0\
      2452"

/-- The serialization and relabeling witnesses for row 075 from column 000. -/
noncomputable def Row075From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07364/EN.Certifica\
    te.RowMoves326337.m568 v12477/EN.Certificate.RowMoves326337.m649;v07376/EN.Certificate.RowMove\
    s326337.m568 v12493/EN.Certificate.RowMoves326337.m647;v10075/EN.Certificate.RowMoves326337.m5\
    69 v13156/EN.Certificate.RowMoves326337.m650;v10162/EN.Certificate.RowMoves326337.m569 v13265/\
    EN.Certificate.RowMoves326337.m650;v10155/EN.Certificate.RowMoves326337.m569 v13258/EN.Certifi\
    cate.RowMoves326337.m650;v10148/EN.Certificate.RowMoves326337.m570 v13251/EN.Certificate.RowMo\
    ves326337.m650;v10081/EN.Certificate.RowMoves326337.m570 v13244/EN.Certificate.RowMoves326337.\
    m598;v10122/EN.Certificate.RowMoves326337.m569 v13200/EN.Certificate.RowMoves326337.m650;v1016\
    9/EN.Certificate.RowMoves326337.m569 v13279/EN.Certificate.RowMoves326337.m650;v09674/EN.Certi\
    ficate.RowMoves326337.m576 v12888/EN.Certificate.RowMoves326337.m653;v09686/EN.Certificate.Row\
    Moves326337.m576 v12902/EN.Certificate.RowMoves326337.m653;v09625/EN.Certificate.RowMoves32633\
    7.m576 v12837/EN.Certificate.RowMoves326337.m653;v09633/EN.Certificate.RowMoves326337.m575 v12\
    882/EN.Certificate.RowMoves326337.m612;v09679/EN.Certificate.RowMoves326337.m576 v12895/EN.Cer\
    tificate.RowMoves326337.m653;v09693/EN.Certificate.RowMoves326337.m576 v12916/EN.Certificate.R\
    owMoves326337.m653;v12890/EN.Certificate.RowMoves326337.m577 v14499/EN.Certificate.RowMoves326\
    337.m657;v12956/EN.Certificate.RowMoves326337.m578 v14528/EN.Certificate.RowMoves326337.m659;v\
    12950/EN.Certificate.RowMoves326337.m577 v14514/EN.Certificate.RowMoves326337.m657;v12889/EN.C\
    ertificate.RowMoves326337.m578 v14498/EN.Certificate.RowMoves326337.m661;v12845/EN.Certificate\
    .RowMoves326337.m578 v14504/EN.Certificate.RowMoves326337.m658;v12949/EN.Certificate.RowMoves3\
    26337.m578 v14513/EN.Certificate.RowMoves326337.m662;v12937/EN.Certificate.RowMoves326337.m57\
    8 v14518/EN.Certificate.RowMoves326337.m659;v10146/EN.Certificate.RowMoves326337.m584 v13247/E\
    N.Certificate.RowMoves326337.m667;v10158/EN.Certificate.RowMoves326337.m584 v13261/EN.Certific\
    ate.RowMoves326337.m667;v10071/EN.Certificate.RowMoves326337.m584 v13152/EN.Certificate.RowMov\
    es326337.m667;v10079/EN.Certificate.RowMoves326337.m583 v13241/EN.Certificate.RowMoves326337.m\
    622;v10118/EN.Certificate.RowMoves326337.m584 v13196/EN.Certificate.RowMoves326337.m667;v10151\
    /EN.Certificate.RowMoves326337.m584 v13254/EN.Certificate.RowMoves326337.m667;v10165/EN.Certif\
    icate.RowMoves326337.m584 v13275/EN.Certificate.RowMoves326337.m667;v13249/EN.Certificate.RowM\
    oves326337.m585 v14560/EN.Certificate.RowMoves326337.m671;v13315/EN.Certificate.RowMoves326337\
    .m586 v14589/EN.Certificate.RowMoves326337.m673;v13309/EN.Certificate.RowMoves326337.m585 v145\
    75/EN.Certificate.RowMoves326337.m671;v13248/EN.Certificate.RowMoves326337.m586 v14559/EN.Cert\
    ificate.RowMoves326337.m675;v13160/EN.Certificate.RowMoves326337.m586 v14565/EN.Certificate.Ro\
    wMoves326337.m672;v13204/EN.Certificate.RowMoves326337.m586 v14544/EN.Certificate.RowMoves3263\
    37.m673;v13308/EN.Certificate.RowMoves326337.m586 v14574/EN.Certificate.RowMoves326337.m676;v1\
    3296/EN.Certificate.RowMoves326337.m586 v14579/EN.Certificate.RowMoves326337.m673;v02440/EN.Ce\
    rtificate.RowMoves326337.m28;v02480/EN.Certificate.RowMoves326337.m30;v02437/EN.Certificate.Ro\
    wMoves326337.m32;v02452/EN.Certificate.RowMoves326337.m29"

/-- The block column at an offset from column 000 in row 075. -/
noncomputable def Row075From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 075 from column 000. -/
def Row075From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 75) (Row075From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row075From000Witnesses[j.val]?.getD []) (Row075From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 075 from column 000. -/
abbrev Row075From000Claim (j : Fin 116) : Prop := Row075From000Test j = true

theorem Row075From000Tail : ∀ j : Fin 41, Row075From000Claim (indexAfter (n := 116) 75 j) := by
  exact RowCheck326337.sound (fun j : Fin 41 => Row075From000Test (indexAfter (n := 116) 75 j))
    (by checked_rfl)

theorem Row075From000Check : ∀ j : Fin 116, 75 ≤ j.val + 0 → Row075From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 75) Row075From000Tail j hupper


theorem Row075From000OK (j : Fin 116) (hupper : 75 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 75).val] = some F ∧
      decodeFlag root block.flags[(Row075From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row075From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row075From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows072From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows072From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 076 starting at column 000. -/
noncomputable def Row076From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07393 v12512;v101\
    10 v13187;v10214 v13361;v10202 v13342;v10161 v13317;v10095 v13286;v10135 v13231;v10189 v13381;\
    v09687 v12955;v09740 v12999;v09660 v12869;v09647 v12923;v09726 v12980;v09715 v13018;v12904 v14\
    529;v13000 v14537;v12994 v14529;v12903 v14527;v12857 v14522;v12993 v14527;v12968 v14522;v1015\
    9 v13314;v10212 v13358;v10106 v13184;v10093 v13282;v10133 v13228;v10198 v13339;v10187 v13377;v\
    13263 v14590;v13359 v14598;v13353 v14590;v13262 v14588;v13172 v14583;v13216 v14550;v13352 v145\
    88;v13327 v14583;v02484;v02506;v02478;v02464"

/-- The serialization and relabeling witnesses for row 076 from column 000. -/
noncomputable def Row076From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07393/EN.Certific\
    ate.RowMoves326337.m568 v12512/EN.Certificate.RowMoves326337.m597;v10110/EN.Certificate.RowMov\
    es326337.m569 v13187/EN.Certificate.RowMoves326337.m598;v10214/EN.Certificate.RowMoves326337.m\
    570 v13361/EN.Certificate.RowMoves326337.m598;v10202/EN.Certificate.RowMoves326337.m569 v13342\
    /EN.Certificate.RowMoves326337.m598;v10161/EN.Certificate.RowMoves326337.m570 v13317/EN.Certif\
    icate.RowMoves326337.m598;v10095/EN.Certificate.RowMoves326337.m570 v13286/EN.Certificate.RowM\
    oves326337.m598;v10135/EN.Certificate.RowMoves326337.m570 v13231/EN.Certificate.RowMoves326337\
    .m598;v10189/EN.Certificate.RowMoves326337.m570 v13381/EN.Certificate.RowMoves326337.m598;v096\
    87/EN.Certificate.RowMoves326337.m575 v12955/EN.Certificate.RowMoves326337.m612;v09740/EN.Cert\
    ificate.RowMoves326337.m576 v12999/EN.Certificate.RowMoves326337.m612;v09660/EN.Certificate.Ro\
    wMoves326337.m576 v12869/EN.Certificate.RowMoves326337.m612;v09647/EN.Certificate.RowMoves3263\
    37.m575 v12923/EN.Certificate.RowMoves326337.m612;v09726/EN.Certificate.RowMoves326337.m576 v1\
    2980/EN.Certificate.RowMoves326337.m612;v09715/EN.Certificate.RowMoves326337.m575 v13018/EN.Ce\
    rtificate.RowMoves326337.m612;v12904/EN.Certificate.RowMoves326337.m577 v14529/EN.Certificate.\
    RowMoves326337.m613;v13000/EN.Certificate.RowMoves326337.m578 v14537/EN.Certificate.RowMoves32\
    6337.m616;v12994/EN.Certificate.RowMoves326337.m577 v14529/EN.Certificate.RowMoves326337.m656;\
    v12903/EN.Certificate.RowMoves326337.m578 v14527/EN.Certificate.RowMoves326337.m616;v12857/EN.\
    Certificate.RowMoves326337.m578 v14522/EN.Certificate.RowMoves326337.m658;v12993/EN.Certificat\
    e.RowMoves326337.m578 v14527/EN.Certificate.RowMoves326337.m617;v12968/EN.Certificate.RowMoves\
    326337.m578 v14522/EN.Certificate.RowMoves326337.m660;v10159/EN.Certificate.RowMoves326337.m58\
    3 v13314/EN.Certificate.RowMoves326337.m622;v10212/EN.Certificate.RowMoves326337.m584 v13358/E\
    N.Certificate.RowMoves326337.m622;v10106/EN.Certificate.RowMoves326337.m584 v13184/EN.Certific\
    ate.RowMoves326337.m622;v10093/EN.Certificate.RowMoves326337.m583 v13282/EN.Certificate.RowMov\
    es326337.m622;v10133/EN.Certificate.RowMoves326337.m583 v13228/EN.Certificate.RowMoves326337.m\
    622;v10198/EN.Certificate.RowMoves326337.m584 v13339/EN.Certificate.RowMoves326337.m622;v10187\
    /EN.Certificate.RowMoves326337.m583 v13377/EN.Certificate.RowMoves326337.m622;v13263/EN.Certif\
    icate.RowMoves326337.m585 v14590/EN.Certificate.RowMoves326337.m623;v13359/EN.Certificate.RowM\
    oves326337.m586 v14598/EN.Certificate.RowMoves326337.m626;v13353/EN.Certificate.RowMoves326337\
    .m585 v14590/EN.Certificate.RowMoves326337.m670;v13262/EN.Certificate.RowMoves326337.m586 v145\
    88/EN.Certificate.RowMoves326337.m626;v13172/EN.Certificate.RowMoves326337.m586 v14583/EN.Cert\
    ificate.RowMoves326337.m672;v13216/EN.Certificate.RowMoves326337.m586 v14550/EN.Certificate.Ro\
    wMoves326337.m672;v13352/EN.Certificate.RowMoves326337.m586 v14588/EN.Certificate.RowMoves3263\
    37.m627;v13327/EN.Certificate.RowMoves326337.m586 v14583/EN.Certificate.RowMoves326337.m674;v0\
    2484/EN.Certificate.RowMoves326337.m26;v02506/EN.Certificate.RowMoves326337.m31;v02478/EN.Cert\
    ificate.RowMoves326337.m31;v02464/EN.Certificate.RowMoves326337.m29"

/-- The block column at an offset from column 000 in row 076. -/
noncomputable def Row076From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 076 from column 000. -/
def Row076From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 76) (Row076From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row076From000Witnesses[j.val]?.getD []) (Row076From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 076 from column 000. -/
abbrev Row076From000Claim (j : Fin 116) : Prop := Row076From000Test j = true

theorem Row076From000Tail : ∀ j : Fin 40, Row076From000Claim (indexAfter (n := 116) 76 j) := by
  exact RowCheck326337.sound (fun j : Fin 40 => Row076From000Test (indexAfter (n := 116) 76 j))
    (by checked_rfl)

theorem Row076From000Check : ∀ j : Fin 116, 76 ≤ j.val + 0 → Row076From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 76) Row076From000Tail j hupper


theorem Row076From000OK (j : Fin 116) (hupper : 76 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 76).val] = some F ∧
      decodeFlag root block.flags[(Row076From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row076From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row076From000Check j hupper)



/-- The pattern keys and flag relabelings for row 077 starting at column 000. -/
noncomputable def Row077From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11260 v1405\
      5;v11292 v14087;v11286 v14081;v11279 v14074;v11266 v14068;v11273 v14062;v11299 v14100;v1\
      3602 v14782;v13554 v14821;v13507 v14729;v13501 v14789;v13587 v14807;v13581 v14814;v1468\
      7 v15130;v14701 v15187;v14694 v15156;v14707 v15149;v14693 v15142;v14718 v15173;v14712 v1\
      5166;v14603 v14958;v14620 v15012;v14612 v14964;v14608 v14970;v14608 v14895;v14632 v14984\
      \x3bv14625 v14991;v14885 v15292;v14932 v15349;v14918 v15318;v14911 v15311;v14897 v15304;\
      v14890 v15268;v14946 v15335;v14939 v15328;v02795;v02892;v02850;v02829"

/-- The serialization and relabeling witnesses for row 077 from column 000. -/
noncomputable def Row077From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11260/EN.Ce\
      rtificate.RowMoves326337.m629 v14055/EN.Certificate.RowMoves326337.m651;v11292/EN.Certif\
      icate.RowMoves326337.m629 v14087/EN.Certificate.RowMoves326337.m651;v11286/EN.Certificat\
      e.RowMoves326337.m630 v14081/EN.Certificate.RowMoves326337.m652;v11279/EN.Certificate.Ro\
      wMoves326337.m629 v14074/EN.Certificate.RowMoves326337.m651;v11266/EN.Certificate.RowMov\
      es326337.m629 v14068/EN.Certificate.RowMoves326337.m651;v11273/EN.Certificate.RowMoves32\
      6337.m630 v14062/EN.Certificate.RowMoves326337.m652;v11299/EN.Certificate.RowMoves326337\
      .m630 v14100/EN.Certificate.RowMoves326337.m652;v13602/EN.Certificate.RowMoves326337.m63\
      1 v14782/EN.Certificate.RowMoves326337.m654;v13554/EN.Certificate.RowMoves326337.m632 v1\
      4821/EN.Certificate.RowMoves326337.m654;v13507/EN.Certificate.RowMoves326337.m632 v14729\
      /EN.Certificate.RowMoves326337.m654;v13501/EN.Certificate.RowMoves326337.m631 v14789/EN.\
      Certificate.RowMoves326337.m654;v13587/EN.Certificate.RowMoves326337.m632 v14807/EN.Cert\
      ificate.RowMoves326337.m654;v13581/EN.Certificate.RowMoves326337.m631 v14814/EN.Certific\
      ate.RowMoves326337.m654;v14687/EN.Certificate.RowMoves326337.m634 v15130/EN.Certificate.\
      RowMoves326337.m663;v14701/EN.Certificate.RowMoves326337.m633 v15187/EN.Certificate.RowM\
      oves326337.m663;v14694/EN.Certificate.RowMoves326337.m633 v15156/EN.Certificate.RowMoves\
      326337.m663;v14707/EN.Certificate.RowMoves326337.m634 v15149/EN.Certificate.RowMoves3263\
      37.m663;v14693/EN.Certificate.RowMoves326337.m634 v15142/EN.Certificate.RowMoves326337.m\
      663;v14718/EN.Certificate.RowMoves326337.m634 v15173/EN.Certificate.RowMoves326337.m663;\
      v14712/EN.Certificate.RowMoves326337.m634 v15166/EN.Certificate.RowMoves326337.m663;v146\
      03/EN.Certificate.RowMoves326337.m635 v14958/EN.Certificate.RowMoves326337.m668;v14620/E\
      N.Certificate.RowMoves326337.m635 v15012/EN.Certificate.RowMoves326337.m668;v14612/EN.Ce\
      rtificate.RowMoves326337.m641 v14964/EN.Certificate.RowMoves326337.m669;v14608/EN.Certif\
      icate.RowMoves326337.m637 v14970/EN.Certificate.RowMoves326337.m668;v14608/EN.Certificat\
      e.RowMoves326337.m638 v14895/EN.Certificate.RowMoves326337.m668;v14632/EN.Certificate.Ro\
      wMoves326337.m636 v14984/EN.Certificate.RowMoves326337.m668;v14625/EN.Certificate.RowMov\
      es326337.m635 v14991/EN.Certificate.RowMoves326337.m668;v14885/EN.Certificate.RowMoves32\
      6337.m644 v15292/EN.Certificate.RowMoves326337.m677;v14932/EN.Certificate.RowMoves326337\
      .m644 v15349/EN.Certificate.RowMoves326337.m677;v14918/EN.Certificate.RowMoves326337.m64\
      4 v15318/EN.Certificate.RowMoves326337.m677;v14911/EN.Certificate.RowMoves326337.m644 v1\
      5311/EN.Certificate.RowMoves326337.m677;v14897/EN.Certificate.RowMoves326337.m644 v15304\
      /EN.Certificate.RowMoves326337.m677;v14890/EN.Certificate.RowMoves326337.m645 v15268/EN.\
      Certificate.RowMoves326337.m677;v14946/EN.Certificate.RowMoves326337.m644 v15335/EN.Cert\
      ificate.RowMoves326337.m677;v14939/EN.Certificate.RowMoves326337.m644 v15328/EN.Certific\
      ate.RowMoves326337.m677;v02795/EN.Certificate.RowMoves326337.m33;v02892/EN.Certificate.R\
      owMoves326337.m33;v02850/EN.Certificate.RowMoves326337.m33;v02829/EN.Certificate.RowMove\
      s326337.m33"

/-- The block column at an offset from column 000 in row 077. -/
noncomputable def Row077From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 077 from column 000. -/
def Row077From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 77) (Row077From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row077From000Witnesses[j.val]?.getD []) (Row077From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 077 from column 000. -/
abbrev Row077From000Claim (j : Fin 116) : Prop := Row077From000Test j = true

theorem Row077From000Tail : ∀ j : Fin 39, Row077From000Claim (indexAfter (n := 116) 77 j) := by
  exact RowCheck326337.sound (fun j : Fin 39 => Row077From000Test (indexAfter (n := 116) 77 j))
    (by checked_rfl)

theorem Row077From000Check : ∀ j : Fin 116, 77 ≤ j.val + 0 → Row077From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 77) Row077From000Tail j hupper


theorem Row077From000OK (j : Fin 116) (hupper : 77 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 77).val] = some F ∧
      decodeFlag root block.flags[(Row077From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row077From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row077From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows072From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows072From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 078 starting at column 000. -/
noncomputable def Row078From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11459 v14286;v1\
    1439 v14259;v11412 v14226;v11331 v14194;v11379 v14148;v11466 v14299;v13554 v14821;v13521 v1487\
    0;v13467 v14775;v13487 v14853;v13528 v14863;v13540 v14877;v14701 v15187;v14786 v15254;v14733 v\
    15187;v14800 v15236;v14757 v15230;v14825 v15236;v14811 v15230;v14620 v15012;v14636 v15123;v146\
    17 v15011;v14624 v15042;v14631 v14951;v14640 v15098;v14647 v15117;v14932 v15349;v15107 v15416;\
    v15062 v15349;v15038 v15398;v14993 v15392;v14945 v15286;v15112 v15398;v15092 v15392;v02892;v03\
    065;v03006;v02989"

/-- The serialization and relabeling witnesses for row 078 from column 000. -/
noncomputable def Row078From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11459/EN.Certif\
    icate.RowMoves326337.m629 v14286/EN.Certificate.RowMoves326337.m651;v11439/EN.Certificate.RowM\
    oves326337.m630 v14259/EN.Certificate.RowMoves326337.m652;v11412/EN.Certificate.RowMoves326337\
    .m629 v14226/EN.Certificate.RowMoves326337.m651;v11331/EN.Certificate.RowMoves326337.m629 v141\
    94/EN.Certificate.RowMoves326337.m651;v11379/EN.Certificate.RowMoves326337.m630 v14148/EN.Cert\
    ificate.RowMoves326337.m652;v11466/EN.Certificate.RowMoves326337.m630 v14299/EN.Certificate.Ro\
    wMoves326337.m652;v13554/EN.Certificate.RowMoves326337.m632 v14821/EN.Certificate.RowMoves3263\
    37.m654;v13521/EN.Certificate.RowMoves326337.m632 v14870/EN.Certificate.RowMoves326337.m655;v1\
    3467/EN.Certificate.RowMoves326337.m632 v14775/EN.Certificate.RowMoves326337.m654;v13487/EN.Ce\
    rtificate.RowMoves326337.m631 v14853/EN.Certificate.RowMoves326337.m654;v13528/EN.Certificate.\
    RowMoves326337.m632 v14863/EN.Certificate.RowMoves326337.m655;v13540/EN.Certificate.RowMoves32\
    6337.m632 v14877/EN.Certificate.RowMoves326337.m655;v14701/EN.Certificate.RowMoves326337.m633 \
    v15187/EN.Certificate.RowMoves326337.m663;v14786/EN.Certificate.RowMoves326337.m633 v15254/EN.\
    Certificate.RowMoves326337.m663;v14733/EN.Certificate.RowMoves326337.m633 v15187/EN.Certificat\
    e.RowMoves326337.m664;v14800/EN.Certificate.RowMoves326337.m633 v15236/EN.Certificate.RowMoves\
    326337.m665;v14757/EN.Certificate.RowMoves326337.m634 v15230/EN.Certificate.RowMoves326337.m66\
    3;v14825/EN.Certificate.RowMoves326337.m633 v15236/EN.Certificate.RowMoves326337.m666;v14811/E\
    N.Certificate.RowMoves326337.m633 v15230/EN.Certificate.RowMoves326337.m664;v14620/EN.Certific\
    ate.RowMoves326337.m635 v15012/EN.Certificate.RowMoves326337.m668;v14636/EN.Certificate.RowMov\
    es326337.m641 v15123/EN.Certificate.RowMoves326337.m669;v14617/EN.Certificate.RowMoves326337.m\
    641 v15011/EN.Certificate.RowMoves326337.m669;v14624/EN.Certificate.RowMoves326337.m639 v15042\
    /EN.Certificate.RowMoves326337.m669;v14631/EN.Certificate.RowMoves326337.m638 v14951/EN.Certif\
    icate.RowMoves326337.m668;v14640/EN.Certificate.RowMoves326337.m643 v15098/EN.Certificate.RowM\
    oves326337.m668;v14647/EN.Certificate.RowMoves326337.m637 v15117/EN.Certificate.RowMoves326337\
    .m668;v14932/EN.Certificate.RowMoves326337.m644 v15349/EN.Certificate.RowMoves326337.m677;v151\
    07/EN.Certificate.RowMoves326337.m644 v15416/EN.Certificate.RowMoves326337.m677;v15062/EN.Cert\
    ificate.RowMoves326337.m644 v15349/EN.Certificate.RowMoves326337.m678;v15038/EN.Certificate.Ro\
    wMoves326337.m644 v15398/EN.Certificate.RowMoves326337.m679;v14993/EN.Certificate.RowMoves3263\
    37.m644 v15392/EN.Certificate.RowMoves326337.m677;v14945/EN.Certificate.RowMoves326337.m645 v1\
    5286/EN.Certificate.RowMoves326337.m677;v15112/EN.Certificate.RowMoves326337.m645 v15398/EN.Ce\
    rtificate.RowMoves326337.m680;v15092/EN.Certificate.RowMoves326337.m645 v15392/EN.Certificate.\
    RowMoves326337.m678;v02892/EN.Certificate.RowMoves326337.m33;v03065/EN.Certificate.RowMoves326\
    337.m33;v03006/EN.Certificate.RowMoves326337.m34;v02989/EN.Certificate.RowMoves326337.m33"

/-- The block column at an offset from column 000 in row 078. -/
noncomputable def Row078From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 078 from column 000. -/
def Row078From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 78) (Row078From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row078From000Witnesses[j.val]?.getD []) (Row078From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 078 from column 000. -/
abbrev Row078From000Claim (j : Fin 116) : Prop := Row078From000Test j = true

theorem Row078From000Tail : ∀ j : Fin 38, Row078From000Claim (indexAfter (n := 116) 78 j) := by
  exact RowCheck326337.sound (fun j : Fin 38 => Row078From000Test (indexAfter (n := 116) 78 j))
    (by checked_rfl)

theorem Row078From000Check : ∀ j : Fin 116, 78 ≤ j.val + 0 → Row078From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 78) Row078From000Tail j hupper


theorem Row078From000OK (j : Fin 116) (hupper : 78 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 78).val] = some F ∧
      decodeFlag root block.flags[(Row078From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row078From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row078From000Check j hupper)



/-- The pattern keys and flag relabelings for row 079 starting at column 000. -/
noncomputable def Row079From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11432 v14\
      252;v11406 v14220;v11325 v14188;v11372 v14141;v11453 v14280;v13614 v14796;v13561 v14845;\
      v13514 v14747;v13515 v14834;v13594 v14838;v13595 v14852;v14708 v15180;v14793 v15248;v147\
      40 v15180;v14836 v15222;v14750 v15223;v14857 v15222;v14843 v15223;v14620 v14998;v14642 v\
      15097;v14628 v14983;v14631 v15028;v14624 v14937;v14646 v15085;v14647 v15090;v14925 v1534\
      2;v15081 v15410;v15055 v15342;v15031 v15384;v14986 v15385;v14938 v15280;v15093 v15384;v1\
      5086 v15385;v02871;v03044;v02964;v02968"

/-- The serialization and relabeling witnesses for row 079 from column 000. -/
noncomputable def Row079From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11432/EN.Certi\
    ficate.RowMoves326337.m629 v14252/EN.Certificate.RowMoves326337.m651;v11406/EN.Certificate.Row\
    Moves326337.m629 v14220/EN.Certificate.RowMoves326337.m651;v11325/EN.Certificate.RowMoves32633\
    7.m629 v14188/EN.Certificate.RowMoves326337.m651;v11372/EN.Certificate.RowMoves326337.m630 v14\
    141/EN.Certificate.RowMoves326337.m652;v11453/EN.Certificate.RowMoves326337.m629 v14280/EN.Cer\
    tificate.RowMoves326337.m651;v13614/EN.Certificate.RowMoves326337.m631 v14796/EN.Certificate.R\
    owMoves326337.m654;v13561/EN.Certificate.RowMoves326337.m632 v14845/EN.Certificate.RowMoves326\
    337.m655;v13514/EN.Certificate.RowMoves326337.m632 v14747/EN.Certificate.RowMoves326337.m654;v\
    13515/EN.Certificate.RowMoves326337.m631 v14834/EN.Certificate.RowMoves326337.m655;v13594/EN.C\
    ertificate.RowMoves326337.m632 v14838/EN.Certificate.RowMoves326337.m655;v13595/EN.Certificate\
    .RowMoves326337.m631 v14852/EN.Certificate.RowMoves326337.m655;v14708/EN.Certificate.RowMoves3\
    26337.m633 v15180/EN.Certificate.RowMoves326337.m663;v14793/EN.Certificate.RowMoves326337.m63\
    3 v15248/EN.Certificate.RowMoves326337.m663;v14740/EN.Certificate.RowMoves326337.m633 v15180/E\
    N.Certificate.RowMoves326337.m664;v14836/EN.Certificate.RowMoves326337.m634 v15222/EN.Certific\
    ate.RowMoves326337.m665;v14750/EN.Certificate.RowMoves326337.m634 v15223/EN.Certificate.RowMov\
    es326337.m663;v14857/EN.Certificate.RowMoves326337.m633 v15222/EN.Certificate.RowMoves326337.m\
    666;v14843/EN.Certificate.RowMoves326337.m633 v15223/EN.Certificate.RowMoves326337.m664;v14620\
    /EN.Certificate.RowMoves326337.m636 v14998/EN.Certificate.RowMoves326337.m668;v14642/EN.Certif\
    icate.RowMoves326337.m635 v15097/EN.Certificate.RowMoves326337.m669;v14628/EN.Certificate.RowM\
    oves326337.m643 v14983/EN.Certificate.RowMoves326337.m669;v14631/EN.Certificate.RowMoves326337\
    .m637 v15028/EN.Certificate.RowMoves326337.m669;v14624/EN.Certificate.RowMoves326337.m640 v149\
    37/EN.Certificate.RowMoves326337.m668;v14646/EN.Certificate.RowMoves326337.m642 v15085/EN.Cert\
    ificate.RowMoves326337.m669;v14647/EN.Certificate.RowMoves326337.m638 v15090/EN.Certificate.Ro\
    wMoves326337.m669;v14925/EN.Certificate.RowMoves326337.m644 v15342/EN.Certificate.RowMoves3263\
    37.m677;v15081/EN.Certificate.RowMoves326337.m644 v15410/EN.Certificate.RowMoves326337.m677;v1\
    5055/EN.Certificate.RowMoves326337.m644 v15342/EN.Certificate.RowMoves326337.m678;v15031/EN.Ce\
    rtificate.RowMoves326337.m644 v15384/EN.Certificate.RowMoves326337.m679;v14986/EN.Certificate.\
    RowMoves326337.m644 v15385/EN.Certificate.RowMoves326337.m677;v14938/EN.Certificate.RowMoves32\
    6337.m645 v15280/EN.Certificate.RowMoves326337.m679;v15093/EN.Certificate.RowMoves326337.m644 \
    v15384/EN.Certificate.RowMoves326337.m680;v15086/EN.Certificate.RowMoves326337.m645 v15385/EN.\
    Certificate.RowMoves326337.m678;v02871/EN.Certificate.RowMoves326337.m33;v03044/EN.Certificate\
    .RowMoves326337.m33;v02964/EN.Certificate.RowMoves326337.m34;v02968/EN.Certificate.RowMoves326\
    337.m33"

/-- The block column at an offset from column 000 in row 079. -/
noncomputable def Row079From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 079 from column 000. -/
def Row079From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 79) (Row079From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row079From000Witnesses[j.val]?.getD []) (Row079From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 079 from column 000. -/
abbrev Row079From000Claim (j : Fin 116) : Prop := Row079From000Test j = true

theorem Row079From000Tail : ∀ j : Fin 37, Row079From000Claim (indexAfter (n := 116) 79 j) := by
  exact RowCheck326337.sound (fun j : Fin 37 => Row079From000Test (indexAfter (n := 116) 79 j))
    (by checked_rfl)

theorem Row079From000Check : ∀ j : Fin 116, 79 ≤ j.val + 0 → Row079From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 79) Row079From000Tail j hupper


theorem Row079From000OK (j : Fin 116) (hupper : 79 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 79).val] = some F ∧
      decodeFlag root block.flags[(Row079From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row079From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row079From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows072From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows080From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 080 starting at column 000. -/
noncomputable def Row080From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11399 v14213;\
    v11318 v14181;v11358 v14127;v11419 v14239;v13507 v14729;v13467 v14775;v13460 v14722;v13481 v14\
    736;v13474 v14761;v13493 v14768;v14707 v15149;v14800 v15236;v14751 v15173;v14831 v15200;v1473\
    9 v15206;v14849 v15212;v14842 v15217;v14612 v14964;v14617 v15011;v14601 v14957;v14607 v14969;v\
    14611 v14902;v14616 v14997;v14629 v15004;v14911 v15311;v15038 v15398;v15024 v15335;v15019 v153\
    62;v14972 v15368;v14910 v15274;v15037 v15374;v15030 v15379;v02850;v03006;v02930;v02949"

/-- The serialization and relabeling witnesses for row 080 from column 000. -/
noncomputable def Row080From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11399/EN.Cert\
    ificate.RowMoves326337.m629 v14213/EN.Certificate.RowMoves326337.m651;v11318/EN.Certificate.Ro\
    wMoves326337.m629 v14181/EN.Certificate.RowMoves326337.m651;v11358/EN.Certificate.RowMoves3263\
    37.m630 v14127/EN.Certificate.RowMoves326337.m652;v11419/EN.Certificate.RowMoves326337.m630 v1\
    4239/EN.Certificate.RowMoves326337.m652;v13507/EN.Certificate.RowMoves326337.m632 v14729/EN.Ce\
    rtificate.RowMoves326337.m654;v13467/EN.Certificate.RowMoves326337.m632 v14775/EN.Certificate.\
    RowMoves326337.m654;v13460/EN.Certificate.RowMoves326337.m632 v14722/EN.Certificate.RowMoves32\
    6337.m654;v13481/EN.Certificate.RowMoves326337.m632 v14736/EN.Certificate.RowMoves326337.m654;\
    v13474/EN.Certificate.RowMoves326337.m632 v14761/EN.Certificate.RowMoves326337.m654;v13493/EN.\
    Certificate.RowMoves326337.m632 v14768/EN.Certificate.RowMoves326337.m654;v14707/EN.Certificat\
    e.RowMoves326337.m634 v15149/EN.Certificate.RowMoves326337.m663;v14800/EN.Certificate.RowMoves\
    326337.m633 v15236/EN.Certificate.RowMoves326337.m665;v14751/EN.Certificate.RowMoves326337.m63\
    3 v15173/EN.Certificate.RowMoves326337.m664;v14831/EN.Certificate.RowMoves326337.m634 v15200/E\
    N.Certificate.RowMoves326337.m665;v14739/EN.Certificate.RowMoves326337.m634 v15206/EN.Certific\
    ate.RowMoves326337.m665;v14849/EN.Certificate.RowMoves326337.m634 v15212/EN.Certificate.RowMov\
    es326337.m665;v14842/EN.Certificate.RowMoves326337.m634 v15217/EN.Certificate.RowMoves326337.m\
    665;v14612/EN.Certificate.RowMoves326337.m641 v14964/EN.Certificate.RowMoves326337.m669;v14617\
    /EN.Certificate.RowMoves326337.m641 v15011/EN.Certificate.RowMoves326337.m669;v14601/EN.Certif\
    icate.RowMoves326337.m643 v14957/EN.Certificate.RowMoves326337.m669;v14607/EN.Certificate.RowM\
    oves326337.m641 v14969/EN.Certificate.RowMoves326337.m669;v14611/EN.Certificate.RowMoves326337\
    .m643 v14902/EN.Certificate.RowMoves326337.m668;v14616/EN.Certificate.RowMoves326337.m643 v149\
    97/EN.Certificate.RowMoves326337.m669;v14629/EN.Certificate.RowMoves326337.m641 v15004/EN.Cert\
    ificate.RowMoves326337.m669;v14911/EN.Certificate.RowMoves326337.m644 v15311/EN.Certificate.Ro\
    wMoves326337.m677;v15038/EN.Certificate.RowMoves326337.m644 v15398/EN.Certificate.RowMoves3263\
    37.m679;v15024/EN.Certificate.RowMoves326337.m645 v15335/EN.Certificate.RowMoves326337.m678;v1\
    5019/EN.Certificate.RowMoves326337.m645 v15362/EN.Certificate.RowMoves326337.m679;v14972/EN.Ce\
    rtificate.RowMoves326337.m644 v15368/EN.Certificate.RowMoves326337.m679;v14910/EN.Certificate.\
    RowMoves326337.m645 v15274/EN.Certificate.RowMoves326337.m679;v15037/EN.Certificate.RowMoves32\
    6337.m645 v15374/EN.Certificate.RowMoves326337.m679;v15030/EN.Certificate.RowMoves326337.m645 \
    v15379/EN.Certificate.RowMoves326337.m679;v02850/EN.Certificate.RowMoves326337.m33;v03006/EN.C\
    ertificate.RowMoves326337.m34;v02930/EN.Certificate.RowMoves326337.m34;v02949/EN.Certificate.R\
    owMoves326337.m34"

/-- The block column at an offset from column 000 in row 080. -/
noncomputable def Row080From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 080 from column 000. -/
def Row080From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 80) (Row080From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row080From000Witnesses[j.val]?.getD []) (Row080From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 080 from column 000. -/
abbrev Row080From000Claim (j : Fin 116) : Prop := Row080From000Test j = true

theorem Row080From000Tail : ∀ j : Fin 36, Row080From000Claim (indexAfter (n := 116) 80 j) := by
  exact RowCheck326337.sound (fun j : Fin 36 => Row080From000Test (indexAfter (n := 116) 80 j))
    (by checked_rfl)

theorem Row080From000Check : ∀ j : Fin 116, 80 ≤ j.val + 0 → Row080From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 80) Row080From000Tail j hupper


theorem Row080From000OK (j : Fin 116) (hupper : 80 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 80).val] = some F ∧
      decodeFlag root block.flags[(Row080From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row080From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row080From000Check j hupper)



/-- The pattern keys and flag relabelings for row 081 starting at column 000. -/
noncomputable def Row081From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11305 v\
      14175;v11312 v14120;v11338 v14207;v13501 v14789;v13487 v14853;v13481 v14736;v13461 v1482\
      8;v13494 v14839;v13475 v14846;v14693 v15142;v14757 v15230;v14744 v15166;v14739 v15206;v1\
      4725 v15201;v14771 v15217;v14764 v15213;v14608 v14970;v14624 v15042;v14607 v14969;v1460\
      2 v15018;v14613 v14909;v14630 v15029;v14619 v15036;v14897 v15304;v14993 v15392;v14979 v1\
      5328;v14972 v15368;v14960 v15363;v14903 v15275;v15007 v15379;v15000 v15375;v02829;v02989\
      \x3bv02949;v02934"

/-- The serialization and relabeling witnesses for row 081 from column 000. -/
noncomputable def Row081From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11305/E\
      N.Certificate.RowMoves326337.m629 v14175/EN.Certificate.RowMoves326337.m651;v11312/EN.Ce\
      rtificate.RowMoves326337.m630 v14120/EN.Certificate.RowMoves326337.m652;v11338/EN.Certif\
      icate.RowMoves326337.m630 v14207/EN.Certificate.RowMoves326337.m652;v13501/EN.Certificat\
      e.RowMoves326337.m631 v14789/EN.Certificate.RowMoves326337.m654;v13487/EN.Certificate.Ro\
      wMoves326337.m631 v14853/EN.Certificate.RowMoves326337.m654;v13481/EN.Certificate.RowMov\
      es326337.m632 v14736/EN.Certificate.RowMoves326337.m654;v13461/EN.Certificate.RowMoves32\
      6337.m631 v14828/EN.Certificate.RowMoves326337.m654;v13494/EN.Certificate.RowMoves326337\
      .m631 v14839/EN.Certificate.RowMoves326337.m654;v13475/EN.Certificate.RowMoves326337.m63\
      1 v14846/EN.Certificate.RowMoves326337.m654;v14693/EN.Certificate.RowMoves326337.m634 v1\
      5142/EN.Certificate.RowMoves326337.m663;v14757/EN.Certificate.RowMoves326337.m634 v15230\
      /EN.Certificate.RowMoves326337.m663;v14744/EN.Certificate.RowMoves326337.m634 v15166/EN.\
      Certificate.RowMoves326337.m664;v14739/EN.Certificate.RowMoves326337.m634 v15206/EN.Cert\
      ificate.RowMoves326337.m665;v14725/EN.Certificate.RowMoves326337.m634 v15201/EN.Certific\
      ate.RowMoves326337.m663;v14771/EN.Certificate.RowMoves326337.m634 v15217/EN.Certificate.\
      RowMoves326337.m666;v14764/EN.Certificate.RowMoves326337.m634 v15213/EN.Certificate.RowM\
      oves326337.m663;v14608/EN.Certificate.RowMoves326337.m637 v14970/EN.Certificate.RowMoves\
      326337.m668;v14624/EN.Certificate.RowMoves326337.m639 v15042/EN.Certificate.RowMoves3263\
      37.m669;v14607/EN.Certificate.RowMoves326337.m641 v14969/EN.Certificate.RowMoves326337.m\
      669;v14602/EN.Certificate.RowMoves326337.m639 v15018/EN.Certificate.RowMoves326337.m669;\
      v14613/EN.Certificate.RowMoves326337.m637 v14909/EN.Certificate.RowMoves326337.m668;v146\
      30/EN.Certificate.RowMoves326337.m639 v15029/EN.Certificate.RowMoves326337.m668;v14619/E\
      N.Certificate.RowMoves326337.m637 v15036/EN.Certificate.RowMoves326337.m668;v14897/EN.Ce\
      rtificate.RowMoves326337.m644 v15304/EN.Certificate.RowMoves326337.m677;v14993/EN.Certif\
      icate.RowMoves326337.m644 v15392/EN.Certificate.RowMoves326337.m677;v14979/EN.Certificat\
      e.RowMoves326337.m644 v15328/EN.Certificate.RowMoves326337.m678;v14972/EN.Certificate.Ro\
      wMoves326337.m644 v15368/EN.Certificate.RowMoves326337.m679;v14960/EN.Certificate.RowMov\
      es326337.m644 v15363/EN.Certificate.RowMoves326337.m677;v14903/EN.Certificate.RowMoves32\
      6337.m645 v15275/EN.Certificate.RowMoves326337.m677;v15007/EN.Certificate.RowMoves326337\
      .m644 v15379/EN.Certificate.RowMoves326337.m680;v15000/EN.Certificate.RowMoves326337.m64\
      4 v15375/EN.Certificate.RowMoves326337.m677;v02829/EN.Certificate.RowMoves326337.m33;v02\
      989/EN.Certificate.RowMoves326337.m33;v02949/EN.Certificate.RowMoves326337.m34;v02934/EN\
      .Certificate.RowMoves326337.m33"

/-- The block column at an offset from column 000 in row 081. -/
noncomputable def Row081From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 081 from column 000. -/
def Row081From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 81) (Row081From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row081From000Witnesses[j.val]?.getD []) (Row081From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 081 from column 000. -/
abbrev Row081From000Claim (j : Fin 116) : Prop := Row081From000Test j = true

theorem Row081From000Tail : ∀ j : Fin 35, Row081From000Claim (indexAfter (n := 116) 81 j) := by
  exact RowCheck326337.sound (fun j : Fin 35 => Row081From000Test (indexAfter (n := 116) 81 j))
    (by checked_rfl)

theorem Row081From000Check : ∀ j : Fin 116, 81 ≤ j.val + 0 → Row081From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 81) Row081From000Tail j hupper


theorem Row081From000OK (j : Fin 116) (hupper : 81 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 81).val] = some F ∧
      decodeFlag root block.flags[(Row081From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row081From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row081From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows080From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows080From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 082 starting at column 000. -/
noncomputable def Row082From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11351 v1411\
    3;v11393 v14169;v13608 v14697;v13547 v14714;v13500 v14690;v13508 v14704;v13580 v14710;v13588 v\
    14715;v14700 v15135;v14804 v15193;v14758 v15160;v14792 v15141;v14732 v15148;v14817 v15165;v148\
    10 v15172;v14612 v14901;v14628 v14950;v14606 v14894;v14611 v14908;v14607 v14889;v14623 v14936;\
    v14629 v14943;v14904 v15297;v15006 v15355;v14978 v15322;v14971 v15303;v14965 v15310;v14896 v15\
    267;v14992 v15327;v14985 v15334;v02810;v02909;v02825;v02846"

/-- The serialization and relabeling witnesses for row 082 from column 000. -/
noncomputable def Row082From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11351/EN.Ce\
    rtificate.RowMoves326337.m629 v14113/EN.Certificate.RowMoves326337.m651;v11393/EN.Certificate.\
    RowMoves326337.m629 v14169/EN.Certificate.RowMoves326337.m651;v13608/EN.Certificate.RowMoves32\
    6337.m632 v14697/EN.Certificate.RowMoves326337.m654;v13547/EN.Certificate.RowMoves326337.m632 \
    v14714/EN.Certificate.RowMoves326337.m655;v13500/EN.Certificate.RowMoves326337.m632 v14690/EN.\
    Certificate.RowMoves326337.m654;v13508/EN.Certificate.RowMoves326337.m631 v14704/EN.Certificat\
    e.RowMoves326337.m654;v13580/EN.Certificate.RowMoves326337.m632 v14710/EN.Certificate.RowMoves\
    326337.m655;v13588/EN.Certificate.RowMoves326337.m631 v14715/EN.Certificate.RowMoves326337.m65\
    4;v14700/EN.Certificate.RowMoves326337.m634 v15135/EN.Certificate.RowMoves326337.m665;v14804/E\
    N.Certificate.RowMoves326337.m634 v15193/EN.Certificate.RowMoves326337.m665;v14758/EN.Certific\
    ate.RowMoves326337.m633 v15160/EN.Certificate.RowMoves326337.m665;v14792/EN.Certificate.RowMov\
    es326337.m634 v15141/EN.Certificate.RowMoves326337.m665;v14732/EN.Certificate.RowMoves326337.m\
    634 v15148/EN.Certificate.RowMoves326337.m665;v14817/EN.Certificate.RowMoves326337.m634 v15165\
    /EN.Certificate.RowMoves326337.m665;v14810/EN.Certificate.RowMoves326337.m634 v15172/EN.Certif\
    icate.RowMoves326337.m665;v14612/EN.Certificate.RowMoves326337.m642 v14901/EN.Certificate.RowM\
    oves326337.m669;v14628/EN.Certificate.RowMoves326337.m681 v14950/EN.Certificate.RowMoves326337\
    .m669;v14606/EN.Certificate.RowMoves326337.m643 v14894/EN.Certificate.RowMoves326337.m669;v146\
    11/EN.Certificate.RowMoves326337.m681 v14908/EN.Certificate.RowMoves326337.m669;v14607/EN.Cert\
    ificate.RowMoves326337.m642 v14889/EN.Certificate.RowMoves326337.m669;v14623/EN.Certificate.Ro\
    wMoves326337.m681 v14936/EN.Certificate.RowMoves326337.m669;v14629/EN.Certificate.RowMoves3263\
    37.m642 v14943/EN.Certificate.RowMoves326337.m669;v14904/EN.Certificate.RowMoves326337.m644 v1\
    5297/EN.Certificate.RowMoves326337.m679;v15006/EN.Certificate.RowMoves326337.m645 v15355/EN.Ce\
    rtificate.RowMoves326337.m679;v14978/EN.Certificate.RowMoves326337.m645 v15322/EN.Certificate.\
    RowMoves326337.m679;v14971/EN.Certificate.RowMoves326337.m645 v15303/EN.Certificate.RowMoves32\
    6337.m679;v14965/EN.Certificate.RowMoves326337.m645 v15310/EN.Certificate.RowMoves326337.m679;\
    v14896/EN.Certificate.RowMoves326337.m645 v15267/EN.Certificate.RowMoves326337.m679;v14992/EN.\
    Certificate.RowMoves326337.m645 v15327/EN.Certificate.RowMoves326337.m679;v14985/EN.Certificat\
    e.RowMoves326337.m645 v15334/EN.Certificate.RowMoves326337.m679;v02810/EN.Certificate.RowMoves\
    326337.m34;v02909/EN.Certificate.RowMoves326337.m34;v02825/EN.Certificate.RowMoves326337.m34;v\
    02846/EN.Certificate.RowMoves326337.m34"

/-- The block column at an offset from column 000 in row 082. -/
noncomputable def Row082From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 082 from column 000. -/
def Row082From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 82) (Row082From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row082From000Witnesses[j.val]?.getD []) (Row082From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 082 from column 000. -/
abbrev Row082From000Claim (j : Fin 116) : Prop := Row082From000Test j = true

theorem Row082From000Tail : ∀ j : Fin 34, Row082From000Claim (indexAfter (n := 116) 82 j) := by
  exact RowCheck326337.sound (fun j : Fin 34 => Row082From000Test (indexAfter (n := 116) 82 j))
    (by checked_rfl)

theorem Row082From000Check : ∀ j : Fin 116, 82 ≤ j.val + 0 → Row082From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 82) Row082From000Tail j hupper


theorem Row082From000OK (j : Fin 116) (hupper : 82 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 82).val] = some F ∧
      decodeFlag root block.flags[(Row082From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row082From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row082From000Check j hupper)



/-- The pattern keys and flag relabelings for row 083 starting at column 000. -/
noncomputable def Row083From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v1147\
      9 v14325;v13548 v14802;v13535 v14813;v13486 v14754;v13468 v14795;v13541 v14806;v13529 v1\
      4820;v14719 v15194;v14818 v15258;v14772 v15194;v14856 v15229;v14778 v15237;v14879 v15229\
      \x3bv14868 v15237;v14632 v15005;v14646 v15116;v14623 v14990;v14618 v15035;v14630 v14944;\
      v14645 v15091;v14641 v15111;v14953 v15356;v15119 v15420;v15067 v15356;v15043 v15391;v150\
      14 v15399;v14952 v15285;v15118 v15391;v15099 v15399;v02913;v03080;v02985;v03010"

/-- The serialization and relabeling witnesses for row 083 from column 000. -/
noncomputable def Row083From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11479/EN.C\
    ertificate.RowMoves326337.m629 v14325/EN.Certificate.RowMoves326337.m651;v13548/EN.Certificate\
    .RowMoves326337.m631 v14802/EN.Certificate.RowMoves326337.m655;v13535/EN.Certificate.RowMoves3\
    26337.m632 v14813/EN.Certificate.RowMoves326337.m655;v13486/EN.Certificate.RowMoves326337.m63\
    2 v14754/EN.Certificate.RowMoves326337.m654;v13468/EN.Certificate.RowMoves326337.m631 v14795/E\
    N.Certificate.RowMoves326337.m655;v13541/EN.Certificate.RowMoves326337.m631 v14806/EN.Certific\
    ate.RowMoves326337.m655;v13529/EN.Certificate.RowMoves326337.m631 v14820/EN.Certificate.RowMov\
    es326337.m655;v14719/EN.Certificate.RowMoves326337.m633 v15194/EN.Certificate.RowMoves326337.m\
    663;v14818/EN.Certificate.RowMoves326337.m633 v15258/EN.Certificate.RowMoves326337.m665;v14772\
    /EN.Certificate.RowMoves326337.m633 v15194/EN.Certificate.RowMoves326337.m664;v14856/EN.Certif\
    icate.RowMoves326337.m634 v15229/EN.Certificate.RowMoves326337.m665;v14778/EN.Certificate.RowM\
    oves326337.m634 v15237/EN.Certificate.RowMoves326337.m663;v14879/EN.Certificate.RowMoves326337\
    .m634 v15229/EN.Certificate.RowMoves326337.m666;v14868/EN.Certificate.RowMoves326337.m633 v152\
    37/EN.Certificate.RowMoves326337.m664;v14632/EN.Certificate.RowMoves326337.m635 v15005/EN.Cert\
    ificate.RowMoves326337.m668;v14646/EN.Certificate.RowMoves326337.m641 v15116/EN.Certificate.Ro\
    wMoves326337.m669;v14623/EN.Certificate.RowMoves326337.m643 v14990/EN.Certificate.RowMoves3263\
    37.m669;v14618/EN.Certificate.RowMoves326337.m639 v15035/EN.Certificate.RowMoves326337.m669;v1\
    4630/EN.Certificate.RowMoves326337.m640 v14944/EN.Certificate.RowMoves326337.m668;v14645/EN.Ce\
    rtificate.RowMoves326337.m643 v15091/EN.Certificate.RowMoves326337.m668;v14641/EN.Certificate.\
    RowMoves326337.m639 v15111/EN.Certificate.RowMoves326337.m669;v14953/EN.Certificate.RowMoves32\
    6337.m644 v15356/EN.Certificate.RowMoves326337.m677;v15119/EN.Certificate.RowMoves326337.m644 \
    v15420/EN.Certificate.RowMoves326337.m679;v15067/EN.Certificate.RowMoves326337.m645 v15356/EN.\
    Certificate.RowMoves326337.m678;v15043/EN.Certificate.RowMoves326337.m645 v15391/EN.Certificat\
    e.RowMoves326337.m679;v15014/EN.Certificate.RowMoves326337.m644 v15399/EN.Certificate.RowMoves\
    326337.m677;v14952/EN.Certificate.RowMoves326337.m645 v15285/EN.Certificate.RowMoves326337.m67\
    9;v15118/EN.Certificate.RowMoves326337.m645 v15391/EN.Certificate.RowMoves326337.m680;v15099/E\
    N.Certificate.RowMoves326337.m645 v15399/EN.Certificate.RowMoves326337.m678;v02913/EN.Certific\
    ate.RowMoves326337.m33;v03080/EN.Certificate.RowMoves326337.m34;v02985/EN.Certificate.RowMoves\
    326337.m34;v03010/EN.Certificate.RowMoves326337.m33"

/-- The block column at an offset from column 000 in row 083. -/
noncomputable def Row083From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 083 from column 000. -/
def Row083From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 83) (Row083From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row083From000Witnesses[j.val]?.getD []) (Row083From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 083 from column 000. -/
abbrev Row083From000Claim (j : Fin 116) : Prop := Row083From000Test j = true

theorem Row083From000Tail : ∀ j : Fin 33, Row083From000Claim (indexAfter (n := 116) 83 j) := by
  exact RowCheck326337.sound (fun j : Fin 33 => Row083From000Test (indexAfter (n := 116) 83 j))
    (by checked_rfl)

theorem Row083From000Check : ∀ j : Fin 116, 83 ≤ j.val + 0 → Row083From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 83) Row083From000Tail j hupper


theorem Row083From000OK (j : Fin 116) (hupper : 83 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 83).val] = some F ∧
      decodeFlag root block.flags[(Row083From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row083From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row083From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows080From000
end
end
end

/- ENReplay.Batches.GluingBlock327.B0007 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows080From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 084 starting at column 000. -/
noncomputable def Row084From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07863 v12\
    986;v07777 v12942;v07745 v12856;v07837 v12967;v07818 v12902;v07857 v12992;v11247 v14870;v1111\
    2 v14821;v11253 v14845;v11160 v14775;v11220 v14863;v11167 v14714;v11227 v14767;v10685 v13770;v\
    10601 v13777;v10454 v13643;v10636 v13730;v10664 v13676;v10510 v13695;v10692 v13789;v14040 v151\
    03;v13928 v15110;v14047 v15034;v13883 v15058;v13994 v15077;v14033 v14928;v13890 v14942;v14001 \
    v15003;v02718;v02739;v02587;v02642"

/-- The serialization and relabeling witnesses for row 084 from column 000. -/
noncomputable def Row084From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07863/EN.\
    Certificate.RowMoves326337.m682 v12986/EN.Certificate.RowMoves326337.m689;v07777/EN.Certificat\
    e.RowMoves326337.m682 v12942/EN.Certificate.RowMoves326337.m689;v07745/EN.Certificate.RowMoves\
    326337.m682 v12856/EN.Certificate.RowMoves326337.m689;v07837/EN.Certificate.RowMoves326337.m68\
    2 v12967/EN.Certificate.RowMoves326337.m689;v07818/EN.Certificate.RowMoves326337.m683 v12902/E\
    N.Certificate.RowMoves326337.m690;v07857/EN.Certificate.RowMoves326337.m683 v12992/EN.Certific\
    ate.RowMoves326337.m690;v11247/EN.Certificate.RowMoves326337.m684 v14870/EN.Certificate.RowMov\
    es326337.m692;v11112/EN.Certificate.RowMoves326337.m684 v14821/EN.Certificate.RowMoves326337.m\
    691;v11253/EN.Certificate.RowMoves326337.m684 v14845/EN.Certificate.RowMoves326337.m692;v11160\
    /EN.Certificate.RowMoves326337.m684 v14775/EN.Certificate.RowMoves326337.m691;v11220/EN.Certif\
    icate.RowMoves326337.m684 v14863/EN.Certificate.RowMoves326337.m692;v11167/EN.Certificate.RowM\
    oves326337.m685 v14714/EN.Certificate.RowMoves326337.m692;v11227/EN.Certificate.RowMoves326337\
    .m685 v14767/EN.Certificate.RowMoves326337.m692;v10685/EN.Certificate.RowMoves326337.m686 v137\
    70/EN.Certificate.RowMoves326337.m693;v10601/EN.Certificate.RowMoves326337.m686 v13777/EN.Cert\
    ificate.RowMoves326337.m693;v10454/EN.Certificate.RowMoves326337.m686 v13643/EN.Certificate.Ro\
    wMoves326337.m693;v10636/EN.Certificate.RowMoves326337.m686 v13730/EN.Certificate.RowMoves3263\
    37.m693;v10664/EN.Certificate.RowMoves326337.m686 v13676/EN.Certificate.RowMoves326337.m693;v1\
    0510/EN.Certificate.RowMoves326337.m686 v13695/EN.Certificate.RowMoves326337.m694;v10692/EN.Ce\
    rtificate.RowMoves326337.m686 v13789/EN.Certificate.RowMoves326337.m693;v14040/EN.Certificate.\
    RowMoves326337.m687 v15103/EN.Certificate.RowMoves326337.m695;v13928/EN.Certificate.RowMoves32\
    6337.m687 v15110/EN.Certificate.RowMoves326337.m695;v14047/EN.Certificate.RowMoves326337.m687 \
    v15034/EN.Certificate.RowMoves326337.m695;v13883/EN.Certificate.RowMoves326337.m687 v15058/EN.\
    Certificate.RowMoves326337.m695;v13994/EN.Certificate.RowMoves326337.m687 v15077/EN.Certificat\
    e.RowMoves326337.m695;v14033/EN.Certificate.RowMoves326337.m687 v14928/EN.Certificate.RowMoves\
    326337.m695;v13890/EN.Certificate.RowMoves326337.m688 v14942/EN.Certificate.RowMoves326337.m69\
    6;v14001/EN.Certificate.RowMoves326337.m688 v15003/EN.Certificate.RowMoves326337.m696;v02718/E\
    N.Certificate.RowMoves326337.m35;v02739/EN.Certificate.RowMoves326337.m35;v02587/EN.Certificat\
    e.RowMoves326337.m35;v02642/EN.Certificate.RowMoves326337.m35"

/-- The block column at an offset from column 000 in row 084. -/
noncomputable def Row084From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 084 from column 000. -/
def Row084From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 84) (Row084From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row084From000Witnesses[j.val]?.getD []) (Row084From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 084 from column 000. -/
abbrev Row084From000Claim (j : Fin 116) : Prop := Row084From000Test j = true

theorem Row084From000Tail : ∀ j : Fin 32, Row084From000Claim (indexAfter (n := 116) 84 j) := by
  exact RowCheck326337.sound (fun j : Fin 32 => Row084From000Test (indexAfter (n := 116) 84 j))
    (by checked_rfl)

theorem Row084From000Check : ∀ j : Fin 116, 84 ≤ j.val + 0 → Row084From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 84) Row084From000Tail j hupper


theorem Row084From000OK (j : Fin 116) (hupper : 84 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 84).val] = some F ∧
      decodeFlag root block.flags[(Row084From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row084From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row084From000Check j hupper)



/-- The pattern keys and flag relabelings for row 085 starting at column 000. -/
noncomputable def Row085From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07751 v1\
    2930;v07719 v12844;v07764 v12936;v07758 v12888;v07771 v12948;v11112 v14821;v11079 v14782;v1111\
    2 v14796;v11086 v14729;v11099 v14807;v11086 v14697;v11099 v14753;v10601 v13777;v10580 v13770;v\
    10433 v13643;v10587 v13742;v10594 v13695;v10489 v13676;v10608 v13782;v13928 v15110;v13897 v151\
    03;v13928 v15034;v13841 v15058;v13909 v15089;v13922 v14942;v13841 v14928;v13909 v14989;v02739;\
    v02718;v02587;v02676"

/-- The serialization and relabeling witnesses for row 085 from column 000. -/
noncomputable def Row085From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07751/EN\
    .Certificate.RowMoves326337.m682 v12930/EN.Certificate.RowMoves326337.m689;v07719/EN.Certifica\
    te.RowMoves326337.m682 v12844/EN.Certificate.RowMoves326337.m689;v07764/EN.Certificate.RowMove\
    s326337.m682 v12936/EN.Certificate.RowMoves326337.m689;v07758/EN.Certificate.RowMoves326337.m6\
    83 v12888/EN.Certificate.RowMoves326337.m690;v07771/EN.Certificate.RowMoves326337.m683 v12948/\
    EN.Certificate.RowMoves326337.m690;v11112/EN.Certificate.RowMoves326337.m684 v14821/EN.Certifi\
    cate.RowMoves326337.m691;v11079/EN.Certificate.RowMoves326337.m684 v14782/EN.Certificate.RowMo\
    ves326337.m691;v11112/EN.Certificate.RowMoves326337.m685 v14796/EN.Certificate.RowMoves326337.\
    m691;v11086/EN.Certificate.RowMoves326337.m684 v14729/EN.Certificate.RowMoves326337.m691;v1109\
    9/EN.Certificate.RowMoves326337.m684 v14807/EN.Certificate.RowMoves326337.m691;v11086/EN.Certi\
    ficate.RowMoves326337.m685 v14697/EN.Certificate.RowMoves326337.m691;v11099/EN.Certificate.Row\
    Moves326337.m685 v14753/EN.Certificate.RowMoves326337.m692;v10601/EN.Certificate.RowMoves32633\
    7.m686 v13777/EN.Certificate.RowMoves326337.m693;v10580/EN.Certificate.RowMoves326337.m686 v13\
    770/EN.Certificate.RowMoves326337.m694;v10433/EN.Certificate.RowMoves326337.m686 v13643/EN.Cer\
    tificate.RowMoves326337.m694;v10587/EN.Certificate.RowMoves326337.m686 v13742/EN.Certificate.R\
    owMoves326337.m693;v10594/EN.Certificate.RowMoves326337.m686 v13695/EN.Certificate.RowMoves326\
    337.m693;v10489/EN.Certificate.RowMoves326337.m686 v13676/EN.Certificate.RowMoves326337.m694;v\
    10608/EN.Certificate.RowMoves326337.m686 v13782/EN.Certificate.RowMoves326337.m694;v13928/EN.C\
    ertificate.RowMoves326337.m687 v15110/EN.Certificate.RowMoves326337.m695;v13897/EN.Certificate\
    .RowMoves326337.m687 v15103/EN.Certificate.RowMoves326337.m696;v13928/EN.Certificate.RowMoves3\
    26337.m688 v15034/EN.Certificate.RowMoves326337.m696;v13841/EN.Certificate.RowMoves326337.m68\
    7 v15058/EN.Certificate.RowMoves326337.m696;v13909/EN.Certificate.RowMoves326337.m687 v15089/E\
    N.Certificate.RowMoves326337.m695;v13922/EN.Certificate.RowMoves326337.m687 v14942/EN.Certific\
    ate.RowMoves326337.m695;v13841/EN.Certificate.RowMoves326337.m688 v14928/EN.Certificate.RowMov\
    es326337.m696;v13909/EN.Certificate.RowMoves326337.m688 v14989/EN.Certificate.RowMoves326337.m\
    696;v02739/EN.Certificate.RowMoves326337.m35;v02718/EN.Certificate.RowMoves326337.m36;v02587/E\
    N.Certificate.RowMoves326337.m36;v02676/EN.Certificate.RowMoves326337.m35"

/-- The block column at an offset from column 000 in row 085. -/
noncomputable def Row085From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 085 from column 000. -/
def Row085From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 85) (Row085From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row085From000Witnesses[j.val]?.getD []) (Row085From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 085 from column 000. -/
abbrev Row085From000Claim (j : Fin 116) : Prop := Row085From000Test j = true

theorem Row085From000Tail : ∀ j : Fin 31, Row085From000Claim (indexAfter (n := 116) 85 j) := by
  exact RowCheck326337.sound (fun j : Fin 31 => Row085From000Test (indexAfter (n := 116) 85 j))
    (by checked_rfl)

theorem Row085From000Check : ∀ j : Fin 116, 85 ≤ j.val + 0 → Row085From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 85) Row085From000Tail j hupper


theorem Row085From000OK (j : Fin 116) (hupper : 85 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 85).val] = some F ∧
      decodeFlag root block.flags[(Row085From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row085From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row085From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows080From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows080From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 086 starting at column 000. -/
noncomputable def Row086From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07\
      713 v12831;v07732 v12850;v07726 v12837;v07739 v12862;v11160 v14775;v11086 v14729;v11167 \
      v14747;v11119 v14722;v11139 v14761;v11125 v14690;v11146 v14742;v10454 v13643;v10433 v136\
      43;v10412 v13624;v10440 v13636;v10447 v13629;v10419 v13629;v10461 v13650;v13883 v15058;v\
      13841 v15058;v13890 v15022;v13828 v15046;v13855 v15051;v13876 v14914;v13835 v14914;v1386\
      2 v14975;v02587;v02587;v02553;v02566"

/-- The serialization and relabeling witnesses for row 086 from column 000. -/
noncomputable def Row086From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07713/E\
    N.Certificate.RowMoves326337.m682 v12831/EN.Certificate.RowMoves326337.m689;v07732/EN.Certific\
    ate.RowMoves326337.m682 v12850/EN.Certificate.RowMoves326337.m689;v07726/EN.Certificate.RowMov\
    es326337.m683 v12837/EN.Certificate.RowMoves326337.m690;v07739/EN.Certificate.RowMoves326337.m\
    683 v12862/EN.Certificate.RowMoves326337.m690;v11160/EN.Certificate.RowMoves326337.m684 v14775\
    /EN.Certificate.RowMoves326337.m691;v11086/EN.Certificate.RowMoves326337.m684 v14729/EN.Certif\
    icate.RowMoves326337.m691;v11167/EN.Certificate.RowMoves326337.m684 v14747/EN.Certificate.RowM\
    oves326337.m691;v11119/EN.Certificate.RowMoves326337.m684 v14722/EN.Certificate.RowMoves326337\
    .m691;v11139/EN.Certificate.RowMoves326337.m684 v14761/EN.Certificate.RowMoves326337.m691;v111\
    25/EN.Certificate.RowMoves326337.m684 v14690/EN.Certificate.RowMoves326337.m691;v11146/EN.Cert\
    ificate.RowMoves326337.m684 v14742/EN.Certificate.RowMoves326337.m692;v10454/EN.Certificate.Ro\
    wMoves326337.m686 v13643/EN.Certificate.RowMoves326337.m693;v10433/EN.Certificate.RowMoves3263\
    37.m686 v13643/EN.Certificate.RowMoves326337.m694;v10412/EN.Certificate.RowMoves326337.m686 v1\
    3624/EN.Certificate.RowMoves326337.m693;v10440/EN.Certificate.RowMoves326337.m686 v13636/EN.Ce\
    rtificate.RowMoves326337.m693;v10447/EN.Certificate.RowMoves326337.m686 v13629/EN.Certificate.\
    RowMoves326337.m693;v10419/EN.Certificate.RowMoves326337.m686 v13629/EN.Certificate.RowMoves32\
    6337.m694;v10461/EN.Certificate.RowMoves326337.m686 v13650/EN.Certificate.RowMoves326337.m694;\
    v13883/EN.Certificate.RowMoves326337.m687 v15058/EN.Certificate.RowMoves326337.m695;v13841/EN.\
    Certificate.RowMoves326337.m687 v15058/EN.Certificate.RowMoves326337.m696;v13890/EN.Certificat\
    e.RowMoves326337.m687 v15022/EN.Certificate.RowMoves326337.m695;v13828/EN.Certificate.RowMoves\
    326337.m687 v15046/EN.Certificate.RowMoves326337.m695;v13855/EN.Certificate.RowMoves326337.m68\
    7 v15051/EN.Certificate.RowMoves326337.m695;v13876/EN.Certificate.RowMoves326337.m687 v14914/E\
    N.Certificate.RowMoves326337.m695;v13835/EN.Certificate.RowMoves326337.m687 v14914/EN.Certific\
    ate.RowMoves326337.m696;v13862/EN.Certificate.RowMoves326337.m687 v14975/EN.Certificate.RowMov\
    es326337.m696;v02587/EN.Certificate.RowMoves326337.m35;v02587/EN.Certificate.RowMoves326337.m3\
    6;v02553/EN.Certificate.RowMoves326337.m35;v02566/EN.Certificate.RowMoves326337.m35"

/-- The block column at an offset from column 000 in row 086. -/
noncomputable def Row086From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 086 from column 000. -/
def Row086From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 86) (Row086From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row086From000Witnesses[j.val]?.getD []) (Row086From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 086 from column 000. -/
abbrev Row086From000Claim (j : Fin 116) : Prop := Row086From000Test j = true

theorem Row086From000Tail : ∀ j : Fin 30, Row086From000Claim (indexAfter (n := 116) 86 j) := by
  exact RowCheck326337.sound (fun j : Fin 30 => Row086From000Test (indexAfter (n := 116) 86 j))
    (by checked_rfl)

theorem Row086From000Check : ∀ j : Fin 116, 86 ≤ j.val + 0 → Row086From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 86) Row086From000Tail j hupper


theorem Row086From000OK (j : Fin 116) (hupper : 86 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 86).val] = some F ∧
      decodeFlag root block.flags[(Row086From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row086From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row086From000Check j hupper)



/-- The pattern keys and flag relabelings for row 087 starting at column 000. -/
noncomputable def Row087From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v0\
      7824 v12961;v07797 v12895;v07831 v12973;v11220 v14863;v11099 v14807;v11227 v14838;v1113\
      9 v14761;v11200 v14859;v11146 v14710;v11206 v14760;v10636 v13730;v10587 v13742;v10440 v1\
      3636;v10622 v13723;v10629 v13669;v10496 v13688;v10643 v13756;v13994 v15077;v13909 v15089\
      \x3bv14001 v15027;v13855 v15051;v13967 v15070;v13987 v14921;v13862 v14935;v13974 v14996;\
      v02642;v02676;v02566;v02621"

/-- The serialization and relabeling witnesses for row 087 from column 000. -/
noncomputable def Row087From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v0\
      7824/EN.Certificate.RowMoves326337.m682 v12961/EN.Certificate.RowMoves326337.m689;v07797\
      /EN.Certificate.RowMoves326337.m683 v12895/EN.Certificate.RowMoves326337.m690;v07831/EN.\
      Certificate.RowMoves326337.m683 v12973/EN.Certificate.RowMoves326337.m690;v11220/EN.Cert\
      ificate.RowMoves326337.m684 v14863/EN.Certificate.RowMoves326337.m692;v11099/EN.Certific\
      ate.RowMoves326337.m684 v14807/EN.Certificate.RowMoves326337.m691;v11227/EN.Certificate.\
      RowMoves326337.m684 v14838/EN.Certificate.RowMoves326337.m692;v11139/EN.Certificate.RowM\
      oves326337.m684 v14761/EN.Certificate.RowMoves326337.m691;v11200/EN.Certificate.RowMoves\
      326337.m684 v14859/EN.Certificate.RowMoves326337.m692;v11146/EN.Certificate.RowMoves3263\
      37.m685 v14710/EN.Certificate.RowMoves326337.m692;v11206/EN.Certificate.RowMoves326337.m\
      684 v14760/EN.Certificate.RowMoves326337.m692;v10636/EN.Certificate.RowMoves326337.m686 \
      v13730/EN.Certificate.RowMoves326337.m693;v10587/EN.Certificate.RowMoves326337.m686 v137\
      42/EN.Certificate.RowMoves326337.m693;v10440/EN.Certificate.RowMoves326337.m686 v13636/E\
      N.Certificate.RowMoves326337.m693;v10622/EN.Certificate.RowMoves326337.m686 v13723/EN.Ce\
      rtificate.RowMoves326337.m693;v10629/EN.Certificate.RowMoves326337.m686 v13669/EN.Certif\
      icate.RowMoves326337.m693;v10496/EN.Certificate.RowMoves326337.m686 v13688/EN.Certificat\
      e.RowMoves326337.m694;v10643/EN.Certificate.RowMoves326337.m686 v13756/EN.Certificate.Ro\
      wMoves326337.m693;v13994/EN.Certificate.RowMoves326337.m687 v15077/EN.Certificate.RowMov\
      es326337.m695;v13909/EN.Certificate.RowMoves326337.m687 v15089/EN.Certificate.RowMoves32\
      6337.m695;v14001/EN.Certificate.RowMoves326337.m687 v15027/EN.Certificate.RowMoves326337\
      .m695;v13855/EN.Certificate.RowMoves326337.m687 v15051/EN.Certificate.RowMoves326337.m69\
      5;v13967/EN.Certificate.RowMoves326337.m687 v15070/EN.Certificate.RowMoves326337.m695;v1\
      3987/EN.Certificate.RowMoves326337.m687 v14921/EN.Certificate.RowMoves326337.m695;v13862\
      /EN.Certificate.RowMoves326337.m688 v14935/EN.Certificate.RowMoves326337.m696;v13974/EN.\
      Certificate.RowMoves326337.m687 v14996/EN.Certificate.RowMoves326337.m696;v02642/EN.Cert\
      ificate.RowMoves326337.m35;v02676/EN.Certificate.RowMoves326337.m35;v02566/EN.Certificat\
      e.RowMoves326337.m35;v02621/EN.Certificate.RowMoves326337.m35"

/-- The block column at an offset from column 000 in row 087. -/
noncomputable def Row087From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 087 from column 000. -/
def Row087From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 87) (Row087From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row087From000Witnesses[j.val]?.getD []) (Row087From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 087 from column 000. -/
abbrev Row087From000Claim (j : Fin 116) : Prop := Row087From000Test j = true

theorem Row087From000Tail : ∀ j : Fin 29, Row087From000Claim (indexAfter (n := 116) 87 j) := by
  exact RowCheck326337.sound (fun j : Fin 29 => Row087From000Test (indexAfter (n := 116) 87 j))
    (by checked_rfl)

theorem Row087From000Check : ∀ j : Fin 116, 87 ≤ j.val + 0 → Row087From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 87) Row087From000Tail j hupper


theorem Row087From000OK (j : Fin 116) (hupper : 87 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 87).val] = some F ∧
      decodeFlag root block.flags[(Row087From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row087From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row087From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows080From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows088From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 088 starting at column 000. -/
noncomputable def Row088From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v0779\
    0 v12882;v07811 v12916;v11193 v14853;v11092 v14789;v11193 v14834;v11132 v14736;v11180 v14839;v\
    11132 v14704;v11180 v14746;v10559 v13742;v10538 v13730;v10426 v13636;v10545 v13737;v10552 v136\
    88;v10482 v13669;v10566 v13749;v13960 v15089;v13903 v15077;v13960 v15027;v13848 v15051;v13941 \
    v15084;v13954 v14935;v13848 v14921;v13941 v14982;v02676;v02642;v02566;v02663"

/-- The serialization and relabeling witnesses for row 088 from column 000. -/
noncomputable def Row088From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07790\
    /EN.Certificate.RowMoves326337.m682 v12882/EN.Certificate.RowMoves326337.m689;v07811/EN.Certif\
    icate.RowMoves326337.m682 v12916/EN.Certificate.RowMoves326337.m689;v11193/EN.Certificate.RowM\
    oves326337.m684 v14853/EN.Certificate.RowMoves326337.m691;v11092/EN.Certificate.RowMoves326337\
    .m684 v14789/EN.Certificate.RowMoves326337.m691;v11193/EN.Certificate.RowMoves326337.m685 v148\
    34/EN.Certificate.RowMoves326337.m692;v11132/EN.Certificate.RowMoves326337.m684 v14736/EN.Cert\
    ificate.RowMoves326337.m691;v11180/EN.Certificate.RowMoves326337.m684 v14839/EN.Certificate.Ro\
    wMoves326337.m691;v11132/EN.Certificate.RowMoves326337.m685 v14704/EN.Certificate.RowMoves3263\
    37.m691;v11180/EN.Certificate.RowMoves326337.m685 v14746/EN.Certificate.RowMoves326337.m692;v1\
    0559/EN.Certificate.RowMoves326337.m686 v13742/EN.Certificate.RowMoves326337.m694;v10538/EN.Ce\
    rtificate.RowMoves326337.m686 v13730/EN.Certificate.RowMoves326337.m694;v10426/EN.Certificate.\
    RowMoves326337.m686 v13636/EN.Certificate.RowMoves326337.m694;v10545/EN.Certificate.RowMoves32\
    6337.m686 v13737/EN.Certificate.RowMoves326337.m693;v10552/EN.Certificate.RowMoves326337.m686 \
    v13688/EN.Certificate.RowMoves326337.m693;v10482/EN.Certificate.RowMoves326337.m686 v13669/EN.\
    Certificate.RowMoves326337.m694;v10566/EN.Certificate.RowMoves326337.m686 v13749/EN.Certificat\
    e.RowMoves326337.m694;v13960/EN.Certificate.RowMoves326337.m687 v15089/EN.Certificate.RowMoves\
    326337.m696;v13903/EN.Certificate.RowMoves326337.m687 v15077/EN.Certificate.RowMoves326337.m69\
    6;v13960/EN.Certificate.RowMoves326337.m688 v15027/EN.Certificate.RowMoves326337.m696;v13848/E\
    N.Certificate.RowMoves326337.m687 v15051/EN.Certificate.RowMoves326337.m696;v13941/EN.Certific\
    ate.RowMoves326337.m687 v15084/EN.Certificate.RowMoves326337.m695;v13954/EN.Certificate.RowMov\
    es326337.m687 v14935/EN.Certificate.RowMoves326337.m695;v13848/EN.Certificate.RowMoves326337.m\
    688 v14921/EN.Certificate.RowMoves326337.m696;v13941/EN.Certificate.RowMoves326337.m688 v14982\
    /EN.Certificate.RowMoves326337.m696;v02676/EN.Certificate.RowMoves326337.m36;v02642/EN.Certifi\
    cate.RowMoves326337.m36;v02566/EN.Certificate.RowMoves326337.m36;v02663/EN.Certificate.RowMove\
    s326337.m35"

/-- The block column at an offset from column 000 in row 088. -/
noncomputable def Row088From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 088 from column 000. -/
def Row088From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 88) (Row088From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row088From000Witnesses[j.val]?.getD []) (Row088From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 088 from column 000. -/
abbrev Row088From000Claim (j : Fin 116) : Prop := Row088From000Test j = true

theorem Row088From000Tail : ∀ j : Fin 28, Row088From000Claim (indexAfter (n := 116) 88 j) := by
  exact RowCheck326337.sound (fun j : Fin 28 => Row088From000Test (indexAfter (n := 116) 88 j))
    (by checked_rfl)

theorem Row088From000Check : ∀ j : Fin 116, 88 ≤ j.val + 0 → Row088From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 88) Row088From000Tail j hupper


theorem Row088From000OK (j : Fin 116) (hupper : 88 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 88).val] = some F ∧
      decodeFlag root block.flags[(Row088From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row088From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row088From000Check j hupper)



/-- The pattern keys and flag relabelings for row 089 starting at column 000. -/
noncomputable def Row089From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v0785\
    0 v13012;v11240 v14877;v11105 v14814;v11240 v14852;v11153 v14768;v11213 v14864;v11153 v14715;v\
    11213 v14774;v10699 v13796;v10615 v13796;v10468 v13657;v10650 v13763;v10678 v13716;v10524 v137\
    16;v10713 v13815;v14020 v15115;v13916 v15115;v14020 v15041;v13869 v15065;v13980 v15096;v14014 \
    v14949;v13869 v14949;v13980 v15010;v02752;v02752;v02608;v02697"

/-- The serialization and relabeling witnesses for row 089 from column 000. -/
noncomputable def Row089From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v0785\
    0/EN.Certificate.RowMoves326337.m682 v13012/EN.Certificate.RowMoves326337.m689;v11240/EN.Certi\
    ficate.RowMoves326337.m684 v14877/EN.Certificate.RowMoves326337.m692;v11105/EN.Certificate.Row\
    Moves326337.m684 v14814/EN.Certificate.RowMoves326337.m691;v11240/EN.Certificate.RowMoves32633\
    7.m685 v14852/EN.Certificate.RowMoves326337.m692;v11153/EN.Certificate.RowMoves326337.m684 v14\
    768/EN.Certificate.RowMoves326337.m691;v11213/EN.Certificate.RowMoves326337.m684 v14864/EN.Cer\
    tificate.RowMoves326337.m691;v11153/EN.Certificate.RowMoves326337.m685 v14715/EN.Certificate.R\
    owMoves326337.m691;v11213/EN.Certificate.RowMoves326337.m685 v14774/EN.Certificate.RowMoves326\
    337.m692;v10699/EN.Certificate.RowMoves326337.m686 v13796/EN.Certificate.RowMoves326337.m693;v\
    10615/EN.Certificate.RowMoves326337.m686 v13796/EN.Certificate.RowMoves326337.m694;v10468/EN.C\
    ertificate.RowMoves326337.m686 v13657/EN.Certificate.RowMoves326337.m693;v10650/EN.Certificate\
    .RowMoves326337.m686 v13763/EN.Certificate.RowMoves326337.m693;v10678/EN.Certificate.RowMoves3\
    26337.m686 v13716/EN.Certificate.RowMoves326337.m693;v10524/EN.Certificate.RowMoves326337.m68\
    6 v13716/EN.Certificate.RowMoves326337.m694;v10713/EN.Certificate.RowMoves326337.m686 v13815/E\
    N.Certificate.RowMoves326337.m694;v14020/EN.Certificate.RowMoves326337.m687 v15115/EN.Certific\
    ate.RowMoves326337.m695;v13916/EN.Certificate.RowMoves326337.m687 v15115/EN.Certificate.RowMov\
    es326337.m696;v14020/EN.Certificate.RowMoves326337.m688 v15041/EN.Certificate.RowMoves326337.m\
    695;v13869/EN.Certificate.RowMoves326337.m687 v15065/EN.Certificate.RowMoves326337.m695;v13980\
    /EN.Certificate.RowMoves326337.m687 v15096/EN.Certificate.RowMoves326337.m695;v14014/EN.Certif\
    icate.RowMoves326337.m687 v14949/EN.Certificate.RowMoves326337.m695;v13869/EN.Certificate.RowM\
    oves326337.m688 v14949/EN.Certificate.RowMoves326337.m696;v13980/EN.Certificate.RowMoves326337\
    .m688 v15010/EN.Certificate.RowMoves326337.m696;v02752/EN.Certificate.RowMoves326337.m35;v0275\
    2/EN.Certificate.RowMoves326337.m36;v02608/EN.Certificate.RowMoves326337.m35;v02697/EN.Certifi\
    cate.RowMoves326337.m35"

/-- The block column at an offset from column 000 in row 089. -/
noncomputable def Row089From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 089 from column 000. -/
def Row089From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 89) (Row089From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row089From000Witnesses[j.val]?.getD []) (Row089From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 089 from column 000. -/
abbrev Row089From000Claim (j : Fin 116) : Prop := Row089From000Test j = true

theorem Row089From000Tail : ∀ j : Fin 27, Row089From000Claim (indexAfter (n := 116) 89 j) := by
  exact RowCheck326337.sound (fun j : Fin 27 => Row089From000Test (indexAfter (n := 116) 89 j))
    (by checked_rfl)

theorem Row089From000Check : ∀ j : Fin 116, 89 ≤ j.val + 0 → Row089From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 89) Row089From000Tail j hupper


theorem Row089From000OK (j : Fin 116) (hupper : 89 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 89).val] = some F ∧
      decodeFlag root block.flags[(Row089From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row089From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row089From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows088From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows088From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 090 starting at column 000. -/
noncomputable def Row090From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v117\
    92 v15490;v11781 v15439;v11798 v15470;v11803 v15495;v11814 v15505;v11808 v15479;v11821 v15499;\
    v14827 v15199;v14796 v15235;v14703 v15146;v14735 v15205;v14788 v15140;v14834 v15221;v14852 v15\
    228;v15457 v15635;v15433 v15673;v15463 v15585;v15460 v15641;v15467 v15648;v15430 v15536;v1547\
    3 v15591;v15477 v15617;v03095;v03203;v03113;v03132"

/-- The serialization and relabeling witnesses for row 090 from column 000. -/
noncomputable def Row090From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v117\
    92/EN.Certificate.RowMoves326337.m697 v15490/EN.Certificate.RowMoves326337.m718;v11781/EN.Cert\
    ificate.RowMoves326337.m697 v15439/EN.Certificate.RowMoves326337.m718;v11798/EN.Certificate.Ro\
    wMoves326337.m698 v15470/EN.Certificate.RowMoves326337.m719;v11803/EN.Certificate.RowMoves3263\
    37.m703 v15495/EN.Certificate.RowMoves326337.m720;v11814/EN.Certificate.RowMoves326337.m697 v1\
    5505/EN.Certificate.RowMoves326337.m718;v11808/EN.Certificate.RowMoves326337.m705 v15479/EN.Ce\
    rtificate.RowMoves326337.m721;v11821/EN.Certificate.RowMoves326337.m698 v15499/EN.Certificate.\
    RowMoves326337.m723;v14827/EN.Certificate.RowMoves326337.m709 v15199/EN.Certificate.RowMoves32\
    6337.m726;v14796/EN.Certificate.RowMoves326337.m708 v15235/EN.Certificate.RowMoves326337.m726;\
    v14703/EN.Certificate.RowMoves326337.m709 v15146/EN.Certificate.RowMoves326337.m728;v14735/EN.\
    Certificate.RowMoves326337.m709 v15205/EN.Certificate.RowMoves326337.m728;v14788/EN.Certificat\
    e.RowMoves326337.m709 v15140/EN.Certificate.RowMoves326337.m726;v14834/EN.Certificate.RowMoves\
    326337.m709 v15221/EN.Certificate.RowMoves326337.m726;v14852/EN.Certificate.RowMoves326337.m70\
    9 v15228/EN.Certificate.RowMoves326337.m726;v15457/EN.Certificate.RowMoves326337.m714 v15635/E\
    N.Certificate.RowMoves326337.m730;v15433/EN.Certificate.RowMoves326337.m710 v15673/EN.Certific\
    ate.RowMoves326337.m730;v15463/EN.Certificate.RowMoves326337.m710 v15585/EN.Certificate.RowMov\
    es326337.m730;v15460/EN.Certificate.RowMoves326337.m716 v15641/EN.Certificate.RowMoves326337.m\
    732;v15467/EN.Certificate.RowMoves326337.m714 v15648/EN.Certificate.RowMoves326337.m730;v15430\
    /EN.Certificate.RowMoves326337.m714 v15536/EN.Certificate.RowMoves326337.m730;v15473/EN.Certif\
    icate.RowMoves326337.m717 v15591/EN.Certificate.RowMoves326337.m732;v15477/EN.Certificate.RowM\
    oves326337.m714 v15617/EN.Certificate.RowMoves326337.m730;v03095/EN.Certificate.RowMoves326337\
    .m37;v03203/EN.Certificate.RowMoves326337.m37;v03113/EN.Certificate.RowMoves326337.m39;v03132/\
    EN.Certificate.RowMoves326337.m37"

/-- The block column at an offset from column 000 in row 090. -/
noncomputable def Row090From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 090 from column 000. -/
def Row090From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 90) (Row090From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row090From000Witnesses[j.val]?.getD []) (Row090From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 090 from column 000. -/
abbrev Row090From000Claim (j : Fin 116) : Prop := Row090From000Test j = true

theorem Row090From000Tail : ∀ j : Fin 26, Row090From000Claim (indexAfter (n := 116) 90 j) := by
  exact RowCheck326337.sound (fun j : Fin 26 => Row090From000Test (indexAfter (n := 116) 90 j))
    (by checked_rfl)

theorem Row090From000Check : ∀ j : Fin 116, 90 ≤ j.val + 0 → Row090From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 90) Row090From000Tail j hupper


theorem Row090From000OK (j : Fin 116) (hupper : 90 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 90).val] = some F ∧
      decodeFlag root block.flags[(Row090From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row090From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row090From000Check j hupper)



/-- The pattern keys and flag relabelings for row 091 starting at column 000. -/
noncomputable def Row091From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;v11775 v15426;v11781 v15433;v11780 v15438;v11786 v15450;v11780 v15432;v11786 v15445\
      \x3bv14796 v15235;v14782 v15251;v14697 v15184;v14753 v15227;v14802 v15192;v14789 v15245;\
      v14814 v15257;v15433 v15673;v15426 v15696;v15433 v15606;v15432 v15672;v15445 v15690;v154\
      53 v15561;v15432 v15605;v15445 v15629;v03203;v03265;v03200;v03249"

/-- The serialization and relabeling witnesses for row 091 from column 000. -/
noncomputable def Row091From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;v11775/EN.Certificate.RowMoves326337.m703 v15426/EN.Certificate.RowMoves326337.m720\
      \x3bv11781/EN.Certificate.RowMoves326337.m700 v15433/EN.Certificate.RowMoves326337.m719;\
      v11780/EN.Certificate.RowMoves326337.m703 v15438/EN.Certificate.RowMoves326337.m720;v117\
      86/EN.Certificate.RowMoves326337.m703 v15450/EN.Certificate.RowMoves326337.m720;v11780/E\
      N.Certificate.RowMoves326337.m705 v15432/EN.Certificate.RowMoves326337.m721;v11786/EN.Ce\
      rtificate.RowMoves326337.m705 v15445/EN.Certificate.RowMoves326337.m721;v14796/EN.Certif\
      icate.RowMoves326337.m708 v15235/EN.Certificate.RowMoves326337.m726;v14782/EN.Certificat\
      e.RowMoves326337.m708 v15251/EN.Certificate.RowMoves326337.m728;v14697/EN.Certificate.Ro\
      wMoves326337.m708 v15184/EN.Certificate.RowMoves326337.m728;v14753/EN.Certificate.RowMov\
      es326337.m709 v15227/EN.Certificate.RowMoves326337.m728;v14802/EN.Certificate.RowMoves32\
      6337.m709 v15192/EN.Certificate.RowMoves326337.m726;v14789/EN.Certificate.RowMoves326337\
      .m708 v15245/EN.Certificate.RowMoves326337.m728;v14814/EN.Certificate.RowMoves326337.m70\
      8 v15257/EN.Certificate.RowMoves326337.m728;v15433/EN.Certificate.RowMoves326337.m710 v1\
      5673/EN.Certificate.RowMoves326337.m730;v15426/EN.Certificate.RowMoves326337.m712 v15696\
      /EN.Certificate.RowMoves326337.m732;v15433/EN.Certificate.RowMoves326337.m711 v15606/EN.\
      Certificate.RowMoves326337.m730;v15432/EN.Certificate.RowMoves326337.m712 v15672/EN.Cert\
      ificate.RowMoves326337.m732;v15445/EN.Certificate.RowMoves326337.m712 v15690/EN.Certific\
      ate.RowMoves326337.m732;v15453/EN.Certificate.RowMoves326337.m717 v15561/EN.Certificate.\
      RowMoves326337.m732;v15432/EN.Certificate.RowMoves326337.m713 v15605/EN.Certificate.RowM\
      oves326337.m732;v15445/EN.Certificate.RowMoves326337.m713 v15629/EN.Certificate.RowMoves\
      326337.m732;v03203/EN.Certificate.RowMoves326337.m37;v03265/EN.Certificate.RowMoves32633\
      7.m39;v03200/EN.Certificate.RowMoves326337.m39;v03249/EN.Certificate.RowMoves326337.m39"

/-- The block column at an offset from column 000 in row 091. -/
noncomputable def Row091From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 091 from column 000. -/
def Row091From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 91) (Row091From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row091From000Witnesses[j.val]?.getD []) (Row091From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 091 from column 000. -/
abbrev Row091From000Claim (j : Fin 116) : Prop := Row091From000Test j = true

theorem Row091From000Tail : ∀ j : Fin 25, Row091From000Claim (indexAfter (n := 116) 91 j) := by
  exact RowCheck326337.sound (fun j : Fin 25 => Row091From000Test (indexAfter (n := 116) 91 j))
    (by checked_rfl)

theorem Row091From000Check : ∀ j : Fin 116, 91 ≤ j.val + 0 → Row091From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 91) Row091From000Tail j hupper


theorem Row091From000OK (j : Fin 116) (hupper : 91 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 91).val] = some F ∧
      decodeFlag root block.flags[(Row091From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row091From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row091From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows088From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows088From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 092 starting at column 000. -/
noncomputable def Row092From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v1\
    1798 v15463;v11808 v15480;v11821 v15484;v11808 v15473;v11821 v15477;v14845 v15211;v14821 v1523\
    5;v14714 v15170;v14767 v15216;v14813 v15164;v14853 v15221;v14877 v15228;v15470 v15655;v15439 v\
    15673;v15470 v15585;v15479 v15660;v15499 v15666;v15443 v15549;v15479 v15591;v15499 v15617;v031\
    53;v03203;v03166;v03182"

/-- The serialization and relabeling witnesses for row 092 from column 000. -/
noncomputable def Row092From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v1\
    1798/EN.Certificate.RowMoves326337.m702 v15463/EN.Certificate.RowMoves326337.m718;v11808/EN.Ce\
    rtificate.RowMoves326337.m703 v15480/EN.Certificate.RowMoves326337.m718;v11821/EN.Certificate.\
    RowMoves326337.m699 v15484/EN.Certificate.RowMoves326337.m722;v11808/EN.Certificate.RowMoves32\
    6337.m707 v15473/EN.Certificate.RowMoves326337.m725;v11821/EN.Certificate.RowMoves326337.m701 \
    v15477/EN.Certificate.RowMoves326337.m722;v14845/EN.Certificate.RowMoves326337.m709 v15211/EN.\
    Certificate.RowMoves326337.m726;v14821/EN.Certificate.RowMoves326337.m708 v15235/EN.Certificat\
    e.RowMoves326337.m727;v14714/EN.Certificate.RowMoves326337.m709 v15170/EN.Certificate.RowMoves\
    326337.m728;v14767/EN.Certificate.RowMoves326337.m709 v15216/EN.Certificate.RowMoves326337.m72\
    8;v14813/EN.Certificate.RowMoves326337.m709 v15164/EN.Certificate.RowMoves326337.m726;v14853/E\
    N.Certificate.RowMoves326337.m708 v15221/EN.Certificate.RowMoves326337.m727;v14877/EN.Certific\
    ate.RowMoves326337.m709 v15228/EN.Certificate.RowMoves326337.m727;v15470/EN.Certificate.RowMov\
    es326337.m710 v15655/EN.Certificate.RowMoves326337.m730;v15439/EN.Certificate.RowMoves326337.m\
    710 v15673/EN.Certificate.RowMoves326337.m731;v15470/EN.Certificate.RowMoves326337.m711 v15585\
    /EN.Certificate.RowMoves326337.m731;v15479/EN.Certificate.RowMoves326337.m712 v15660/EN.Certif\
    icate.RowMoves326337.m732;v15499/EN.Certificate.RowMoves326337.m714 v15666/EN.Certificate.RowM\
    oves326337.m731;v15443/EN.Certificate.RowMoves326337.m714 v15549/EN.Certificate.RowMoves326337\
    .m730;v15479/EN.Certificate.RowMoves326337.m713 v15591/EN.Certificate.RowMoves326337.m733;v154\
    99/EN.Certificate.RowMoves326337.m715 v15617/EN.Certificate.RowMoves326337.m731;v03153/EN.Cert\
    ificate.RowMoves326337.m37;v03203/EN.Certificate.RowMoves326337.m38;v03166/EN.Certificate.RowM\
    oves326337.m39;v03182/EN.Certificate.RowMoves326337.m38"

/-- The block column at an offset from column 000 in row 092. -/
noncomputable def Row092From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 092 from column 000. -/
def Row092From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 92) (Row092From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row092From000Witnesses[j.val]?.getD []) (Row092From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 092 from column 000. -/
abbrev Row092From000Claim (j : Fin 116) : Prop := Row092From000Test j = true

theorem Row092From000Tail : ∀ j : Fin 24, Row092From000Claim (indexAfter (n := 116) 92 j) := by
  exact RowCheck326337.sound (fun j : Fin 24 => Row092From000Test (indexAfter (n := 116) 92 j))
    (by checked_rfl)

theorem Row092From000Check : ∀ j : Fin 116, 92 ≤ j.val + 0 → Row092From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 92) Row092From000Tail j hupper


theorem Row092From000OK (j : Fin 116) (hupper : 92 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 92).val] = some F ∧
      decodeFlag root block.flags[(Row092From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row092From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row092From000Check j hupper)



/-- The pattern keys and flag relabelings for row 093 starting at column 000. -/
noncomputable def Row093From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v\
    11791 v15489;v11813 v15504;v11797 v15469;v11820 v15498;v14703 v15146;v14697 v15184;v14685 v151\
    27;v14689 v15139;v14696 v15134;v14704 v15177;v14715 v15191;v15460 v15641;v15432 v15672;v15473 \
    v15592;v15456 v15634;v15466 v15647;v15429 v15535;v15462 v15584;v15476 v15616;v03113;v03200;v03\
    092;v03129"

/-- The serialization and relabeling witnesses for row 093 from column 000. -/
noncomputable def Row093From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v\
    11791/EN.Certificate.RowMoves326337.m703 v15489/EN.Certificate.RowMoves326337.m720;v11813/EN.C\
    ertificate.RowMoves326337.m703 v15504/EN.Certificate.RowMoves326337.m720;v11797/EN.Certificate\
    .RowMoves326337.m704 v15469/EN.Certificate.RowMoves326337.m721;v11820/EN.Certificate.RowMoves3\
    26337.m704 v15498/EN.Certificate.RowMoves326337.m725;v14703/EN.Certificate.RowMoves326337.m70\
    9 v15146/EN.Certificate.RowMoves326337.m728;v14697/EN.Certificate.RowMoves326337.m708 v15184/E\
    N.Certificate.RowMoves326337.m728;v14685/EN.Certificate.RowMoves326337.m709 v15127/EN.Certific\
    ate.RowMoves326337.m728;v14689/EN.Certificate.RowMoves326337.m709 v15139/EN.Certificate.RowMov\
    es326337.m728;v14696/EN.Certificate.RowMoves326337.m709 v15134/EN.Certificate.RowMoves326337.m\
    728;v14704/EN.Certificate.RowMoves326337.m708 v15177/EN.Certificate.RowMoves326337.m728;v14715\
    /EN.Certificate.RowMoves326337.m708 v15191/EN.Certificate.RowMoves326337.m728;v15460/EN.Certif\
    icate.RowMoves326337.m716 v15641/EN.Certificate.RowMoves326337.m732;v15432/EN.Certificate.RowM\
    oves326337.m712 v15672/EN.Certificate.RowMoves326337.m732;v15473/EN.Certificate.RowMoves326337\
    .m716 v15592/EN.Certificate.RowMoves326337.m730;v15456/EN.Certificate.RowMoves326337.m716 v156\
    34/EN.Certificate.RowMoves326337.m732;v15466/EN.Certificate.RowMoves326337.m716 v15647/EN.Cert\
    ificate.RowMoves326337.m732;v15429/EN.Certificate.RowMoves326337.m716 v15535/EN.Certificate.Ro\
    wMoves326337.m732;v15462/EN.Certificate.RowMoves326337.m712 v15584/EN.Certificate.RowMoves3263\
    37.m732;v15476/EN.Certificate.RowMoves326337.m716 v15616/EN.Certificate.RowMoves326337.m732;v0\
    3113/EN.Certificate.RowMoves326337.m39;v03200/EN.Certificate.RowMoves326337.m39;v03092/EN.Cert\
    ificate.RowMoves326337.m39;v03129/EN.Certificate.RowMoves326337.m39"

/-- The block column at an offset from column 000 in row 093. -/
noncomputable def Row093From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 093 from column 000. -/
def Row093From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 93) (Row093From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row093From000Witnesses[j.val]?.getD []) (Row093From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 093 from column 000. -/
abbrev Row093From000Claim (j : Fin 116) : Prop := Row093From000Test j = true

theorem Row093From000Tail : ∀ j : Fin 23, Row093From000Claim (indexAfter (n := 116) 93 j) := by
  exact RowCheck326337.sound (fun j : Fin 23 => Row093From000Test (indexAfter (n := 116) 93 j))
    (by checked_rfl)

theorem Row093From000Check : ∀ j : Fin 116, 93 ≤ j.val + 0 → Row093From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 93) Row093From000Tail j hupper


theorem Row093From000OK (j : Fin 116) (hupper : 93 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 93).val] = some F ∧
      decodeFlag root block.flags[(Row093From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row093From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row093From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows088From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows088From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 094 starting at column 000. -/
noncomputable def Row094From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
    v11826 v15508;v11820 v15483;v11831 v15502;v14735 v15205;v14753 v15227;v14689 v15139;v14721 v15\
    198;v14728 v15147;v14746 v15220;v14774 v15234;v15467 v15648;v15445 v15690;v15477 v15599;v1546\
    6 v15647;v15487 v15679;v15436 v15542;v15476 v15598;v15493 v15623;v03132;v03249;v03129;v03221"

/-- The serialization and relabeling witnesses for row 094 from column 000. -/
noncomputable def Row094From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
    v11826/EN.Certificate.RowMoves326337.m703 v15508/EN.Certificate.RowMoves326337.m725;v11820/EN.\
    Certificate.RowMoves326337.m705 v15483/EN.Certificate.RowMoves326337.m725;v11831/EN.Certificat\
    e.RowMoves326337.m704 v15502/EN.Certificate.RowMoves326337.m725;v14735/EN.Certificate.RowMoves\
    326337.m709 v15205/EN.Certificate.RowMoves326337.m728;v14753/EN.Certificate.RowMoves326337.m70\
    9 v15227/EN.Certificate.RowMoves326337.m728;v14689/EN.Certificate.RowMoves326337.m709 v15139/E\
    N.Certificate.RowMoves326337.m728;v14721/EN.Certificate.RowMoves326337.m709 v15198/EN.Certific\
    ate.RowMoves326337.m728;v14728/EN.Certificate.RowMoves326337.m709 v15147/EN.Certificate.RowMov\
    es326337.m726;v14746/EN.Certificate.RowMoves326337.m709 v15220/EN.Certificate.RowMoves326337.m\
    728;v14774/EN.Certificate.RowMoves326337.m709 v15234/EN.Certificate.RowMoves326337.m728;v15467\
    /EN.Certificate.RowMoves326337.m714 v15648/EN.Certificate.RowMoves326337.m730;v15445/EN.Certif\
    icate.RowMoves326337.m712 v15690/EN.Certificate.RowMoves326337.m732;v15477/EN.Certificate.RowM\
    oves326337.m715 v15599/EN.Certificate.RowMoves326337.m730;v15466/EN.Certificate.RowMoves326337\
    .m716 v15647/EN.Certificate.RowMoves326337.m732;v15487/EN.Certificate.RowMoves326337.m716 v156\
    79/EN.Certificate.RowMoves326337.m732;v15436/EN.Certificate.RowMoves326337.m716 v15542/EN.Cert\
    ificate.RowMoves326337.m732;v15476/EN.Certificate.RowMoves326337.m717 v15598/EN.Certificate.Ro\
    wMoves326337.m732;v15493/EN.Certificate.RowMoves326337.m717 v15623/EN.Certificate.RowMoves3263\
    37.m732;v03132/EN.Certificate.RowMoves326337.m37;v03249/EN.Certificate.RowMoves326337.m39;v031\
    29/EN.Certificate.RowMoves326337.m39;v03221/EN.Certificate.RowMoves326337.m39"

/-- The block column at an offset from column 000 in row 094. -/
noncomputable def Row094From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 094 from column 000. -/
def Row094From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 94) (Row094From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row094From000Witnesses[j.val]?.getD []) (Row094From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 094 from column 000. -/
abbrev Row094From000Claim (j : Fin 116) : Prop := Row094From000Test j = true

theorem Row094From000Tail : ∀ j : Fin 22, Row094From000Claim (indexAfter (n := 116) 94 j) := by
  exact RowCheck326337.sound (fun j : Fin 22 => Row094From000Test (indexAfter (n := 116) 94 j))
    (by checked_rfl)

theorem Row094From000Check : ∀ j : Fin 116, 94 ≤ j.val + 0 → Row094From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 94) Row094From000Tail j hupper


theorem Row094From000OK (j : Fin 116) (hupper : 94 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 94).val] = some F ∧
      decodeFlag root block.flags[(Row094From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row094From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row094From000Check j hupper)



/-- The pattern keys and flag relabelings for row 095 starting at column 000. -/
noncomputable def Row095From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;v11797 v15462;v11820 v15476;v14747 v15170;v14729 v15184;v14690 v15153;v14742 v1\
      5163;v14754 v15159;v14736 v15177;v14768 v15191;v15480 v15660;v15438 v15672;v15480 v15592\
      \x3bv15469 v15654;v15498 v15665;v15442 v15548;v15469 v15584;v15498 v15616;v03166;v03200;\
      v03150;v03179"

/-- The serialization and relabeling witnesses for row 095 from column 000. -/
noncomputable def Row095From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;v11797/EN.Certificate.RowMoves326337.m707 v15462/EN.Certificate.RowMoves326337.\
      m720;v11820/EN.Certificate.RowMoves326337.m706 v15476/EN.Certificate.RowMoves326337.m724\
      \x3bv14747/EN.Certificate.RowMoves326337.m708 v15170/EN.Certificate.RowMoves326337.m729;\
      v14729/EN.Certificate.RowMoves326337.m708 v15184/EN.Certificate.RowMoves326337.m729;v146\
      90/EN.Certificate.RowMoves326337.m708 v15153/EN.Certificate.RowMoves326337.m728;v14742/E\
      N.Certificate.RowMoves326337.m709 v15163/EN.Certificate.RowMoves326337.m729;v14754/EN.Ce\
      rtificate.RowMoves326337.m708 v15159/EN.Certificate.RowMoves326337.m729;v14736/EN.Certif\
      icate.RowMoves326337.m708 v15177/EN.Certificate.RowMoves326337.m729;v14768/EN.Certificat\
      e.RowMoves326337.m708 v15191/EN.Certificate.RowMoves326337.m729;v15480/EN.Certificate.Ro\
      wMoves326337.m710 v15660/EN.Certificate.RowMoves326337.m733;v15438/EN.Certificate.RowMov\
      es326337.m712 v15672/EN.Certificate.RowMoves326337.m733;v15480/EN.Certificate.RowMoves32\
      6337.m711 v15592/EN.Certificate.RowMoves326337.m731;v15469/EN.Certificate.RowMoves326337\
      .m712 v15654/EN.Certificate.RowMoves326337.m732;v15498/EN.Certificate.RowMoves326337.m71\
      6 v15665/EN.Certificate.RowMoves326337.m733;v15442/EN.Certificate.RowMoves326337.m717 v1\
      5548/EN.Certificate.RowMoves326337.m732;v15469/EN.Certificate.RowMoves326337.m713 v15584\
      /EN.Certificate.RowMoves326337.m733;v15498/EN.Certificate.RowMoves326337.m717 v15616/EN.\
      Certificate.RowMoves326337.m733;v03166/EN.Certificate.RowMoves326337.m40;v03200/EN.Certi\
      ficate.RowMoves326337.m40;v03150/EN.Certificate.RowMoves326337.m39;v03179/EN.Certificate\
      .RowMoves326337.m40"

/-- The block column at an offset from column 000 in row 095. -/
noncomputable def Row095From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 095 from column 000. -/
def Row095From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 95) (Row095From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row095From000Witnesses[j.val]?.getD []) (Row095From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 095 from column 000. -/
abbrev Row095From000Claim (j : Fin 116) : Prop := Row095From000Test j = true

theorem Row095From000Tail : ∀ j : Fin 21, Row095From000Claim (indexAfter (n := 116) 95 j) := by
  exact RowCheck326337.sound (fun j : Fin 21 => Row095From000Test (indexAfter (n := 116) 95 j))
    (by checked_rfl)

theorem Row095From000Check : ∀ j : Fin 116, 95 ≤ j.val + 0 → Row095From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 95) Row095From000Tail j hupper


theorem Row095From000OK (j : Fin 116) (hupper : 95 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 95).val] = some F ∧
      decodeFlag root block.flags[(Row095From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row095From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row095From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows088From000
end
end
end
