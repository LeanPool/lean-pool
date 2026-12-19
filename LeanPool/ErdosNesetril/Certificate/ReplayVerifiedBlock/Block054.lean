/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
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
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block040Matrix

/-! Check gluing witnesses and assemble the verified table for block 054. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Targets -/
section
/- EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows000From000


end EN.Certificate.ReplayGluingRows.Block054.Rows000From000
end

/- EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows008From000


end EN.Certificate.ReplayGluingRows.Block054.Rows008From000
end

/- EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows016From000


end EN.Certificate.ReplayGluingRows.Block054.Rows016From000
end
end

/- EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Targets -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows024From000


end EN.Certificate.ReplayGluingRows.Block054.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows032From000


end EN.Certificate.ReplayGluingRows.Block054.Rows032From000
end
end

/- ENReplay.Batches.GluingBlock054.B0000 -/
section
/- ENReplay.Batches.GluingBlock054.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02526 v02696;v02539 v02751;v02717 v03\
    055;v02586 v02882;v02738 v03000;v02675 v02979;v08239 v08719 v10380 v10712;v02676 v02980;v0826\
    0 v08740 v10392 v10691;v09508 v12516 v12746 v13004;v09520 v12528 v12789 v13017;v09513 v12521 v\
    12759 v12972;v09520 v12528 v12753 v13011;v09527 v12538 v12773 v12991;v01379 v02152;v04245 v058\
    64 v06298 v08761;v01319 v02068;v04222 v05834 v06263 v08719;v01398 v02184;v04238 v05850 v06319 \
    v08789;v04251 v05870 v06312 v08796;v04349 v06741 v06741 v09272;v04330 v06675 v06716 v09230;v04\
    354 v06747 v06754 v09291;v02521 v02773;v05466 v08332 v09600 v10044;v02530 v02697;v05471 v0832\
    5 v09607 v10037;v02546 v02752;v05428 v08267 v09560 v10002"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v01372/04123/02341 v02149/04312/03421;v01309/04132/02431 v02065/04321/04321;v01388/04132/\
      02431 v02181/04321/04321;v02513/30124/12304 v02772/32401/34102;v02526/30124/12304 v02696\
      /23410/43012;v02539/12043/20143 v02751/23410/43012;v02717/04231/04231 v03055/14320/40321\
      \x3bv02586/04231/04231 v02882/14320/40321;v02738/04231/04231 v03000/23410/43012;v02675/1\
      4320/40321 v02979/14320/40321;v08239/102435/102435 v08719/304215/143025 v10380/314025/31\
      4025 v10712/325014/341052;v02676/14320/40321 v02980/14320/40321;v08260/102435/102435 v08\
      740/304215/143025 v10392/314025/314025 v10691/325014/341052;v09508/102345/102345 v12516/\
      104235/103425 v12746/301254/123054 v13004/325014/341052;v09520/012435/012435 v12528/0143\
      25/014325 v12789/301254/123054 v13017/325014/341052;v09513/102345/102345 v12521/104235/1\
      03425 v12759/301254/123054 v12972/325014/341052;v09520/102345/102345 v12528/104235/10342\
      5 v12753/301254/123054 v13011/325014/341052;v09527/012435/012435 v12538/014325/014325 v1\
      2773/301254/123054 v12991/325014/341052;v01379/04123/02341 v02152/04312/03421;v04245/051\
      234/023451 v05864/051234/023451 v06298/051243/023541 v08761/052134/032451;v01319/04132/0\
      2431 v02068/04321/04321;v04222/051324/024351 v05834/051324/024351 v06263/051243/023541 v\
      08719/052134/032451;v01398/04132/02431 v02184/04321/04321;v04238/140325/204315 v05850/14\
      0325/204315 v06319/051243/023541 v08789/052134/032451;v04251/051234/023451 v05870/051234\
      /023451 v06312/051243/023541 v08796/052134/032451;v04349/051234/023451 v06741/051234/023\
      451 v06741/051243/023541 v09272/052134/032451;v04330/051324/024351 v06675/051324/024351 \
      v06716/051243/023541 v09230/052134/032451;v04354/051324/024351 v06747/051324/024351 v067\
      54/051243/023541 v09291/052134/032451;v02521/30124/12304 v02773/32401/34102;v05466/21034\
      5/210345 v08332/420135/231405 v09600/320145/231045 v10044/421035/321405;v02530/40213/132\
      40 v02697/23410/43012;v05471/210345/210345 v08325/240315/240315 v09607/320145/231045 v10\
      037/421035/321405;v02546/03142/02413 v02752/23410/43012;v05428/120435/201435 v08267/2403\
      15/240315 v09560/320145/231045 v10002/421035/321405"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true

theorem Row000From000Slice0 : ∀ j : Fin (indexSliceWidth 34 (0 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Slice1 : ∀ j : Fin (indexSliceWidth 34 (1 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Slice2 : ∀ j : Fin (indexSliceWidth 34 (2 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (2 : Fin ((34 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Tail : ∀ j : Fin 34, Row000From000Claim j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row000From000Slice0
  · exact Row000From000Slice1
  · exact Row000From000Slice2

theorem Row000From000Check : ∀ j : Fin 34, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 34) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02662;v02539 v02675;v02641 v03034;v025\
      65 v02861;v02675 v02958;v02662 v02958;v08284 v08789 v10300 v10523;v02663 v02959;v08320 v\
      08873 v10300 v10509;v09513 v12521 v12780 v12908;v09541 v12549 v12789 v12922;v09548 v1255\
      6 v12766 v12894;v09553 v12559 v12785 v12915;v09560 v12559 v12773 v12901;v01319 v02068;v0\
      4222 v05834 v06221 v08670;v01300 v02052;v04216 v05828 v06214 v08663;v01361 v02131;v0423\
      4 v05846 v06242 v08698;v04238 v05850 v06235 v08705;v04330 v06675 v06675 v09191;v04324 v0\
      6662 v06668 v09184;v04342 v06689 v06696 v09210;v02530 v02697;v05471 v08325 v09567 v09939\
      \x3bv02540 v02663;v05485 v08320 v09560 v09932;v02542 v02676;v05435 v08260 v09548 v09918"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v01293/04123/02341 v02049/04312/03421;v01351/04123/02341 v02128/04312/03421;v02526/03142\
      /02413 v02696/32401/34102;v02539/32401/34102 v02662/32401/34102;v02539/04231/04231 v0267\
      5/32401/34102;v02641/04231/04231 v03034/14320/40321;v02565/04231/04231 v02861/14320/4032\
      1;v02675/04231/04231 v02958/23410/43012;v02662/04231/04231 v02958/14320/40321;v08284/102\
      435/102435 v08789/304215/143025 v10300/314025/314025 v10523/325014/341052;v02663/04231/0\
      4231 v02959/14320/40321;v08320/102435/102435 v08873/304215/143025 v10300/325014/341052 v\
      10509/325014/341052;v09513/012435/012435 v12521/014325/014325 v12780/301254/123054 v1290\
      8/325014/341052;v09541/012435/012435 v12549/014325/014325 v12789/325014/341052 v12922/32\
      5014/341052;v09548/102345/102345 v12556/325014/341052 v12766/325014/341052 v12894/325014\
      /341052;v09553/012435/012435 v12559/014325/014325 v12785/401253/123504 v12915/325014/341\
      052;v09560/012435/012435 v12559/325014/341052 v12773/325014/341052 v12901/325014/341052;\
      v01319/04123/02341 v02068/04312/03421;v04222/051234/023451 v05834/051234/023451 v06221/0\
      51243/023541 v08670/052134/032451;v01300/04123/02341 v02052/04312/03421;v04216/051234/02\
      3451 v05828/051234/023451 v06214/051243/023541 v08663/052134/032451;v01361/04123/02341 v\
      02131/04312/03421;v04234/051234/023451 v05846/051234/023451 v06242/051243/023541 v08698/\
      052134/032451;v04238/051234/023451 v05850/051234/023451 v06235/051243/023541 v08705/0521\
      34/032451;v04330/051234/023451 v06675/051234/023451 v06675/051243/023541 v09191/052134/0\
      32451;v04324/051234/023451 v06662/051234/023451 v06668/051243/023541 v09184/052134/03245\
      1;v04342/051234/023451 v06689/051234/023451 v06696/051243/023541 v09210/052134/032451;v0\
      2530/04231/04231 v02697/32401/34102;v05471/120435/201435 v08325/420135/231405 v09567/421\
      035/321405 v09939/421035/321405;v02540/32401/34102 v02663/32401/34102;v05485/210345/2103\
      45 v08320/420135/231405 v09560/421035/321405 v09932/421035/321405;v02542/14320/40321 v02\
      676/32401/34102;v05435/120435/201435 v08260/240315/240315 v09548/320145/231045 v09918/42\
      1035/321405"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Slice0 : ∀ j : Fin (indexSliceWidth 33 (0 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Slice1 : ∀ j : Fin (indexSliceWidth 33 (1 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Slice2 : ∀ j : Fin (indexSliceWidth 33 (2 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Tail : ∀ j : Fin 33, Row001From000Claim (indexAfter (n := 34) 1 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row001From000Slice0
  · exact Row001From000Slice1
  · exact Row001From000Slice2

theorem Row001From000Check : ∀ j : Fin 34, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 34) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02539 v02675;v02526 v02738;v02751 v03076;v02607 v02903;v02751 v\
    02979;v02696 v03000;v08291 v08796 v10333 v10614;v02697 v03001;v08325 v08880 v10347 v10600;v095\
    27 v12538 v12766 v12947;v09593 v12582 v12812 v12954;v09560 v12559 v12802 v12935;v09586 v12578 \
    v12766 v12947;v09607 v12573 v12806 v12941;v01398 v02184;v04238 v05850 v06305 v08768;v01361 v02\
    131;v04234 v05846 v06270 v08726;v01437 v02263;v04216 v05828 v06347 v08824;v04222 v05834 v0634\
    0 v08831;v04354 v06747 v06747 v09278;v04342 v06689 v06722 v09237;v04366 v06773 v06779 v09311;v\
    02546 v02752;v05428 v08267 v09527 v09848;v02542 v02676;v05435 v08260 v09527 v09841;v02535 v027\
    39;v05416 v08234 v09513 v09827"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v01430/04123/02341 v02260/04312/03421;v02539/21034/21034 v02751/32401/34102;v02539/40213/132\
    40 v02675/23410/43012;v02526/21034/21034 v02738/32401/34102;v02751/04231/04231 v03076/14320/40\
    321;v02607/04231/04231 v02903/14320/40321;v02751/14320/40321 v02979/23410/43012;v02696/14320/4\
    0321 v03000/14320/40321;v08291/102435/102435 v08796/304215/143025 v10333/314025/314025 v10614/\
    325014/341052;v02697/14320/40321 v03001/14320/40321;v08325/304215/143025 v08880/304215/143025 \
    v10347/314025/314025 v10600/325014/341052;v09527/102345/102345 v12538/104235/103425 v12766/301\
    254/123054 v12947/325014/341052;v09593/012435/012435 v12582/325014/341052 v12812/325014/34105\
    2 v12954/325014/341052;v09560/102345/102345 v12559/235104/430152 v12802/301254/123054 v12935/3\
    25014/341052;v09586/102345/102345 v12578/325014/341052 v12766/401253/123504 v12947/425013/3415\
    02;v09607/102345/102345 v12573/325014/341052 v12806/325014/341052 v12941/325014/341052;v01398/\
    04123/02341 v02184/04312/03421;v04238/140235/203415 v05850/140235/203415 v06305/051243/023541 \
    v08768/052134/032451;v01361/04132/02431 v02131/04321/04321;v04234/051324/024351 v05846/051324/\
    024351 v06270/051243/023541 v08726/052134/032451;v01437/04123/02341 v02263/04312/03421;v04216/\
    140235/203415 v05828/140235/203415 v06347/051243/023541 v08824/052134/032451;v04222/140235/203\
    415 v05834/140235/203415 v06340/051243/023541 v08831/052134/032451;v04354/051234/023451 v06747\
    /051234/023451 v06747/051243/023541 v09278/052134/032451;v04342/051324/024351 v06689/051324/02\
    4351 v06722/051243/023541 v09237/052134/032451;v04366/051234/023451 v06773/051234/023451 v0677\
    9/051243/023541 v09311/052134/032451;v02546/30124/12304 v02752/32401/34102;v05428/210345/21034\
    5 v08267/420135/231405 v09527/320145/231045 v09848/421035/321405;v02542/41302/31420 v02676/234\
    10/43012;v05435/210345/210345 v08260/420135/231405 v09527/421035/321405 v09841/421035/321405;v\
    02535/21034/21034 v02739/32401/34102;v05416/210345/210345 v08234/420135/231405 v09513/320145/2\
    31045 v09827/421035/321405"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Slice0 : ∀ j : Fin (indexSliceWidth 32 (0 : Fin ((32 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) j)) := by
  decide +kernel

theorem Row002From000Slice1 : ∀ j : Fin (indexSliceWidth 32 (1 : Fin ((32 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) j)) := by
  decide +kernel

theorem Row002From000Tail : ∀ j : Fin 32, Row002From000Claim (indexAfter (n := 34) 2 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row002From000Slice0
  · exact Row002From000Slice1

theorem Row002From000Check : ∀ j : Fin 34, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 34) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v01372 v02149;v01309 v02065;v01388 v02181;v02717 v03055;v02738 v03000;v02586 v02882;v0\
      2675 v02979;v05588 v06515 v09673 v10254;v02685 v02989;v05595 v06529 v09692 v10264;v0721\
      5 v12335 v09946 v12710;v07240 v12353 v09960 v12717;v07226 v12341 v09911 v12678;v07221 v1\
      2348 v09820 v12607;v07233 v12365 v09974 v12728;v02521 v02773;v05466 v08332 v09600 v10044\
      \x3bv02530 v02697;v05471 v08325 v09607 v10037;v02546 v02752;v05428 v08267 v09560 v10002;\
      v05454 v08291 v09586 v10023;v07564 v10307 v10307 v11230;v07570 v10281 v10314 v11209;v075\
      81 v10326 v10333 v11236;v01379 v02152;v04245 v05864 v06298 v08761;v01319 v02068;v04222 v\
      05834 v06263 v08719;v01398 v02184;v04238 v05850 v06319 v08789"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v01372/40123/12340 v02149/40312/13420;v01309/40132/12430 v02065/40321/14320;v01388/40132/12\
    430 v02181/40321/14320;v02717/40231/14230 v03055/41320/41320;v02738/40231/14230 v03000/32410/4\
    3102;v02586/40231/14230 v02882/41320/41320;v02675/41320/41320 v02979/41320/41320;v05588/402315\
    /142305 v06515/403215/143205 v09673/503214/143250 v10254/503214/143250;v02685/41320/41320 v029\
    89/41320/41320;v05595/402315/142305 v06529/403215/143205 v09692/403125/134205 v10264/514203/41\
    3520;v07215/201453/120534 v12335/104235/103425 v09946/502341/152340 v12710/504231/153420;v0724\
    0/201453/120534 v12353/104235/103425 v09960/502341/152340 v12717/504231/153420;v07226/201543/1\
    20543 v12341/104325/104325 v09911/502341/152340 v12678/504231/153420;v07221/201453/120534 v123\
    48/104235/103425 v09820/502341/152340 v12607/504231/153420;v07233/201543/120543 v12365/104325/\
    104325 v09974/502341/152340 v12728/504231/153420;v02521/03124/02314 v02773/23401/34012;v05466/\
    120345/201345 v08332/240135/230415 v09600/230145/230145 v10044/241035/320415;v02530/04213/0324\
    1 v02697/32410/43102;v05471/120345/201345 v08325/420315/241305 v09607/230145/230145 v10037/241\
    035/320415;v02546/30142/12403 v02752/32410/43102;v05428/210435/210435 v08267/420315/241305 v09\
    560/230145/230145 v10002/241035/320415;v05454/120345/201345 v08291/240135/230415 v09586/230145\
    /230145 v10023/241035/320415;v07564/031245/023145 v10307/041235/023415 v10307/041253/023514 v1\
    1230/152034/302451;v07570/031245/023145 v10281/041235/023415 v10314/041253/023514 v11209/15203\
    4/302451;v07581/031245/023145 v10326/041235/023415 v10333/041253/023514 v11236/152034/302451;v\
    01379/40123/12340 v02152/40312/13420;v04245/501234/123450 v05864/501234/123450 v06298/501243/1\
    23540 v08761/502134/132450;v01319/40132/12430 v02068/40321/14320;v04222/501324/124350 v05834/5\
    01324/124350 v06263/501243/123540 v08719/502134/132450;v01398/40132/12430 v02184/40321/14320;v\
    04238/410325/214305 v05850/410325/214305 v06319/501243/123540 v08789/502134/132450"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Slice0 : ∀ j : Fin (indexSliceWidth 31 (0 : Fin ((31 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) j)) := by
  decide +kernel

theorem Row003From000Slice1 : ∀ j : Fin (indexSliceWidth 31 (1 : Fin ((31 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) j)) := by
  decide +kernel

theorem Row003From000Tail : ∀ j : Fin 31, Row003From000Claim (indexAfter (n := 34) 3 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row003From000Slice0
  · exact Row003From000Slice1

theorem Row003From000Check : ∀ j : Fin 34, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 34) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01293 v02049;v01351 v02128;v02641 v03034;v02675 v02958;v02565 v02861;v02662 v02958;v0555\
    3 v06473 v09631 v10233;v02669 v02968;v05560 v06487 v09652 v10240;v07226 v12341 v09869 v12657;v\
    07269 v12383 v09883 v12664;v07252 v12378 v09862 v12650;v07226 v12341 v09806 v12593;v07263 v124\
    01 v09897 v12664;v02530 v02697;v05471 v08325 v09567 v09939;v02540 v02663;v05485 v08320 v09560 \
    v09932;v02542 v02676;v05435 v08260 v09548 v09918;v05459 v08284 v09553 v09925;v07588 v10347 v10\
    347 v11183;v07616 v10300 v10333 v11176;v07616 v10392 v10406 v11189;v01319 v02068;v04222 v0583\
    4 v06221 v08670;v01300 v02052;v04216 v05828 v06214 v08663;v01361 v02131;v04234 v05846 v06242 v\
    08698"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v01293/40123/12340 v02049/40312/13420;v01351/40123/12340 v02128/40312/13420;v02641/40\
      231/14230 v03034/41320/41320;v02675/40231/14230 v02958/32410/43102;v02565/40231/14230 v0\
      2861/41320/41320;v02662/40231/14230 v02958/41320/41320;v05553/402315/142305 v06473/40321\
      5/143205 v09631/403125/134205 v10233/403125/134205;v02669/41320/41320 v02968/41320/41320\
      \x3bv05560/402315/142305 v06487/403215/143205 v09652/403125/134205 v10240/403125/134205;\
      v07226/201453/120534 v12341/104235/103425 v09869/502341/152340 v12657/504231/153420;v072\
      69/201453/120534 v12383/104235/103425 v09883/502341/152340 v12664/504231/153420;v07252/2\
      01453/120534 v12378/104235/103425 v09862/502341/152340 v12650/504231/153420;v07226/30145\
      2/125034 v12341/504231/153420 v09806/502341/152340 v12593/504231/153420;v07263/201453/12\
      0534 v12401/104235/103425 v09897/502341/152340 v12664/425013/341502;v02530/40231/14230 v\
      02697/23401/34012;v05471/210435/210435 v08325/240135/230415 v09567/241035/320415 v09939/\
      241035/320415;v02540/23401/34012 v02663/23401/34012;v05485/120345/201345 v08320/240135/2\
      30415 v09560/241035/320415 v09932/241035/320415;v02542/41320/41320 v02676/23401/34012;v0\
      5435/210435/210435 v08260/420315/241305 v09548/230145/230145 v09918/241035/320415;v05459\
      /210435/210435 v08284/240135/230415 v09553/241035/320415 v09925/241035/320415;v07588/031\
      245/023145 v10347/041235/023415 v10347/041253/023514 v11183/152034/302451;v07616/031245/\
      023145 v10300/052134/032451 v10333/052143/032541 v11176/152034/302451;v07616/120345/2013\
      45 v10392/041235/023415 v10406/041253/023514 v11189/152034/302451;v01319/40123/12340 v02\
      068/40312/13420;v04222/501234/123450 v05834/501234/123450 v06221/501243/123540 v08670/50\
      2134/132450;v01300/40123/12340 v02052/40312/13420;v04216/501234/123450 v05828/501234/123\
      450 v06214/501243/123540 v08663/502134/132450;v01361/40123/12340 v02131/40312/13420;v042\
      34/501234/123450 v05846/501234/123450 v06242/501243/123540 v08698/502134/132450"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Slice0 : ∀ j : Fin (indexSliceWidth 30 (0 : Fin ((30 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) j)) := by
  decide +kernel

theorem Row004From000Slice1 : ∀ j : Fin (indexSliceWidth 30 (1 : Fin ((30 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) j)) := by
  decide +kernel

theorem Row004From000Tail : ∀ j : Fin 30, Row004From000Claim (indexAfter (n := 34) 4 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row004From000Slice0
  · exact Row004From000Slice1

theorem Row004From000Check : ∀ j : Fin 34, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 34) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v01430 v02260;v02751 v03076;v02751 v02979;v02607 v02903;v02696 v03000;v05637 v06578 \
      v09692 v10264;v02706 v03010;v05658 v06627 v09720 v10271;v07233 v12365 v09967 v12724;v072\
      86 v12417 v10016 v12728;v07263 v12401 v09932 v12696;v07233 v12365 v09841 v12632;v07281 v\
      12440 v10037 v12717;v02546 v02752;v05428 v08267 v09527 v09848;v02542 v02676;v05435 v0826\
      0 v09527 v09841;v02535 v02739;v05416 v08234 v09513 v09827;v05421 v08239 v09520 v09834;v0\
      7577 v10319 v10319 v11102;v07581 v10288 v10319 v11095;v07570 v10359 v10366 v11108;v0139\
      8 v02184;v04238 v05850 v06305 v08768;v01361 v02131;v04234 v05846 v06270 v08726;v01437 v0\
      2263;v04216 v05828 v06347 v08824"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v01430/40123/12340 v02260/40312/13420;v02751/40231/14230 v03076/41320/41320;v02751/41320/\
    41320 v02979/32410/43102;v02607/40231/14230 v02903/41320/41320;v02696/41320/41320 v03000/41320\
    /41320;v05637/402315/142305 v06578/403215/143205 v09692/503214/143250 v10264/314025/314025;v02\
    706/41320/41320 v03010/41320/41320;v05658/402315/142305 v06627/403215/143205 v09720/503214/143\
    250 v10271/514203/413520;v07233/201453/120534 v12365/104235/103425 v09967/502341/152340 v12724\
    /425013/341502;v07286/201453/120534 v12417/104235/103425 v10016/502341/152340 v12728/425013/34\
    1502;v07263/201543/120543 v12401/104325/104325 v09932/502341/152340 v12696/504231/153420;v0723\
    3/301452/125034 v12365/504231/153420 v09841/502341/152340 v12632/504231/153420;v07281/201453/1\
    20534 v12440/104235/103425 v10037/502341/152340 v12717/425013/341502;v02546/03124/02314 v02752\
    /23401/34012;v05428/120345/201345 v08267/240135/230415 v09527/230145/230145 v09848/241035/3204\
    15;v02542/14302/30421 v02676/32410/43102;v05435/120345/201345 v08260/240135/230415 v09527/2410\
    35/320415 v09841/241035/320415;v02535/12034/20134 v02739/23401/34012;v05416/120345/201345 v082\
    34/240135/230415 v09513/230145/230145 v09827/241035/320415;v05421/120345/201345 v08239/240135/\
    230415 v09520/230145/230145 v09834/241035/320415;v07577/120345/201345 v10319/041235/023415 v10\
    319/041253/023514 v11102/152034/302451;v07581/120345/201345 v10288/052134/032451 v10319/052143\
    /032541 v11095/152034/302451;v07570/120345/201345 v10359/041235/023415 v10366/041253/023514 v1\
    1108/152034/302451;v01398/40123/12340 v02184/40312/13420;v04238/410235/213405 v05850/410235/21\
    3405 v06305/501243/123540 v08768/502134/132450;v01361/40132/12430 v02131/40321/14320;v04234/50\
    1324/124350 v05846/501324/124350 v06270/501243/123540 v08726/502134/132450;v01437/40123/12340 \
    v02263/40312/13420;v04216/410235/213405 v05828/410235/213405 v06347/501243/123540 v08824/50213\
    4/132450"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Slice0 : ∀ j : Fin (indexSliceWidth 29 (0 : Fin ((29 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) j)) := by
  decide +kernel

theorem Row005From000Slice1 : ∀ j : Fin (indexSliceWidth 29 (1 : Fin ((29 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) j)) := by
  decide +kernel

theorem Row005From000Tail : ∀ j : Fin 29, Row005From000Claim (indexAfter (n := 34) 5 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row005From000Slice0
  · exact Row005From000Slice1

theorem Row005From000Check : ∀ j : Fin 34, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 34) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v03246 v03492;v08398 v08976 v10663 v10898;v032\
    49 v03495;v08411 v08995 v10677 v10910;v09799 v12586 v13055 v13363;v09834 v12621 v13098 v13376;\
    v09813 v12600 v13068 v13331;v09820 v12607 v13062 v13370;v09848 v12639 v13082 v13350;v02723 v03\
    058;v06361 v08901 v09732 v10204;v02647 v03037;v06368 v08894 v09713 v10185;v02757 v03077;v0627\
    7 v08754 v09725 v10197;v06312 v08796 v09739 v10211;v07749 v10579 v10579 v11455;v07755 v10488 v\
    10537 v11434;v07768 v10607 v10614 v11461;v02723 v03058;v06361 v08901 v09732 v10204;v02647 v030\
    37;v06368 v08894 v09713 v10185;v02757 v03077;v06277 v08754 v09725 v10197"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v03262/23401/34012 v03508/23401/34012;v03197/23410/43012 v03443/23410/43012;v03197/32410\
    /43102 v03443/32410/43102;v03246/23410/43012 v03492/23410/43012;v08398/304125/134025 v08976/30\
    4125/134025 v10663/314025/314025 v10898/314025/314025;v03249/23410/43012 v03495/23410/43012;v0\
    8411/304215/143025 v08995/304215/143025 v10677/314025/314025 v10910/314025/314025;v09799/10234\
    5/102345 v12586/104235/103425 v13055/301254/123054 v13363/325014/341052;v09834/102345/102345 v\
    12621/104235/103425 v13098/301254/123054 v13376/325014/341052;v09813/102345/102345 v12600/1042\
    35/103425 v13068/301254/123054 v13331/325014/341052;v09820/102345/102345 v12607/104235/103425 \
    v13062/301254/123054 v13370/325014/341052;v09848/102345/102345 v12639/104235/103425 v13082/301\
    254/123054 v13350/325014/341052;v02723/04213/03241 v03058/14302/30421;v06361/130245/203145 v08\
    901/240135/230415 v09732/152034/302451 v10204/152034/302451;v02647/04213/03241 v03037/14302/30\
    421;v06368/130245/203145 v08894/240135/230415 v09713/152034/302451 v10185/152034/302451;v02757\
    /04213/03241 v03077/23401/34012;v06277/130245/203145 v08754/240135/230415 v09725/241035/32041\
    5 v10197/241035/320415;v06312/130245/203145 v08796/240135/230415 v09739/152034/302451 v10211/1\
    52034/302451;v07749/031245/023145 v10579/052134/032451 v10579/052143/032541 v11455/152034/3024\
    51;v07755/031245/023145 v10488/052134/032451 v10537/052143/032541 v11434/152034/302451;v07768/\
    031245/023145 v10607/052134/032451 v10614/052143/032541 v11461/152034/302451;v02723/40213/1324\
    0 v03058/41302/31420;v06361/310245/213045 v08901/420135/231405 v09732/512034/312450 v10204/512\
    034/312450;v02647/40213/13240 v03037/41302/31420;v06368/310245/213045 v08894/420135/231405 v09\
    713/512034/312450 v10185/512034/312450;v02757/40213/13240 v03077/32401/34102;v06277/310245/213\
    045 v08754/420135/231405 v09725/421035/321405 v10197/421035/321405"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Slice0 : ∀ j : Fin (indexSliceWidth 28 (0 : Fin ((28 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) j)) := by
  decide +kernel

theorem Row006From000Slice1 : ∀ j : Fin (indexSliceWidth 28 (1 : Fin ((28 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) j)) := by
  decide +kernel

theorem Row006From000Tail : ∀ j : Fin 28, Row006From000Claim (indexAfter (n := 34) 6 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row006From000Slice0
  · exact Row006From000Slice1

theorem Row006From000Check : ∀ j : Fin 34, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 34) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v03147 v03393;v03163 v03409;v03176 v03422;v08424 v09014 v10509 v10818;v03179 v03425;v08\
    458 v09068 v10523 v10818;v09827 v12614 v13089 v13267;v09988 v12703 v13098 v13281;v09918 v1268\
    5 v13075 v13253;v09953 v12696 v13094 v13274;v10002 v12689 v13082 v13260;v02592 v02885;v06340 v\
    08831 v09645 v10091;v02571 v02864;v06347 v08824 v09638 v10084;v02610 v02906;v06270 v08726 v096\
    52 v10098;v06305 v08768 v09659 v10105;v07717 v10432 v10432 v11288;v07723 v10418 v10425 v11281;\
    v07736 v10460 v10467 v11294;v02741 v03001;v06375 v08880 v09699 v10171;v02681 v02959;v06389 v08\
    873 v09692 v10164;v02754 v02980;v06291 v08740 v09678 v10150"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v03147/23401/34012 v03393/23401/34012;v03163/23401/34012 v03409/23401/34012;v03176\
      /23401/34012 v03422/23401/34012;v08424/304125/134025 v09014/304125/134025 v10509/314025/\
      314025 v10818/314025/314025;v03179/23401/34012 v03425/23401/34012;v08458/304125/134025 v\
      09068/304125/134025 v10523/314025/314025 v10818/325014/341052;v09827/102345/102345 v1261\
      4/104235/103425 v13089/325014/341052 v13267/325014/341052;v09988/102345/102345 v12703/32\
      5014/341052 v13098/325014/341052 v13281/325014/341052;v09918/102345/102345 v12685/325014\
      /341052 v13075/325014/341052 v13253/325014/341052;v09953/102345/102345 v12696/325014/341\
      052 v13094/325014/341052 v13274/325014/341052;v10002/102345/102345 v12689/325014/341052 \
      v13082/325014/341052 v13260/325014/341052;v02592/04213/03241 v02885/14302/30421;v06340/1\
      30245/203145 v08831/240135/230415 v09645/152034/302451 v10091/152034/302451;v02571/04213\
      /03241 v02864/14302/30421;v06347/130245/203145 v08824/240135/230415 v09638/152034/30245\
      1 v10084/152034/302451;v02610/14302/30421 v02906/14302/30421;v06270/130245/203145 v08726\
      /240135/230415 v09652/152034/302451 v10098/152034/302451;v06305/130245/203145 v08768/240\
      135/230415 v09659/152034/302451 v10105/152034/302451;v07717/031245/023145 v10432/052134/\
      032451 v10432/052143/032541 v11288/152034/302451;v07723/031245/023145 v10418/052134/0324\
      51 v10425/052143/032541 v11281/152034/302451;v07736/031245/023145 v10460/052134/032451 v\
      10467/052143/032541 v11294/152034/302451;v02741/41302/31420 v03001/32401/34102;v06375/31\
      0245/213045 v08880/420135/231405 v09699/421035/321405 v10171/421035/321405;v02681/40213/\
      13240 v02959/32401/34102;v06389/310245/213045 v08873/420135/231405 v09692/421035/321405 \
      v10164/421035/321405;v02754/41302/31420 v02980/32401/34102;v06291/310245/213045 v08740/4\
      20135/231405 v09678/421035/321405 v10150/421035/321405"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Slice0 : ∀ j : Fin (indexSliceWidth 27 (0 : Fin ((27 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) j)) := by
  decide +kernel

theorem Row007From000Slice1 : ∀ j : Fin (indexSliceWidth 27 (1 : Fin ((27 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) j)) := by
  decide +kernel

theorem Row007From000Tail : ∀ j : Fin 27, Row007From000Claim (indexAfter (n := 34) 7 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row007From000Slice0
  · exact Row007From000Slice1

theorem Row007From000Check : ∀ j : Fin 34, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 34) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03176 v03422;v08357 v08928 v10453 v10773;v03182 v03428;v08385 v08963 v1\
    0467 v10787;v09806 v12593 v13034 v13220;v09883 v12664 v13051 v13227;v09862 v12650 v13041 v1320\
    8;v09869 v12657 v13034 v13220;v09897 v12664 v13047 v13214;v02741 v03001;v06375 v08880 v09699 v\
    10171;v02681 v02959;v06389 v08873 v09692 v10164;v02754 v02980;v06291 v08740 v09678 v10150;v063\
    26 v08782 v09685 v10157;v07775 v10600 v10600 v11408;v07815 v10509 v10558 v11401;v07854 v10691 \
    v10698 v11414;v02592 v02885;v06340 v08831 v09645 v10091;v02571 v02864;v06347 v08824 v09638 v10\
    084;v02610 v02906;v06270 v08726 v09652 v10098"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v03147/32401/34102 v03393/32401/34102;v03176/32401/34102 v03422/32401/34102;v08357/304\
    125/134025 v08928/304125/134025 v10453/314025/314025 v10773/314025/314025;v03182/32401/34102 v\
    03428/32401/34102;v08385/304125/134025 v08963/304125/134025 v10467/314025/314025 v10787/314025\
    /314025;v09806/102345/102345 v12593/104235/103425 v13034/301254/123054 v13220/325014/341052;v0\
    9883/102345/102345 v12664/104235/103425 v13051/325014/341052 v13227/325014/341052;v09862/10234\
    5/102345 v12650/104235/103425 v13041/301254/123054 v13208/325014/341052;v09869/102345/102345 v\
    12657/104235/103425 v13034/401253/123504 v13220/425013/341502;v09897/102345/102345 v12664/3250\
    14/341052 v13047/325014/341052 v13214/325014/341052;v02741/14302/30421 v03001/23401/34012;v063\
    75/130245/203145 v08880/240135/230415 v09699/241035/320415 v10171/241035/320415;v02681/04213/0\
    3241 v02959/23401/34012;v06389/130245/203145 v08873/240135/230415 v09692/241035/320415 v10164/\
    241035/320415;v02754/14302/30421 v02980/23401/34012;v06291/130245/203145 v08740/240135/230415 \
    v09678/241035/320415 v10150/241035/320415;v06326/130245/203145 v08782/240135/230415 v09685/241\
    035/320415 v10157/241035/320415;v07775/031245/023145 v10600/052134/032451 v10600/052143/03254\
    1 v11408/152034/302451;v07815/031245/023145 v10509/052134/032451 v10558/052143/032541 v11401/1\
    52034/302451;v07854/031245/023145 v10691/052134/032451 v10698/052143/032541 v11414/152034/3024\
    51;v02592/40213/13240 v02885/41302/31420;v06340/310245/213045 v08831/420135/231405 v09645/5120\
    34/312450 v10091/512034/312450;v02571/40213/13240 v02864/41302/31420;v06347/310245/213045 v088\
    24/420135/231405 v09638/512034/312450 v10084/512034/312450;v02610/41302/31420 v02906/41302/314\
    20;v06270/310245/213045 v08726/420135/231405 v09652/512034/312450 v10098/512034/312450"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Slice0 : ∀ j : Fin (indexSliceWidth 26 (0 : Fin ((26 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) j)) := by
  decide +kernel

theorem Row008From000Slice1 : ∀ j : Fin (indexSliceWidth 26 (1 : Fin ((26 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) j)) := by
  decide +kernel

theorem Row008From000Tail : ∀ j : Fin 26, Row008From000Claim (indexAfter (n := 34) 8 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row008From000Slice0
  · exact Row008From000Slice1

theorem Row008From000Check : ∀ j : Fin 34, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 34) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v03234 v03480;v08431 v09021 v10558 v10851;v03237 v03483;v08472 v09082 v10572 v10\
      865;v09841 v12632 v13075 v13306;v10016 v12728 v13121 v13313;v09932 v12696 v13111 v13294;\
      v09967 v12724 v13075 v13306;v10037 v12717 v13115 v13300;v02678 v02982;v06235 v08705 v096\
      59 v10105;v02665 v02961;v06242 v08698 v09652 v10098;v02699 v03003;v06214 v08663 v09638 v\
      10084;v06221 v08670 v09645 v10091;v07762 v10586 v10586 v11327;v07794 v10495 v10544 v1132\
      0;v07828 v10642 v10649 v11333;v02678 v02982;v06235 v08705 v09659 v10105;v02665 v02961;v0\
      6242 v08698 v09652 v10098;v02699 v03003;v06214 v08663 v09638 v10084"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v03234/23401/34012 v03480/23401/34012;v08431/304125/134025 v09021/304125/134025 v1055\
    8/314025/314025 v10851/314025/314025;v03237/23401/34012 v03483/23401/34012;v08472/304125/13402\
    5 v09082/304125/134025 v10572/314025/314025 v10865/314025/314025;v09841/102345/102345 v12632/1\
    04235/103425 v13075/301254/123054 v13306/325014/341052;v10016/102345/102345 v12728/325014/3410\
    52 v13121/325014/341052 v13313/325014/341052;v09932/102345/102345 v12696/104235/103425 v13111/\
    325014/341052 v13294/325014/341052;v09967/102345/102345 v12724/325014/341052 v13075/401253/123\
    504 v13306/425013/341502;v10037/102345/102345 v12717/325014/341052 v13115/325014/341052 v13300\
    /325014/341052;v02678/14302/30421 v02982/14302/30421;v06235/130245/203145 v08705/240135/23041\
    5 v09659/241035/320415 v10105/241035/320415;v02665/14302/30421 v02961/14302/30421;v06242/13024\
    5/203145 v08698/240135/230415 v09652/241035/320415 v10098/241035/320415;v02699/14302/30421 v03\
    003/14302/30421;v06214/130245/203145 v08663/240135/230415 v09638/241035/320415 v10084/241035/3\
    20415;v06221/130245/203145 v08670/240135/230415 v09645/241035/320415 v10091/241035/320415;v077\
    62/031245/023145 v10586/052134/032451 v10586/052143/032541 v11327/152034/302451;v07794/031245/\
    023145 v10495/052134/032451 v10544/052143/032541 v11320/152034/302451;v07828/031245/023145 v10\
    642/052134/032451 v10649/052143/032541 v11333/152034/302451;v02678/41302/31420 v02982/41302/31\
    420;v06235/310245/213045 v08705/420135/231405 v09659/421035/321405 v10105/421035/321405;v02665\
    /41302/31420 v02961/41302/31420;v06242/310245/213045 v08698/420135/231405 v09652/421035/32140\
    5 v10098/421035/321405;v02699/41302/31420 v03003/41302/31420;v06214/310245/213045 v08663/42013\
    5/231405 v09638/421035/321405 v10084/421035/321405"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Slice0 : ∀ j : Fin (indexSliceWidth 25 (0 : Fin ((25 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) j)) := by
  decide +kernel

theorem Row009From000Slice1 : ∀ j : Fin (indexSliceWidth 25 (1 : Fin ((25 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) j)) := by
  decide +kernel

theorem Row009From000Tail : ∀ j : Fin 25, Row009From000Claim (indexAfter (n := 34) 9 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row009From000Slice0
  · exact Row009From000Slice1

theorem Row009From000Check : ∀ j : Fin 34, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 34) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v17711 v17838 v19171 v19691 v19171 v19691 v21148 v21271 v32546 v32581 v32765 v3\
      2843 v32765 v32843 v33969 v34020;v08437 v09027 v10563 v10856;v17713 v17841 v19182 v1970\
      4 v19173 v19694 v21153 v21273 v32542 v32577 v32761 v32839 v32742 v32820 v33965 v34016;v1\
      8302 v22275 v22407 v24383 v27568 v28381 v31682 v31722 v27656 v32296 v28732 v32808 v3882\
      7 v38870 v39023 v39114;v18330 v22307 v22423 v24395 v27593 v28410 v31690 v31729 v27670 v3\
      2304 v28749 v32818 v38829 v38872 v39025 v39116;v18317 v22292 v22414 v24375 v27559 v2837\
      1 v31655 v31704 v27663 v32288 v28740 v32799 v38804 v38847 v39000 v39091;v18323 v22299 v2\
      2407 v24383 v27583 v28398 v31682 v31722 v27639 v32269 v28713 v32778 v38824 v38867 v3901\
      8 v39109;v18332 v22310 v22421 v24394 v27590 v28407 v31663 v31712 v27673 v32309 v28752 v3\
      2823 v38820 v38863 v39013 v39104;v08243 v08721 v10382 v10713;v18454 v22532 v25748 v2655\
      3 v26086 v28176 v32622 v32754 v28460 v38267 v37039 v38808 v33312 v39143 v41134 v41181;v0\
      8288 v08791 v10302 v10524;v18463 v22542 v25761 v26568 v26093 v28158 v32601 v32733 v2846\
      9 v38279 v37054 v38822 v33313 v39142 v41133 v41164;v08293 v08798 v10335 v10615;v18443 v2\
      2534 v25757 v26566 v26065 v28141 v32592 v32724 v28454 v38268 v37053 v38821 v33309 v3913\
      7 v41131 v41162;v18449 v22539 v25758 v26567 v26080 v28182 v32631 v32763 v28447 v38275 v3\
      7042 v38810 v33310 v39138 v41132 v41183;v20039 v28143 v28143 v34895 v29706 v37106 v3916\
      2 v39318 v29706 v39162 v37106 v39318 v36145 v42118 v42118 v42387;v20052 v28160 v28167 v3\
      4900 v29715 v37096 v39128 v39284 v29730 v39172 v37120 v39328 v36150 v42105 v42111 v42357\
      \x3bv20060 v28178 v28182 v34903 v29736 v37102 v39138 v39294 v29745 v39173 v37126 v39329 \
      v36157 v42122 v42129 v42373;v05592 v06518 v09675 v10256;v16943 v18530 v18651 v19570 v242\
      32 v26451 v28297 v28419 v24896 v28498 v27311 v29159 v32618 v37063 v37232 v37374;v05557 v\
      06476 v09634 v10236;v16949 v18523 v18644 v19562 v24228 v26446 v28288 v28413 v24897 v2848\
      9 v27310 v29149 v32619 v37062 v37231 v37367;v05641 v06581 v09695 v10266;v16956 v18538 v1\
      8662 v19582 v24218 v26434 v28300 v28420 v24900 v28504 v27316 v29166 v32599 v37067 v3723\
      7 v37376"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v17711/3041526/1350246 v17838/3041526/1350246 v19171/3041625/1350264 v19691/3041625/\
    1350264 v19171/3042516/1530246 v19691/3042516/1530246 v21148/3042615/1530264 v21271/3042615/15\
    30264 v32546/5260314/3514602 v32581/5260314/3514602 v32765/5260413/3516402 v32843/5260413/3516\
    402 v32765/5261304/5314602 v32843/5261304/5314602 v33969/5261403/5316402 v34020/5261403/531640\
    2;v08437/304251/153024 v09027/304251/153024 v10563/314250/513024 v10856/314250/513024;v17713/3\
    042516/1530246 v17841/3042516/1530246 v19182/3041625/1350264 v19704/3041625/1350264 v19173/304\
    2516/1530246 v19694/3042516/1530246 v21153/3041526/1350246 v21273/3152604/5130624 v32542/52613\
    04/5314602 v32577/5261304/5314602 v32761/5260413/3516402 v32839/5260413/3516402 v32742/5261304\
    /5314602 v32820/5261304/5314602 v33965/5261403/5316402 v34016/5261403/5316402;v18302/1023645/1\
    023564 v22275/1042635/1035264 v22407/3012654/1230654 v24383/3051624/1350624 v27568/2043615/150\
    3264 v28381/2043615/1503264 v31682/3152604/5130624 v31722/3152604/5130624 v27656/4023651/16230\
    54 v32296/5042631/1635204 v28732/4023651/1623054 v32808/5042631/1635204 v38827/5260413/351640\
    2 v38870/5260413/3516402 v39023/5260413/3516402 v39114/5260413/3516402;v18330/1023645/1023564 \
    v22307/1042635/1035264 v22423/3012654/1230654 v24395/3051624/1350624 v27593/2043615/1503264 v2\
    8410/2043615/1503264 v31690/3152604/5130624 v31729/3152604/5130624 v27670/4023651/1623054 v323\
    04/5042631/1635204 v28749/4023651/1623054 v32818/5042631/1635204 v38829/5260413/3516402 v38872\
    /5260413/3516402 v39025/5260413/3516402 v39116/5260413/3516402;v18317/1023645/1023564 v22292/1\
    042635/1035264 v22414/3012654/1230654 v24375/3051624/1350624 v27559/2043615/1503264 v28371/204\
    3615/1503264 v31655/3152604/5130624 v31704/3152604/5130624 v27663/4023651/1623054 v32288/50426\
    31/1635204 v28740/4023651/1623054 v32799/5042631/1635204 v38804/4261503/5316042 v38847/4261503\
    /5316042 v39000/5260413/3516402 v39091/5260413/3516402;v18323/1023645/1023564 v22299/1042635/1\
    035264 v22407/4012653/1236054 v24383/4051623/1356024 v27583/2043615/1503264 v28398/2043615/150\
    3264 v31682/4152603/5136024 v31722/4152603/5136024 v27639/4023651/1623054 v32269/5042631/16352\
    04 v28713/4023651/1623054 v32778/5042631/1635204 v38824/5260413/3516402 v38867/5260413/351640\
    2 v39018/5260413/3516402 v39109/5260413/3516402;v18332/1023645/1023564 v22310/1042635/1035264 \
    v22421/3012654/1230654 v24394/3051624/1350624 v27590/2043615/1503264 v28407/2043615/1503264 v3\
    1663/3152604/5130624 v31712/3152604/5130624 v27673/4023651/1623054 v32309/5042631/1635204 v287\
    52/4023651/1623054 v32823/5042631/1635204 v38820/4261503/5316042 v38863/4261503/5316042 v39013\
    /5260413/3516402 v39104/5260413/3516402;v08243/102354/102354 v08721/304152/135024 v10382/31425\
    0/513024 v10713/325140/531042;v18454/2103546/2103546 v22532/4012635/1235064 v25748/3012645/123\
    0564 v26553/4021635/1325064 v26086/2105436/2105436 v28176/4123605/5123064 v32622/5132604/51326\
    04 v32754/5132604/5132604 v28460/1304265/2041365 v38267/5042631/1635204 v37039/3024651/162035\
    4 v38808/5042631/1635204 v33312/2413056/4203156 v39143/3512046/4230516 v41134/3521046/4320516 \
    v41181/6251403/5316420;v08288/102354/102354 v08791/304152/135024 v10302/314250/513024 v10524/3\
    25140/531042;v18463/2103546/2103546 v22542/4012635/1235064 v25761/3012645/1230564 v26568/40216\
    35/1325064 v26093/2105436/2105436 v28158/4123605/5123064 v32601/5132604/5132604 v32733/5132604\
    /5132604 v28469/1304265/2041365 v38279/5042631/1635204 v37054/0314562/0261345 v38822/5042631/1\
    635204 v33313/2413056/4203156 v39142/3512046/4230516 v41133/3521046/4320516 v41164/5361402/536\
    1402;v08293/304152/135024 v08798/304152/135024 v10335/314250/513024 v10615/325140/531042;v1844\
    3/2103546/2103546 v22534/3102546/2130546 v25757/3012645/1230564 v26566/4021635/1325064 v26065/\
    2105436/2105436 v28141/4123605/5123064 v32592/5132604/5132604 v32724/5132604/5132604 v28454/13\
    04265/2041365 v38268/3402156/2430156 v37053/1204563/2016345 v38821/5042631/1635204 v33309/2413\
    056/4203156 v39137/3512046/4230516 v41131/3521046/4320516 v41162/6251403/5316420;v18449/210354\
    6/2103546 v22539/4012635/1235064 v25758/3012645/1230564 v26567/4021635/1325064 v26080/2105436/\
    2105436 v28182/4123605/5123064 v32631/5132604/5132604 v32763/5132604/5132604 v28447/1304265/20\
    41365 v38275/3402156/2430156 v37042/2134650/6102354 v38810/4152630/6135024 v33310/2413056/4203\
    156 v39138/3512046/4230516 v41132/3521046/4320516 v41183/6251403/5316420;v20039/0213456/021345\
    6 v28143/0213546/0213546 v28143/0213564/0213645 v34895/1320456/3021456 v29706/0215346/0214536 \
    v37106/0314526/0251346 v39162/4152603/5136024 v39318/4152603/5136024 v29706/0215364/0214635 v3\
    9162/4152630/6135024 v37106/0314562/0261345 v39318/4152630/6135024 v36145/0314256/0241356 v421\
    18/0632145/0432561 v42118/0632154/0432651 v42387/4362501/5631042;v20052/0213456/0213456 v28160\
    /0213546/0213546 v28167/0213564/0213645 v34900/1320456/3021456 v29715/0215346/0214536 v37096/2\
    134605/5102364 v39128/4152603/5136024 v39284/4152603/5136024 v29730/0215364/0214635 v39172/415\
    2630/6135024 v37120/0314562/0261345 v39328/4152630/6135024 v36150/0423156/0423156 v42105/06321\
    45/0432561 v42111/0632154/0432651 v42357/4362501/5631042;v20060/0213456/0213456 v28178/0213546\
    /0213546 v28182/0213564/0213645 v34903/1320456/3021456 v29736/0215346/0214536 v37102/2134605/5\
    102364 v39138/4152603/5136024 v39294/4152603/5136024 v29745/0215364/0214635 v39173/4152630/613\
    5024 v37126/2134650/6102354 v39329/4152630/6135024 v36157/0423156/0423156 v42122/4362501/56310\
    42 v42129/4362510/6531042 v42373/4362501/5631042;v05592/402153/132504 v06518/403152/135204 v09\
    675/503142/135240 v10256/503142/135240;v16943/3012645/1230564 v18530/4012635/1235064 v18651/50\
    21643/1326504 v19570/5021634/1325604 v24232/5102436/2135406 v26451/5102436/2135406 v28297/6031\
    524/1352640 v28419/6120435/3125460 v24896/5012463/1236405 v28498/6031542/1362540 v27311/602145\
    3/1326450 v29159/6031542/1362540 v32618/4203156/2413056 v37063/6021345/1324560 v37232/6021354/\
    1324650 v37374/6150423/3156420;v05557/402153/132504 v06476/403152/135204 v09634/403251/153204 \
    v10236/403251/153204;v16949/3012645/1230564 v18523/4012635/1235064 v18644/5021643/1326504 v195\
    62/5021634/1325604 v24228/4103526/2153046 v26446/4103526/2153046 v28288/6031524/1352640 v28413\
    /6120435/3125460 v24897/5012463/1236405 v28489/6031542/1362540 v27310/6021453/1326450 v29149/6\
    031542/1362540 v32619/4203156/2413056 v37062/6021345/1324560 v37231/6021354/1324650 v37367/615\
    0423/3156420;v05641/402153/132504 v06581/403152/135204 v09695/503142/135240 v10266/314250/5130\
    24;v16956/3012645/1230564 v18538/4012635/1235064 v18662/5021643/1326504 v19582/5021634/132560\
    4 v24218/4103526/2153046 v26434/4103526/2153046 v28300/6031524/1352640 v28420/6120435/3125460 \
    v24900/5012463/1236405 v28504/6031542/1362540 v27316/6021453/1326450 v29166/6031542/1362540 v3\
    2599/4203156/2413056 v37067/6021345/1324560 v37237/6021354/1324650 v37376/6150423/3156420"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1 = true

theorem Row010From000Slice0 : ∀ j : Fin (indexSliceWidth 24 (0 : Fin ((24 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) j)) := by
  decide +kernel

theorem Row010From000Slice1 : ∀ j : Fin (indexSliceWidth 24 (1 : Fin ((24 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) j)) := by
  decide +kernel

theorem Row010From000Tail : ∀ j : Fin 24, Row010From000Claim (indexAfter (n := 34) 10 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row010From000Slice0
  · exact Row010From000Slice1

theorem Row010From000Check : ∀ j : Fin 34, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 34) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v03239 v03485;v08477 v09087 v10577 v10870;v09847 v12638 v13081 v13310;v10022 v1273\
    2 v13124 v13316;v09938 v12702 v13114 v13297;v09973 v12727 v13081 v13310;v10043 v12721 v13118 v\
    13303;v02679 v02983;v06238 v08707 v09661 v10107;v02666 v02962;v06245 v08700 v09654 v10100;v027\
    00 v03004;v06217 v08665 v09640 v10086;v06224 v08672 v09647 v10093;v07764 v10587 v10587 v11328;\
    v07797 v10496 v10545 v11321;v07831 v10643 v10650 v11334;v02687 v02991;v06240 v08709 v09663 v10\
    109;v02671 v02970;v06247 v08702 v09656 v10102;v02708 v03012;v06219 v08667 v09642 v10088"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v03239/23401/34012 v03485/23401/34012;v08477/304125/134025 v09087/304125/134025 v10\
    577/314025/314025 v10870/314025/314025;v09847/102345/102345 v12638/104235/103425 v13081/301254\
    /123054 v13310/325014/341052;v10022/102345/102345 v12732/325014/341052 v13124/325014/341052 v1\
    3316/325014/341052;v09938/102345/102345 v12702/104235/103425 v13114/325014/341052 v13297/32501\
    4/341052;v09973/102345/102345 v12727/325014/341052 v13081/401253/123504 v13310/425013/341502;v\
    10043/102345/102345 v12721/325014/341052 v13118/325014/341052 v13303/325014/341052;v02679/1430\
    2/30421 v02983/14302/30421;v06238/130245/203145 v08707/240135/230415 v09661/241035/320415 v101\
    07/241035/320415;v02666/14302/30421 v02962/14302/30421;v06245/130245/203145 v08700/240135/2304\
    15 v09654/241035/320415 v10100/241035/320415;v02700/14302/30421 v03004/14302/30421;v06217/1302\
    45/203145 v08665/240135/230415 v09640/241035/320415 v10086/241035/320415;v06224/130245/203145 \
    v08672/240135/230415 v09647/241035/320415 v10093/241035/320415;v07764/031245/023145 v10587/052\
    134/032451 v10587/052143/032541 v11328/152034/302451;v07797/031245/023145 v10496/052134/03245\
    1 v10545/052143/032541 v11321/152034/302451;v07831/031245/023145 v10643/052134/032451 v10650/0\
    52143/032541 v11334/152034/302451;v02687/41302/31420 v02991/41302/31420;v06240/310245/213045 v\
    08709/420135/231405 v09663/421035/321405 v10109/421035/321405;v02671/41302/31420 v02970/41302/\
    31420;v06247/310245/213045 v08702/420135/231405 v09656/421035/321405 v10102/421035/321405;v027\
    08/41302/31420 v03012/41302/31420;v06219/310245/213045 v08667/420135/231405 v09642/421035/3214\
    05 v10088/421035/321405"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1 = true

theorem Row011From000Slice0 : ∀ j : Fin (indexSliceWidth 23 (0 : Fin ((23 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) j)) := by
  decide +kernel

theorem Row011From000Slice1 : ∀ j : Fin (indexSliceWidth 23 (1 : Fin ((23 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) j)) := by
  decide +kernel

theorem Row011From000Tail : ∀ j : Fin 23, Row011From000Claim (indexAfter (n := 34) 11 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row011From000Slice0
  · exact Row011From000Slice1

theorem Row011From000Check : ∀ j : Fin 34, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 34) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock054.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v17719 v17850 v19191 v19719 v19191 v19719 v21163 v21274 v32541 v32576 v32741 v3281\
    9 v32741 v32819 v33963 v34014;v18305 v22279 v22408 v24387 v27573 v28387 v31685 v31725 v27659 v\
    32300 v28736 v32813 v38820 v38863 v38993 v39084;v18338 v22318 v22427 v24408 v27608 v28431 v316\
    96 v31729 v27677 v32313 v28762 v32834 v38822 v38865 v38995 v39086;v18320 v22296 v22415 v24378 \
    v27564 v28377 v31657 v31706 v27666 v32292 v28744 v32804 v38801 v38844 v38988 v39079;v18326 v22\
    303 v22408 v24387 v27588 v28404 v31685 v31725 v27642 v32273 v28717 v32783 v38818 v38861 v3899\
    1 v39082;v18341 v22324 v22425 v24407 v27599 v28422 v31665 v31714 v27685 v32327 v28770 v32848 v\
    38817 v38860 v38990 v39081;v08264 v08742 v10394 v10692;v18434 v22526 v25749 v26554 v26072 v281\
    77 v32623 v32755 v28436 v38264 v37041 v38812 v33311 v39160 v41140 v41177;v08322 v08875 v10301 \
    v10510;v18438 v22530 v25767 v26575 v26075 v28159 v32602 v32734 v28438 v38265 v37046 v38829 v33\
    313 v39159 v41130 v41161;v08327 v08882 v10349 v10601;v18432 v22523 v25763 v26573 v26062 v2814\
    2 v32593 v32725 v28435 v38257 v37044 v38828 v33306 v39154 v41129 v41160;v18433 v22524 v25764 v\
    26574 v26071 v28185 v32635 v32767 v28434 v38258 v37038 v38813 v33307 v39155 v41139 v41179;v200\
    36 v28139 v28139 v34874 v29704 v37101 v39165 v39321 v29704 v39165 v37101 v39321 v36143 v42119 \
    v42119 v42384;v20048 v28156 v28163 v34875 v29713 v37095 v39131 v39287 v29728 v39184 v37116 v39\
    340 v36150 v42106 v42112 v42355;v20054 v28170 v28171 v34876 v29734 v37105 v39141 v39297 v2974\
    0 v39185 v37122 v39341 v36155 v42120 v42128 v42371;v05599 v06532 v09695 v10266;v16944 v18531 v\
    18652 v19571 v24218 v26434 v28292 v28384 v24905 v28506 v27319 v29169 v32594 v37066 v37235 v373\
    53;v05564 v06490 v09655 v10243;v16950 v18524 v18645 v19563 v24216 v26432 v28290 v28382 v24911 \
    v28491 v27313 v29152 v32595 v37065 v37234 v37351;v05662 v06630 v09722 v10273;v16960 v18543 v18\
    667 v19588 v24213 v26429 v28293 v28385 v24918 v28517 v27327 v29187 v32588 v37069 v37238 v37355"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v17719/3041526/1350246 v17850/3041526/1350246 v19191/3041625/1350264 v19719/304162\
    5/1350264 v19191/3042516/1530246 v19719/3042516/1530246 v21163/3042615/1530264 v21274/3152604/\
    5130624 v32541/5260314/3514602 v32576/5260314/3514602 v32741/5260413/3516402 v32819/5260413/35\
    16402 v32741/5261304/5314602 v32819/5261304/5314602 v33963/5261403/5316402 v34014/5261403/5316\
    402;v18305/1023645/1023564 v22279/1042635/1035264 v22408/3012654/1230654 v24387/3051624/135062\
    4 v27573/2043615/1503264 v28387/2043615/1503264 v31685/3152604/5130624 v31725/3152604/5130624 \
    v27659/4023651/1623054 v32300/5042631/1635204 v28736/4023651/1623054 v32813/5042631/1635204 v3\
    8820/5260413/3516402 v38863/5260413/3516402 v38993/5260413/3516402 v39084/5260413/3516402;v183\
    38/1023645/1023564 v22318/1042635/1035264 v22427/3012654/1230654 v24408/3051624/1350624 v27608\
    /2043615/1503264 v28431/2043615/1503264 v31696/3152604/5130624 v31729/3261504/5310642 v27677/4\
    023651/1623054 v32313/5042631/1635204 v28762/4023651/1623054 v32834/5042631/1635204 v38822/526\
    0413/3516402 v38865/5260413/3516402 v38995/5260413/3516402 v39086/5260413/3516402;v18320/10236\
    45/1023564 v22296/1042635/1035264 v22415/3012654/1230654 v24378/3051624/1350624 v27564/2043615\
    /1503264 v28377/2043615/1503264 v31657/3152604/5130624 v31706/3152604/5130624 v27666/4023651/1\
    623054 v32292/5042631/1635204 v28744/4023651/1623054 v32804/5042631/1635204 v38801/4261503/531\
    6042 v38844/4261503/5316042 v38988/5260413/3516402 v39079/5260413/3516402;v18326/1023645/10235\
    64 v22303/1042635/1035264 v22408/4012653/1236054 v24387/4051623/1356024 v27588/2043615/150326\
    4 v28404/2043615/1503264 v31685/4152603/5136024 v31725/4152603/5136024 v27642/4023651/1623054 \
    v32273/5042631/1635204 v28717/4023651/1623054 v32783/5042631/1635204 v38818/5260413/3516402 v3\
    8861/5260413/3516402 v38991/5260413/3516402 v39082/5260413/3516402;v18341/1023645/1023564 v223\
    24/1042635/1035264 v22425/3012654/1230654 v24407/3051624/1350624 v27599/2043615/1503264 v28422\
    /2043615/1503264 v31665/3152604/5130624 v31714/3152604/5130624 v27685/4023651/1623054 v32327/5\
    042631/1635204 v28770/4023651/1623054 v32848/5042631/1635204 v38817/5260413/3516402 v38860/526\
    0413/3516402 v38990/5260413/3516402 v39081/5260413/3516402;v08264/102354/102354 v08742/304152/\
    135024 v10394/314250/513024 v10692/325140/531042;v18434/2103546/2103546 v22526/3102546/213054\
    6 v25749/3012645/1230564 v26554/4021635/1325064 v26072/2105436/2105436 v28177/4123605/5123064 \
    v32623/5132604/5132604 v32755/5132604/5132604 v28436/1304265/2041365 v38264/3402156/2430156 v3\
    7041/0314562/0261345 v38812/5042631/1635204 v33311/2304156/2401356 v39160/3512046/4230516 v411\
    40/3521046/4320516 v41177/6251403/5316420;v08322/304152/135024 v08875/304152/135024 v10301/325\
    140/531042 v10510/325140/531042;v18438/2103546/2103546 v22530/3102546/2130546 v25767/3012645/1\
    230564 v26575/4021635/1325064 v26075/2105436/2105436 v28159/4123605/5123064 v32602/5132604/513\
    2604 v32734/5132604/5132604 v28438/1304265/2041365 v38265/3402156/2430156 v37046/1204563/20163\
    45 v38829/5042631/1635204 v33313/2304156/2401356 v39159/3512046/4230516 v41130/5361402/536140\
    2 v41161/5361402/5361402;v08327/304152/135024 v08882/304152/135024 v10349/314250/513024 v10601\
    /325140/531042;v18432/2103546/2103546 v22523/3102546/2130546 v25763/3012645/1230564 v26573/402\
    1635/1325064 v26062/2105436/2105436 v28142/4123605/5123064 v32593/5132604/5132604 v32725/51326\
    04/5132604 v28435/1304265/2041365 v38257/3402156/2430156 v37044/1204563/2016345 v38828/5042631\
    /1635204 v33306/2304156/2401356 v39154/3512046/4230516 v41129/6251403/5316420 v41160/6251403/5\
    316420;v18433/2103546/2103546 v22524/3102546/2130546 v25764/3012645/1230564 v26574/4021635/132\
    5064 v26071/2105436/2105436 v28185/4123605/5123064 v32635/5132604/5132604 v32767/5132604/51326\
    04 v28434/1304265/2041365 v38258/3402156/2430156 v37038/1204563/2016345 v38813/4152630/613502\
    4 v33307/2304156/2401356 v39155/3512046/4230516 v41139/3521046/4320516 v41179/6251403/5316420;\
    v20036/0213456/0213456 v28139/0213546/0213546 v28139/0213564/0213645 v34874/1320456/3021456 v2\
    9704/0215346/0214536 v37101/0314526/0251346 v39165/4152603/5136024 v39321/4152603/5136024 v297\
    04/0215364/0214635 v39165/4152630/6135024 v37101/0314562/0261345 v39321/4152630/6135024 v36143\
    /0314256/0241356 v42119/0632145/0432561 v42119/0632154/0432651 v42384/4362501/5631042;v20048/0\
    213456/0213456 v28156/0213546/0213546 v28163/0213564/0213645 v34875/1320456/3021456 v29713/021\
    5346/0214536 v37095/0314526/0251346 v39131/4152603/5136024 v39287/4152603/5136024 v29728/02153\
    64/0214635 v39184/4152630/6135024 v37116/0314562/0261345 v39340/4152630/6135024 v36150/0314256\
    /0241356 v42106/0632145/0432561 v42112/0632154/0432651 v42355/4362501/5631042;v20054/0213456/0\
    213456 v28170/0213546/0213546 v28171/0213564/0213645 v34876/1320456/3021456 v29734/0215346/021\
    4536 v37105/2134605/5102364 v39141/4152603/5136024 v39297/4152603/5136024 v29740/0215364/02146\
    35 v39185/4152630/6135024 v37122/0314562/0261345 v39341/4152630/6135024 v36155/0314256/024135\
    6 v42120/4362501/5631042 v42128/4362510/6531042 v42371/4362501/5631042;v05599/402153/132504 v0\
    6532/403152/135204 v09695/403251/153204 v10266/514032/315420;v16944/3012645/1230564 v18531/401\
    2635/1235064 v18652/5021643/1326504 v19571/5021634/1325604 v24218/5102436/2135406 v26434/51024\
    36/2135406 v28292/6120435/3125460 v28384/6120435/3125460 v24905/5012463/1236405 v28506/6031542\
    /1362540 v27319/6021453/1326450 v29169/6031542/1362540 v32594/4203156/2413056 v37066/6130245/3\
    142560 v37235/6130245/3142560 v37353/6150423/3156420;v05564/402153/132504 v06490/403152/13520\
    4 v09655/403251/153204 v10243/403251/153204;v16950/3012645/1230564 v18524/4012635/1235064 v186\
    45/5021643/1326504 v19563/5021634/1325604 v24216/5102436/2135406 v26432/5102436/2135406 v28290\
    /6031524/1352640 v28382/6120435/3125460 v24911/5012463/1236405 v28491/6031542/1362540 v27313/6\
    031542/1362540 v29152/6031542/1362540 v32595/4203156/2413056 v37065/6130245/3142560 v37234/604\
    1532/1365240 v37351/6150423/3156420;v05662/402153/132504 v06630/403152/135204 v09722/503142/13\
    5240 v10273/514032/315420;v16960/3012645/1230564 v18543/4012635/1235064 v18667/5021643/132650\
    4 v19588/5021634/1325604 v24213/5102436/2135406 v26429/5102436/2135406 v28293/6120435/3125460 \
    v28385/6120435/3125460 v24918/5012463/1236405 v28517/6031542/1362540 v27327/6021453/1326450 v2\
    9187/6031542/1362540 v32588/4203156/2413056 v37069/6130245/3142560 v37238/6130245/3142560 v373\
    55/6150423/3156420"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Slice0 : ∀ j : Fin (indexSliceWidth 22 (0 : Fin ((22 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) j)) := by
  decide +kernel

theorem Row012From000Slice1 : ∀ j : Fin (indexSliceWidth 22 (1 : Fin ((22 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) j)) := by
  decide +kernel

theorem Row012From000Tail : ∀ j : Fin 22, Row012From000Claim (indexAfter (n := 34) 12 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row012From000Slice0
  · exact Row012From000Slice1

theorem Row012From000Check : ∀ j : Fin 34, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 34) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v19904 v23547 v27635 v32265 v27635 v32265 v38823 v38866 v23574 v43828 v32427 v439\
    12 v32427 v43912 v40933 v44222;v19907 v23550 v27640 v32270 v27641 v32271 v38825 v38868 v23578 \
    v43830 v32433 v43914 v32436 v43916 v40936 v44224;v19905 v23548 v27638 v32267 v27636 v32266 v38\
    802 v38845 v23576 v43822 v32430 v43900 v32429 v43879 v40925 v44194;v19906 v23549 v27637 v3226\
    8 v27639 v32269 v38824 v38867 v23575 v43829 v32419 v43909 v32428 v43913 v40915 v44218;v19908 v\
    23552 v27643 v32275 v27642 v32273 v38818 v38861 v23577 v43826 v32432 v43905 v32431 v43894 v409\
    37 v44212;v09511 v12518 v12751 v13005;v18624 v25852 v28256 v32200 v22903 v30449 v38252 v38492 \
    v27296 v37220 v37205 v40986 v29131 v37315 v40990 v41586;v09517 v12523 v12781 v12909;v18626 v25\
    853 v28258 v32202 v22907 v30441 v38253 v38489 v27298 v37221 v37207 v40981 v29133 v37312 v4099\
    1 v41583;v09531 v12540 v12771 v12948;v18615 v25841 v28261 v32191 v22888 v30422 v38243 v38480 v\
    27293 v37211 v37210 v40989 v29089 v37294 v40984 v41585;v18621 v25848 v28260 v32196 v22899 v304\
    35 v38248 v38484 v27292 v37217 v37208 v40988 v29106 v37305 v40988 v41587;v20135 v28533 v28533 \
    v35250 v29109 v37261 v40961 v41568 v29109 v40961 v37261 v41568 v35898 v42071 v42071 v42948;v20\
    137 v28534 v28536 v35252 v29111 v37251 v40962 v41559 v29112 v40963 v37263 v41569 v35899 v4206\
    5 v42072 v42942;v20139 v28538 v28539 v35256 v29085 v37264 v40965 v41572 v29102 v40966 v37266 v\
    41573 v35890 v42076 v42077 v42950;v07219 v12337 v09950 v12712;v17288 v24281 v25155 v32121 v195\
    40 v26763 v32182 v38170 v20142 v31338 v28552 v38317 v21122 v31458 v33361 v39246;v07231 v12343 \
    v09873 v12659;v17290 v24282 v25158 v32123 v19536 v26754 v32175 v38163 v20143 v31333 v28553 v38\
    309 v21108 v31447 v33354 v39240;v07238 v12367 v09971 v12725;v17280 v24271 v25161 v32114 v1951\
    0 v26724 v32187 v38174 v20145 v31339 v28556 v38324 v21124 v31459 v33365 v39250"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v19904/1023546/1023546 v23547/1042536/1035246 v27635/1023654/1023654 v32265/10426\
    35/1035264 v27635/1025436/1025436 v32265/1043526/1053246 v38823/3261504/5310642 v38866/3261504\
    /5310642 v23574/2015364/1204635 v43828/3260415/3510462 v32427/3015462/1260435 v43912/4260513/3\
    516042 v32427/3016254/1240653 v43912/4261305/5314062 v40933/6034152/1462350 v44222/5261403/531\
    6402;v19907/1023645/1023564 v23550/1042635/1035264 v27640/1023654/1023654 v32270/1042635/10352\
    64 v27641/1025436/1025436 v32271/1043526/1053246 v38825/3261504/5310642 v38868/3261504/531064\
    2 v23578/2015463/1206435 v43830/3260514/3510642 v32433/3015462/1260435 v43914/4260513/3516042 \
    v32436/3016254/1240653 v43916/4261305/5314062 v40936/6035241/1642530 v44224/5261403/5316402;v1\
    9905/1024536/1025346 v23548/1043526/1053246 v27638/1023654/1023654 v32267/1042635/1035264 v276\
    36/1025436/1025436 v32266/1043526/1053246 v38802/3261504/5310642 v38845/3261504/5310642 v23576\
    /2016354/1204653 v43822/3261405/5310462 v32430/3015462/1260435 v43900/4260513/3516042 v32429/3\
    016254/1240653 v43879/4261305/5314062 v40925/6035241/1642530 v44194/5261403/5316402;v19906/102\
    3645/1023564 v23549/1042635/1035264 v27637/1023654/1023654 v32268/1042635/1035264 v27639/10254\
    36/1025436 v32269/1043526/1053246 v38824/3261504/5310642 v38867/3261504/5310642 v23575/2015463\
    /1206435 v43829/3260514/3510642 v32419/3015462/1260435 v43909/4260513/3516042 v32428/3016254/1\
    240653 v43913/4261305/5314062 v40915/6035241/1642530 v44218/5261403/5316402;v19908/1024536/102\
    5346 v23552/1043526/1053246 v27643/1023654/1023654 v32275/1042635/1035264 v27642/1025436/10254\
    36 v32273/1043526/1053246 v38818/3261504/5310642 v38861/3261504/5310642 v23577/2016354/120465\
    3 v43826/3261405/5310462 v32432/3015462/1260435 v43905/4260513/3516042 v32431/3016254/1240653 \
    v43894/4261305/5314062 v40937/6035241/1642530 v44212/5261403/5316402;v09511/102453/102534 v125\
    18/014253/013524 v12751/301542/125043 v13005/325140/531042;v18624/2105346/2104536 v25852/12035\
    46/2013546 v28256/0213564/0213645 v32200/2310456/3201456 v22903/2105346/2104536 v30449/3205416\
    /2510436 v38252/2401356/2304156 v38492/2510346/3204516 v27296/2106354/2104653 v37220/2403156/2\
    403156 v37205/0314562/0261345 v40986/1630254/3042651 v29131/3205146/2410536 v37315/5314026/425\
    1306 v40990/3412056/4230156 v41586/2630145/3402561;v09517/012354/012354 v12523/014253/013524 v\
    12781/325140/531042 v12909/325140/531042;v18626/1204356/2014356 v25853/1203546/2013546 v28258/\
    0213564/0213645 v32202/2310456/3201456 v22907/2105346/2104536 v30441/3205416/2510436 v38253/25\
    10346/3204516 v38489/2510346/3204516 v27298/1205364/2014635 v37221/2403156/2403156 v37207/0314\
    562/0261345 v40981/1630254/3042651 v29133/3205146/2410536 v37312/5314026/4251306 v40991/352104\
    6/4320516 v41583/2630145/3402561;v09531/102453/102534 v12540/104352/105324 v12771/301542/12504\
    3 v12948/325140/531042;v18615/2105346/2104536 v25841/2104536/2105346 v28261/0213564/0213645 v3\
    2191/2310456/3201456 v22888/2105346/2104536 v30422/3205416/2510436 v38243/2401356/2304156 v384\
    80/2510346/3204516 v27293/3106245/2140563 v37211/4205136/2415036 v37210/0314562/0261345 v40989\
    /1630254/3042651 v29089/3205146/2410536 v37294/5314026/4251306 v40984/3412056/4230156 v41585/3\
    521046/4320516;v18621/2105346/2104536 v25848/1203546/2013546 v28260/0213564/0213645 v32196/231\
    0456/3201456 v22899/2105346/2104536 v30435/3205416/2510436 v38248/2401356/2304156 v38484/25103\
    46/3204516 v27292/2106354/2104653 v37217/2403156/2403156 v37208/0314562/0261345 v40988/1630254\
    /3042651 v29106/3205146/2410536 v37305/5314026/4251306 v40988/3412056/4230156 v41587/2630145/3\
    402561;v20135/0213456/0213456 v28533/0213546/0213546 v28533/0213564/0213645 v35250/0321456/032\
    1456 v29109/1205346/2014536 v37261/0314526/0251346 v40961/0412356/0234156 v41568/0521346/03245\
    16 v29109/1205364/2014635 v40961/0412365/0234165 v37261/0314562/0261345 v41568/0521364/032461\
    5 v35898/1304256/2041356 v42071/0523146/0423516 v42071/0523164/0423615 v42948/1630245/3042561;\
    v20137/0213456/0213456 v28534/0213546/0213546 v28536/0213564/0213645 v35252/0321456/0321456 v2\
    9111/1205346/2014536 v37251/0314526/0251346 v40962/0521346/0324516 v41559/0521346/0324516 v291\
    12/1205364/2014635 v40963/0412365/0234165 v37263/0314562/0261345 v41569/0521364/0324615 v35899\
    /1304256/2041356 v42065/0523146/0423516 v42072/0632154/0432651 v42942/1630245/3042561;v20139/0\
    213456/0213456 v28538/0213546/0213546 v28539/0213564/0213645 v35256/0321456/0321456 v29085/120\
    5346/2014536 v37264/0314526/0251346 v40965/0412356/0234156 v41572/0521346/0324516 v29102/12053\
    64/2014635 v40966/0412365/0234165 v37266/0314562/0261345 v41573/0521364/0324615 v35890/1304256\
    /2041356 v42076/0523146/0423516 v42077/0523164/0423615 v42950/1630245/3042561;v07219/201435/12\
    0435 v12337/104253/103524 v09950/502413/142530 v12712/504312/145320;v17288/2104356/2104356 v24\
    281/2103546/2103546 v25155/2013564/1203645 v32121/3210456/3210456 v19540/4105236/2145036 v2676\
    3/5104236/2145306 v32182/6023154/1423650 v38170/6032145/1432560 v20142/4015263/1246035 v31338/\
    6123045/4123560 v28552/5014263/1246305 v38317/6032154/1432650 v21122/6025134/1425630 v31458/61\
    24035/4125360 v33361/6024153/1426350 v39246/6132045/4132560;v07231/201534/120453 v12343/104352\
    /105324 v09873/502413/142530 v12659/504312/145320;v17290/2105346/2104536 v24282/2104536/210534\
    6 v25158/2013564/1203645 v32123/3210456/3210456 v19536/4105236/2145036 v26754/5104236/2145306 \
    v32175/6023154/1423650 v38163/6032145/1432560 v20143/4016253/1246053 v31333/6124035/4125360 v2\
    8553/5014263/1246305 v38309/6032154/1432650 v21108/6025134/1425630 v31447/6124035/4125360 v333\
    54/6024153/1426350 v39240/6132045/4132560;v07238/201534/120453 v12367/104352/105324 v09971/502\
    413/142530 v12725/425130/531402;v17280/2105346/2104536 v24271/2104536/2105346 v25161/2013564/1\
    203645 v32114/3210456/3210456 v19510/4105236/2145036 v26724/5104236/2145306 v32187/6023154/142\
    3650 v38174/6032145/1432560 v20145/4016253/1246053 v31339/6124035/4125360 v28556/5014263/12463\
    05 v38324/6032154/1432650 v21124/6025134/1425630 v31459/6124035/4125360 v33365/6024153/142635\
    0 v39250/6132045/4132560"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1 = true

theorem Row013From000Slice0 : ∀ j : Fin (indexSliceWidth 21 (0 : Fin ((21 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) j)) := by
  decide +kernel

theorem Row013From000Slice1 : ∀ j : Fin (indexSliceWidth 21 (1 : Fin ((21 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) j)) := by
  decide +kernel

theorem Row013From000Tail : ∀ j : Fin 21, Row013From000Claim (indexAfter (n := 34) 13 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row013From000Slice0
  · exact Row013From000Slice1

theorem Row013From000Check : ∀ j : Fin 34, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 34) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v19921 v23567 v27676 v32311 v27676 v32311 v38831 v38874 v23589 v43833 v32462 v43\
    919 v32462 v43919 v40949 v44228;v19912 v23556 v27665 v32290 v27649 v32280 v38806 v38849 v2358\
    4 v43823 v32449 v43902 v32441 v43880 v40930 v44197;v19918 v23563 v27658 v32298 v27670 v32304 v\
    38829 v38872 v23579 v43831 v32426 v43911 v32434 v43915 v40920 v44221;v19922 v23569 v27682 v323\
    20 v27677 v32313 v38822 v38865 v23587 v43827 v32458 v43907 v32452 v43895 v40951 v44215;v09524 \
    v12530 v12794 v13018;v18625 v25854 v28257 v32201 v22906 v30452 v38251 v38487 v27297 v37214 v37\
    206 v40978 v29119 v37279 v40960 v41557;v09545 v12551 v12790 v12923;v18628 v25857 v28266 v3220\
    5 v22913 v30444 v38251 v38486 v27298 v37213 v37207 v40977 v29121 v37277 v40960 v41556;v09597 v\
    12583 v12813 v12955;v18618 v25845 v28268 v32192 v22890 v30424 v38242 v38478 v27293 v37209 v372\
    10 v40979 v29086 v37273 v40958 v41554;v18622 v25850 v28267 v32197 v22901 v30437 v38247 v38482 \
    v27293 v37210 v37209 v40979 v29103 v37275 v40959 v41555;v20136 v28535 v28535 v35251 v29110 v37\
    262 v40955 v41548 v29110 v40955 v37262 v41548 v35895 v42060 v42060 v42938;v20143 v28544 v2855\
    3 v35259 v29117 v37252 v40955 v41547 v29118 v40956 v37272 v41549 v35896 v42059 v42060 v42937;v\
    20145 v28555 v28556 v35263 v29086 v37273 v40958 v41554 v29103 v40959 v37275 v41555 v35889 v420\
    62 v42063 v42939;v07244 v12355 v09964 v12719;v17291 v24284 v25162 v32124 v19543 v26765 v32184 \
    v38172 v20147 v31327 v28558 v38319 v21123 v31440 v33362 v39225;v07273 v12385 v09887 v12666;v17\
    294 v24288 v25175 v32126 v19539 v26756 v32177 v38165 v20154 v31326 v28565 v38311 v21111 v3143\
    8 v33356 v39224;v07290 v12419 v10020 v12729;v17283 v24274 v25187 v32116 v19513 v26726 v32198 v\
    38179 v20162 v31328 v28580 v38337 v21124 v31441 v33365 v39229"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v19921/1023546/1023546 v23567/1042536/1035246 v27676/1023654/1023654 v32311/1042\
    635/1035264 v27676/1025436/1025436 v32311/1043526/1053246 v38831/3261504/5310642 v38874/326150\
    4/5310642 v23589/2015364/1204635 v43833/3260415/3510462 v32462/3015462/1260435 v43919/4260513/\
    3516042 v32462/3016254/1240653 v43919/4261305/5314062 v40949/6034152/1462350 v44228/5261403/53\
    16402;v19912/1024536/1025346 v23556/1043526/1053246 v27665/1023654/1023654 v32290/1042635/1035\
    264 v27649/1025436/1025436 v32280/1043526/1053246 v38806/3261504/5310642 v38849/3261504/531064\
    2 v23584/2016354/1204653 v43823/3261405/5310462 v32449/3015462/1260435 v43902/4260513/3516042 \
    v32441/3016254/1240653 v43880/4261305/5314062 v40930/6035241/1642530 v44197/5261403/5316402;v1\
    9918/1023645/1023564 v23563/1042635/1035264 v27658/1023654/1023654 v32298/1042635/1035264 v276\
    70/1025436/1025436 v32304/1043526/1053246 v38829/3261504/5310642 v38872/3261504/5310642 v23579\
    /3015462/1260435 v43831/4260513/3516042 v32426/3015462/1260435 v43911/4260513/3516042 v32434/4\
    016253/1246053 v43915/5261304/5314602 v40920/6035241/1642530 v44221/5261403/5316402;v19922/102\
    4536/1025346 v23569/1043526/1053246 v27682/1023654/1023654 v32320/1042635/1035264 v27677/10254\
    36/1025436 v32313/1043526/1053246 v38822/3261504/5310642 v38865/3261504/5310642 v23587/2016354\
    /1204653 v43827/3261405/5310462 v32458/3015462/1260435 v43907/4260513/3516042 v32452/3016254/1\
    240653 v43895/4261305/5314062 v40951/6034152/1462350 v44215/5261403/5316402;v09524/012354/0123\
    54 v12530/014253/013524 v12794/301542/125043 v13018/325140/531042;v18625/1204356/2014356 v2585\
    4/1203546/2013546 v28257/0213564/0213645 v32201/2310456/3201456 v22906/2105346/2104536 v30452/\
    3205416/2510436 v38251/2401356/2304156 v38487/2510346/3204516 v27297/1205364/2014635 v37214/35\
    12046/4230516 v37206/0512364/0234615 v40978/1630254/3042651 v29119/3205146/2410536 v37279/5314\
    026/4251306 v40960/3412056/4230156 v41557/3521046/4320516;v09545/012354/012354 v12551/014253/0\
    13524 v12790/325140/531042 v12923/325140/531042;v18628/1204356/2014356 v25857/1203546/2013546 \
    v28266/0213564/0213645 v32205/2310456/3201456 v22913/2105346/2104536 v30444/3205416/2510436 v3\
    8251/2510346/3204516 v38486/2510346/3204516 v27298/1304265/2041365 v37213/3512046/4230516 v372\
    07/0512364/0234615 v40977/1630254/3042651 v29121/3205146/2410536 v37277/5314026/4251306 v40960\
    /3521046/4320516 v41556/3521046/4320516;v09597/012354/012354 v12583/325140/531042 v12813/32514\
    0/531042 v12955/325140/531042;v18618/2105346/2104536 v25845/2104536/2105346 v28268/0213564/021\
    3645 v32192/2310456/3201456 v22890/2105346/2104536 v30424/3205416/2510436 v38242/2401356/23041\
    56 v38478/2510346/3204516 v27293/3205146/2410536 v37209/4205136/2415036 v37210/0512364/023461\
    5 v40979/2630145/3402561 v29086/3205146/2410536 v37273/5314026/4251306 v40958/3412056/4230156 \
    v41554/3521046/4320516;v18622/1204356/2014356 v25850/1203546/2013546 v28267/0213564/0213645 v3\
    2197/2310456/3201456 v22901/2105346/2104536 v30437/3205416/2510436 v38247/2401356/2304156 v384\
    82/2510346/3204516 v27293/1205364/2014635 v37210/3512046/4230516 v37209/0512364/0234615 v40979\
    /1630254/3042651 v29103/3205146/2410536 v37275/5314026/4251306 v40959/3412056/4230156 v41555/3\
    521046/4320516;v20136/0213456/0213456 v28535/0213546/0213546 v28535/0213564/0213645 v35251/032\
    1456/0321456 v29110/1205346/2014536 v37262/0314526/0251346 v40955/0412356/0234156 v41548/05213\
    46/0324516 v29110/1205364/2014635 v40955/0412365/0234165 v37262/0314562/0261345 v41548/0521364\
    /0324615 v35895/1304256/2041356 v42060/0523146/0423516 v42060/0523164/0423615 v42938/1630245/3\
    042561;v20143/0213456/0213456 v28544/0213546/0213546 v28553/0213564/0213645 v35259/0321456/032\
    1456 v29117/1205346/2014536 v37252/0314526/0251346 v40955/0521346/0324516 v41547/0521346/03245\
    16 v29118/1205364/2014635 v40956/0521364/0324615 v37272/0314562/0261345 v41549/0521364/032461\
    5 v35896/1304256/2041356 v42059/0632145/0432561 v42060/0632154/0432651 v42937/1630245/3042561;\
    v20145/0213456/0213456 v28555/0213546/0213546 v28556/0213564/0213645 v35263/0321456/0321456 v2\
    9086/1205346/2014536 v37273/0314526/0251346 v40958/0412356/0234156 v41554/0521346/0324516 v291\
    03/1205364/2014635 v40959/0412365/0234165 v37275/0314562/0261345 v41555/0521364/0324615 v35889\
    /1304256/2041356 v42062/0523146/0423516 v42063/0523164/0423615 v42939/1630245/3042561;v07244/2\
    01435/120435 v12355/104253/103524 v09964/502413/142530 v12719/504312/145320;v17291/2104356/210\
    4356 v24284/2103546/2103546 v25162/2013564/1203645 v32124/3210456/3210456 v19543/4105236/21450\
    36 v26765/5104236/2145306 v32184/6023154/1423650 v38172/6032145/1432560 v20147/4015263/124603\
    5 v31327/6123045/4123560 v28558/5014263/1246305 v38319/6032154/1432650 v21123/6025134/1425630 \
    v31440/6124035/4125360 v33362/6024153/1426350 v39225/6132045/4132560;v07273/201534/120453 v123\
    85/104352/105324 v09887/502413/142530 v12666/504312/145320;v17294/2105346/2104536 v24288/21045\
    36/2105346 v25175/2013564/1203645 v32126/3210456/3210456 v19539/4105236/2145036 v26756/5104236\
    /2145306 v32177/6023154/1423650 v38165/6032145/1432560 v20154/4016253/1246053 v31326/6124035/4\
    125360 v28565/5014263/1246305 v38311/6032154/1432650 v21111/6025134/1425630 v31438/6124035/412\
    5360 v33356/6024153/1426350 v39224/6132045/4132560;v07290/201534/120453 v12419/104352/105324 v\
    10020/502413/142530 v12729/425130/531402;v17283/2105346/2104536 v24274/2104536/2105346 v25187/\
    2013564/1203645 v32116/3210456/3210456 v19513/4105236/2145036 v26726/5104236/2145306 v32198/60\
    23154/1423650 v38179/5210346/3214506 v20162/4016253/1246053 v31328/6124035/4125360 v28580/5014\
    263/1246305 v38337/6032154/1432650 v21124/6124035/4125360 v31441/6124035/4125360 v33365/612305\
    4/4123650 v39229/6132045/4132560"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1 = true

theorem Row014From000Slice0 : ∀ j : Fin (indexSliceWidth 20 (0 : Fin ((20 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) j)) := by
  decide +kernel

theorem Row014From000Slice1 : ∀ j : Fin (indexSliceWidth 20 (1 : Fin ((20 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) j)) := by
  decide +kernel

theorem Row014From000Tail : ∀ j : Fin 20, Row014From000Claim (indexAfter (n := 34) 14 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row014From000Slice0
  · exact Row014From000Slice1

theorem Row014From000Check : ∀ j : Fin 34, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 34) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v19910 v23554 v27647 v32277 v27647 v32277 v38799 v38842 v23581 v43820 v324\
      38 v43876 v32438 v43876 v40924 v44189;v19911 v23555 v27646 v32278 v27663 v32288 v38804 v\
      38847 v23576 v43822 v32420 v43878 v32430 v43900 v40914 v44193;v19914 v23559 v27652 v3228\
      5 v27666 v32292 v38801 v38844 v23583 v43821 v32440 v43877 v32445 v43891 v40932 v44191;v0\
      9517 v12523 v12764 v12973;v18626 v25853 v28262 v32170 v22905 v30451 v38244 v38469 v2729\
      8 v37221 v37213 v40974 v29132 v37314 v40985 v41579;v09551 v12557 v12767 v12895;v18632 v2\
      5858 v28274 v32172 v22911 v30443 v38243 v38468 v27301 v37224 v37218 v40973 v29135 v3731\
      1 v40984 v41578;v09564 v12560 v12803 v12936;v18617 v25842 v28274 v32168 v22889 v30423 v3\
      8240 v38465 v27294 v37212 v37218 v40975 v29090 v37293 v40982 v41580;v18623 v25849 v2826\
      9 v32169 v22900 v30436 v38241 v38466 v27294 v37218 v37212 v40975 v29107 v37304 v40983 v4\
      1581;v20140 v28540 v28540 v35254 v29114 v37269 v40967 v41570 v29114 v40967 v37269 v4157\
      0 v35902 v42079 v42079 v42934;v20153 v28549 v28564 v35268 v29125 v37259 v40965 v41562 v2\
      9129 v40973 v37286 v41577 v35907 v42070 v42077 v42933;v20161 v28575 v28579 v35281 v2909\
      0 v37293 v40982 v41580 v29107 v40983 v37304 v41581 v35893 v42086 v42088 v42935;v07231 v1\
      2343 v09915 v12680;v17290 v24282 v25156 v32096 v19541 v26759 v32167 v38159 v20143 v3133\
      3 v28544 v38300 v21116 v31453 v33345 v39233;v07255 v12380 v09866 v12652;v17293 v24287 v2\
      5165 v32097 v19537 v26753 v32166 v38158 v20149 v31332 v28545 v38299 v21107 v31446 v3334\
      4 v39232;v07267 v12403 v09936 v12698;v17282 v24273 v25168 v32094 v19511 v26723 v32172 v3\
      8160 v20152 v31335 v28548 v38307 v21119 v31454 v33351 v39237"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v19910/1023546/1023546 v23554/1042536/1035246 v27647/1023654/1023654 v3227\
      7/1042635/1035264 v27647/1025436/1025436 v32277/1043526/1053246 v38799/3261504/5310642 v\
      38842/3261504/5310642 v23581/2015364/1204635 v43820/3260415/3510462 v32438/3015462/12604\
      35 v43876/4260513/3516042 v32438/3016254/1240653 v43876/4261305/5314062 v40924/6034152/1\
      462350 v44189/5261403/5316402;v19911/1023645/1023564 v23555/1042635/1035264 v27646/10236\
      54/1023654 v32278/1042635/1035264 v27663/1025436/1025436 v32288/1043526/1053246 v38804/3\
      260415/3510462 v38847/3260415/3510462 v23576/3015462/1260435 v43822/4260513/3516042 v324\
      20/3015462/1260435 v43878/4260513/3516042 v32430/4016253/1246053 v43900/5261304/5314602 \
      v40914/6035241/1642530 v44193/5260314/3514602;v19914/1023546/1023546 v23559/1042536/1035\
      246 v27652/1023654/1023654 v32285/1042635/1035264 v27666/1025436/1025436 v32292/1043526/\
      1053246 v38801/3260415/3510462 v38844/3260415/3510462 v23583/2015364/1204635 v43821/3260\
      415/3510462 v32440/3015462/1260435 v43877/4260513/3516042 v32445/3016254/1240653 v43891/\
      4261305/5314062 v40932/6034152/1462350 v44191/5260314/3514602;v09517/102453/102534 v1252\
      3/104352/105324 v12764/301542/125043 v12973/325140/531042;v18626/2105346/2104536 v25853/\
      2104536/2105346 v28262/0213564/0213645 v32170/2310456/3201456 v22905/2105346/2104536 v30\
      451/3205416/2510436 v38244/2510346/3204516 v38469/2510346/3204516 v27298/2106354/210465\
      3 v37221/4205136/2415036 v37213/0314562/0261345 v40974/1630254/3042651 v29132/3205146/24\
      10536 v37314/5314026/4251306 v40985/3521046/4320516 v41579/2630145/3402561;v09551/102453\
      /102534 v12557/235041/350142 v12767/325140/531042 v12895/325140/531042;v18632/2105346/21\
      04536 v25858/1203546/2013546 v28274/0213564/0213645 v32172/2310456/3201456 v22911/210534\
      6/2104536 v30443/3205416/2510436 v38243/2510346/3204516 v38468/2510346/3204516 v27301/21\
      06354/2104653 v37224/2403156/2403156 v37218/0512364/0234615 v40973/1630254/3042651 v2913\
      5/3205146/2410536 v37311/5314026/4251306 v40984/3521046/4320516 v41578/2630145/3402561;v\
      09564/102453/102534 v12560/235041/350142 v12803/325140/531042 v12936/325140/531042;v1861\
      7/2105346/2104536 v25842/2104536/2105346 v28274/1302465/2031465 v32168/2310456/3201456 v\
      22889/2105346/2104536 v30423/3205416/2510436 v38240/2510346/3204516 v38465/2510346/32045\
      16 v27294/3106245/2140563 v37212/4205136/2415036 v37218/1205463/2016435 v40975/2630145/3\
      402561 v29090/3205146/2410536 v37293/5314026/4251306 v40982/3521046/4320516 v41580/26301\
      45/3402561;v18623/2105346/2104536 v25849/2104536/2105346 v28269/1302465/2031465 v32169/2\
      310456/3201456 v22900/2105346/2104536 v30436/3205416/2510436 v38241/2510346/3204516 v384\
      66/2510346/3204516 v27294/2106354/2104653 v37218/4205136/2415036 v37212/1205463/2016435 \
      v40975/1630254/3042651 v29107/3205146/2410536 v37304/5314026/4251306 v40983/3521046/4320\
      516 v41581/2630145/3402561;v20140/0213456/0213456 v28540/0213546/0213546 v28540/0213564/\
      0213645 v35254/0321456/0321456 v29114/1205346/2014536 v37269/0314526/0251346 v40967/0412\
      356/0234156 v41570/0521346/0324516 v29114/1205364/2014635 v40967/0412365/0234165 v37269/\
      0314562/0261345 v41570/0521364/0324615 v35902/1304256/2041356 v42079/0523146/0423516 v42\
      079/0523164/0423615 v42934/1630245/3042561;v20153/0213456/0213456 v28549/0213546/021354\
      6 v28564/0213564/0213645 v35268/0321456/0321456 v29125/1205346/2014536 v37259/0314526/02\
      51346 v40965/0521346/0324516 v41562/0521346/0324516 v29129/1205364/2014635 v40973/052136\
      4/0324615 v37286/0314562/0261345 v41577/0521364/0324615 v35907/1304256/2041356 v42070/06\
      32145/0432561 v42077/0632154/0432651 v42933/1630245/3042561;v20161/0213456/0213456 v2857\
      5/0213546/0213546 v28579/0213564/0213645 v35281/0321456/0321456 v29090/1205346/2014536 v\
      37293/0314526/0251346 v40982/0521346/0324516 v41580/1630245/3042561 v29107/1205364/20146\
      35 v40983/0521364/0324615 v37304/0314562/0261345 v41581/1630254/3042651 v35893/1304256/2\
      041356 v42086/0523146/0423516 v42088/0632154/0432651 v42935/1630245/3042561;v07231/20143\
      5/120435 v12343/104253/103524 v09915/502413/142530 v12680/504312/145320;v17290/2104356/2\
      104356 v24282/2103546/2103546 v25156/2013564/1203645 v32096/3210456/3210456 v19541/41052\
      36/2145036 v26759/5104236/2145306 v32167/6023154/1423650 v38159/6032145/1432560 v20143/4\
      015263/1246035 v31333/6123045/4123560 v28544/5014263/1246305 v38300/6032154/1432650 v211\
      16/6025134/1425630 v31453/6124035/4125360 v33345/6024153/1426350 v39233/6132045/4132560;\
      v07255/201435/120435 v12380/104253/103524 v09866/502413/142530 v12652/504312/145320;v172\
      93/2104356/2104356 v24287/2103546/2103546 v25165/2013564/1203645 v32097/3210456/3210456 \
      v19537/4105236/2145036 v26753/5104236/2145306 v32166/6023154/1423650 v38158/6032145/1432\
      560 v20149/4015263/1246035 v31332/6123045/4123560 v28545/5014263/1246305 v38299/6032154/\
      1432650 v21107/6025134/1425630 v31446/6124035/4125360 v33344/6024153/1426350 v39232/6132\
      045/4132560;v07267/201435/120435 v12403/104253/103524 v09936/502413/142530 v12698/504312\
      /145320;v17282/2105346/2104536 v24273/2104536/2105346 v25168/2013564/1203645 v32094/3210\
      456/3210456 v19511/4105236/2145036 v26723/5104236/2145306 v32172/6023154/1423650 v38160/\
      5210346/3214506 v20152/4015263/1246035 v31335/6123045/4123560 v28548/5014263/1246305 v38\
      307/6032154/1432650 v21119/6025134/1425630 v31454/6124035/4125360 v33351/6024153/142635\
      0 v39237/6132045/4132560"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1 = true

theorem Row015From000Slice0 : ∀ j : Fin (indexSliceWidth 19 (0 : Fin ((19 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) j)) := by
  decide +kernel

theorem Row015From000Slice1 : ∀ j : Fin (indexSliceWidth 19 (1 : Fin ((19 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) j)) := by
  decide +kernel

theorem Row015From000Tail : ∀ j : Fin 19, Row015From000Claim (indexAfter (n := 34) 15 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row015From000Slice0
  · exact Row015From000Slice1

theorem Row015From000Check : ∀ j : Fin 34, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 34) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v19916 v23561 v27656 v32296 v27656 v32296 v38827 v38870 v23575 v43829 v32419 v\
    43909 v32419 v43909 v40912 v44217;v19919 v23565 v27673 v32309 v27659 v32300 v38820 v38863 v235\
    77 v43826 v32432 v43905 v32422 v43893 v40922 v44211;v09524 v12530 v12757 v13012;v18625 v25854 \
    v28263 v32203 v22904 v30450 v38254 v38493 v27297 v37214 v37214 v40987 v29113 v37270 v40969 v41\
    575;v09557 v12561 v12786 v12916;v18630 v25859 v28275 v32208 v22908 v30442 v38255 v38491 v2729\
    9 v37212 v37219 v40983 v29115 v37268 v40970 v41574;v09590 v12579 v12771 v12948;v18616 v25843 v\
    28276 v32194 v22888 v30422 v38243 v38480 v27292 v37208 v37217 v40988 v29085 v37264 v40965 v415\
    72;v18622 v25850 v28271 v32199 v22899 v30435 v38248 v38484 v27293 v37210 v37211 v40989 v29102 \
    v37266 v40966 v41573;v20141 v28541 v28541 v35257 v29113 v37270 v40969 v41575 v29113 v40969 v37\
    270 v41575 v35900 v42073 v42073 v42949;v20154 v28550 v28565 v35273 v29124 v37260 v40970 v4156\
    7 v29128 v40975 v37287 v41581 v35901 v42067 v42074 v42945;v20162 v28576 v28580 v35290 v29089 v\
    37294 v40984 v41585 v29106 v40988 v37305 v41587 v35890 v42076 v42077 v42950;v07224 v12350 v098\
    24 v12609;v17289 v24283 v25157 v32122 v19531 v26748 v32158 v38149 v20136 v31314 v28535 v38290 \
    v21103 v31413 v33339 v39195;v07231 v12343 v09810 v12595;v17290 v24282 v25158 v32123 v19530 v26\
    746 v32157 v38148 v20137 v31313 v28536 v38289 v21101 v31411 v33338 v39194;v07238 v12367 v0984\
    5 v12634;v17280 v24271 v25161 v32114 v19508 v26721 v32163 v38155 v20139 v31315 v28539 v38297 v\
    21104 v31414 v33341 v39199"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v19916/1023546/1023546 v23561/1042536/1035246 v27656/1023654/1023654 v32296/10\
    42635/1035264 v27656/1025436/1025436 v32296/1043526/1053246 v38827/3261504/5310642 v38870/3261\
    504/5310642 v23575/4015362/1264035 v43829/5260413/3516402 v32419/4015362/1264035 v43909/526041\
    3/3516402 v32419/4016253/1246053 v43909/5261304/5314602 v40912/6034152/1462350 v44217/5261403/\
    5316402;v19919/1024536/1025346 v23565/1043526/1053246 v27673/1023654/1023654 v32309/1042635/10\
    35264 v27659/1025436/1025436 v32300/1043526/1053246 v38820/3261504/5310642 v38863/3261504/5310\
    642 v23577/3016254/1240653 v43826/4261305/5314062 v32432/4015362/1264035 v43905/5260413/351640\
    2 v32422/3016254/1240653 v43893/4261305/5314062 v40922/6034152/1462350 v44211/5261403/5316402;\
    v09524/102453/102534 v12530/104352/105324 v12757/301542/125043 v13012/325140/531042;v18625/210\
    5346/2104536 v25854/2104536/2105346 v28263/0213564/0213645 v32203/2310456/3201456 v22904/21053\
    46/2104536 v30450/3205416/2510436 v38254/2401356/2304156 v38493/2510346/3204516 v27297/2106354\
    /2104653 v37214/5314026/4251306 v37214/0314562/0261345 v40987/1630254/3042651 v29113/3205146/2\
    410536 v37270/5314026/4251306 v40969/3412056/4230156 v41575/3521046/4320516;v09557/012354/0123\
    54 v12561/014253/013524 v12786/325140/531042 v12916/325140/531042;v18630/2105346/2104536 v2585\
    9/1203546/2013546 v28275/0213564/0213645 v32208/2310456/3201456 v22908/3105246/2140536 v30442/\
    3205416/2510436 v38255/2510346/3204516 v38491/2510346/3204516 v27299/3106245/2140563 v37212/53\
    14026/4251306 v37219/0512364/0234615 v40983/1630254/3042651 v29115/3205146/2410536 v37268/5314\
    026/4251306 v40970/3412056/4230156 v41574/3521046/4320516;v09590/102453/102534 v12579/325140/5\
    31042 v12771/401532/125403 v12948/425130/531402;v18616/2105346/2104536 v25843/2104536/2105346 \
    v28276/1302465/2031465 v32194/2310456/3201456 v22888/3105246/2140536 v30422/4205316/2514036 v3\
    8243/3401256/2340156 v38480/3510246/3240516 v27292/3106245/2140563 v37208/4205136/2415036 v372\
    17/1403265/2043165 v40988/2630145/3402561 v29085/3205146/2410536 v37264/5314026/4251306 v40965\
    /3412056/4230156 v41572/3521046/4320516;v18622/2105346/2104536 v25850/2104536/2105346 v28271/1\
    302465/2031465 v32199/2310456/3201456 v22899/3105246/2140536 v30435/4205316/2514036 v38248/340\
    1256/2340156 v38484/3510246/3240516 v27293/2106354/2104653 v37210/5314026/4251306 v37211/12054\
    63/2016435 v40989/2630145/3402561 v29102/3205146/2410536 v37266/5314026/4251306 v40966/3412056\
    /4230156 v41573/3521046/4320516;v20141/0213456/0213456 v28541/0213546/0213546 v28541/0213564/0\
    213645 v35257/0321456/0321456 v29113/1205346/2014536 v37270/0314526/0251346 v40969/0412356/023\
    4156 v41575/0521346/0324516 v29113/1205364/2014635 v40969/0412365/0234165 v37270/0314562/02613\
    45 v41575/0521364/0324615 v35900/1304256/2041356 v42073/0523146/0423516 v42073/0523164/042361\
    5 v42949/1630245/3042561;v20154/0213456/0213456 v28550/0213546/0213546 v28565/0213564/0213645 \
    v35273/0321456/0321456 v29124/1205346/2014536 v37260/0314526/0251346 v40970/0521346/0324516 v4\
    1567/0521346/0324516 v29128/1205364/2014635 v40975/0412365/0234165 v37287/0314562/0261345 v415\
    81/0521364/0324615 v35901/2304156/2401356 v42067/0523146/0423516 v42074/0632154/0432651 v42945\
    /1630245/3042561;v20162/0213456/0213456 v28576/0213546/0213546 v28580/0213564/0213645 v35290/0\
    321456/0321456 v29089/1205346/2014536 v37294/0314526/0251346 v40984/0412356/0234156 v41585/052\
    1346/0324516 v29106/1205364/2014635 v40988/0412365/0234165 v37305/0314562/0261345 v41587/05213\
    64/0324615 v35890/2304156/2401356 v42076/1523046/4023516 v42077/1523064/4023615 v42950/2630145\
    /3402561;v07224/201435/120435 v12350/104253/103524 v09824/502413/142530 v12609/504312/145320;v\
    17289/2104356/2104356 v24283/2103546/2103546 v25157/2013564/1203645 v32122/3210456/3210456 v19\
    531/4105236/2145036 v26748/5104236/2145306 v32158/6023154/1423650 v38149/6032145/1432560 v2013\
    6/4015263/1246035 v31314/6123045/4123560 v28535/5014263/1246305 v38290/6032154/1432650 v21103/\
    6025134/1425630 v31413/6124035/4125360 v33339/6024153/1426350 v39195/6132045/4132560;v07231/30\
    1524/124053 v12343/504312/145320 v09810/502413/142530 v12595/504312/145320;v17290/3105246/2140\
    536 v24282/5104236/2145306 v25158/5013264/1243605 v32123/4210356/3214056 v19530/4105236/214503\
    6 v26746/5104236/2145306 v32157/6023154/1423650 v38148/6032145/1432560 v20137/4016253/1246053 \
    v31313/6124035/4125360 v28536/5014263/1246305 v38289/6032154/1432650 v21101/6025134/1425630 v3\
    1411/6124035/4125360 v33338/6024153/1426350 v39194/6132045/4132560;v07238/301524/124053 v12367\
    /504312/145320 v09845/502413/142530 v12634/504312/145320;v17280/3105246/2140536 v24271/5104236\
    /2145306 v25161/5013264/1243605 v32114/4210356/3214056 v19508/4105236/2145036 v26721/5104236/2\
    145306 v32163/6023154/1423650 v38155/6032145/1432560 v20139/4016253/1246053 v31315/6124035/412\
    5360 v28539/5014263/1246305 v38297/6032154/1432650 v21104/6025134/1425630 v31414/6124035/41253\
    60 v33341/6024153/1426350 v39199/6132045/4132560"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1 = true

theorem Row016From000Slice0 : ∀ j : Fin (indexSliceWidth 18 (0 : Fin ((18 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) j)) := by
  decide +kernel

theorem Row016From000Slice1 : ∀ j : Fin (indexSliceWidth 18 (1 : Fin ((18 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) j)) := by
  decide +kernel

theorem Row016From000Tail : ∀ j : Fin 18, Row016From000Claim (indexAfter (n := 34) 16 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row016From000Slice0
  · exact Row016From000Slice1

theorem Row016From000Check : ∀ j : Fin 34, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 34) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v19924 v23573 v27685 v32327 v27685 v32327 v38817 v38860 v23586 v43825 v32451 \
    v43892 v32451 v43892 v40953 v44209;v09531 v12540 v12778 v12992;v18615 v25841 v28259 v32161 v22\
    894 v30429 v38237 v38454 v27293 v37211 v37209 v40959 v29098 v37300 v40979 v41555;v09564 v1256\
    0 v12774 v12902;v18617 v25842 v28261 v32163 v22897 v30427 v38237 v38453 v27294 v37212 v37210 v\
    40958 v29100 v37298 v40979 v41554;v09610 v12574 v12807 v12942;v18613 v25839 v28258 v32159 v228\
    86 v30418 v38234 v38450 v27291 v37206 v37207 v40960 v29083 v37289 v40977 v41556;v18614 v25840 \
    v28257 v32160 v22893 v30426 v38235 v38451 v27291 v37207 v37206 v40960 v29093 v37296 v40978 v41\
    557;v20138 v28537 v28537 v35253 v29094 v37265 v40964 v41553 v29094 v40964 v37265 v41553 v3588\
    4 v42075 v42075 v42920;v20150 v28546 v28561 v35267 v29096 v37255 v40964 v41551 v29097 v40972 v\
    37282 v41552 v35885 v42068 v42075 v42919;v20156 v28568 v28569 v35277 v29083 v37289 v40977 v415\
    56 v29093 v40978 v37296 v41557 v35882 v42081 v42082 v42921;v07238 v12367 v09978 v12730;v17280 \
    v24271 v25159 v32088 v19518 v26733 v32185 v38154 v20145 v31339 v28555 v38320 v21126 v31460 v33\
    364 v39247;v07267 v12403 v09901 v12665;v17282 v24273 v25172 v32089 v19517 v26731 v32178 v3815\
    3 v20152 v31335 v28562 v38312 v21114 v31449 v33358 v39241;v07284 v12442 v10041 v12718;v17278 v\
    24269 v25179 v32086 v19506 v26719 v32202 v38150 v20160 v31343 v28574 v38342 v21128 v31464 v333\
    69 v39255"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v19924/1023546/1023546 v23573/1042536/1035246 v27685/1023654/1023654 v32\
      327/1042635/1035264 v27685/1025436/1025436 v32327/1043526/1053246 v38817/3261504/531064\
      2 v38860/3261504/5310642 v23586/2015364/1204635 v43825/3260415/3510462 v32451/3015462/12\
      60435 v43892/4260513/3516042 v32451/3016254/1240653 v43892/4261305/5314062 v40953/603415\
      2/1462350 v44209/5261403/5316402;v09531/012354/012354 v12540/014253/013524 v12778/301542\
      /125043 v12992/325140/531042;v18615/1204356/2014356 v25841/1203546/2013546 v28259/021356\
      4/0213645 v32161/2310456/3201456 v22894/2105346/2104536 v30429/3205416/2510436 v38237/24\
      01356/2304156 v38454/2510346/3204516 v27293/1304265/2041365 v37211/2403156/2403156 v3720\
      9/0314562/0261345 v40959/1630254/3042651 v29098/3205146/2410536 v37300/5314026/4251306 v\
      40979/3412056/4230156 v41555/2630145/3402561;v09564/012354/012354 v12560/325140/531042 v\
      12774/325140/531042 v12902/325140/531042;v18617/1204356/2014356 v25842/1203546/2013546 v\
      28261/1302465/2031465 v32163/2310456/3201456 v22897/2105346/2104536 v30427/3205416/25104\
      36 v38237/2510346/3204516 v38453/2510346/3204516 v27294/1304265/2041365 v37212/2403156/2\
      403156 v37210/1403265/2043165 v40958/1630254/3042651 v29100/3205146/2410536 v37298/53140\
      26/4251306 v40979/3521046/4320516 v41554/2630145/3402561;v09610/102453/102534 v12574/235\
      041/350142 v12807/325140/531042 v12942/325140/531042;v18613/2105346/2104536 v25839/12035\
      46/2013546 v28258/1302465/2031465 v32159/2310456/3201456 v22886/2105346/2104536 v30418/3\
      205416/2510436 v38234/2401356/2304156 v38450/2510346/3204516 v27291/3205146/2410536 v372\
      06/2403156/2403156 v37207/1403265/2043165 v40960/2630145/3402561 v29083/3205146/2410536 \
      v37289/5314026/4251306 v40977/3412056/4230156 v41556/2630145/3402561;v18614/1204356/2014\
      356 v25840/1203546/2013546 v28257/1302465/2031465 v32160/2310456/3201456 v22893/2105346/\
      2104536 v30426/3205416/2510436 v38235/2401356/2304156 v38451/2510346/3204516 v27291/1205\
      364/2014635 v37207/2403156/2403156 v37206/1403265/2043165 v40960/1630254/3042651 v29093/\
      3205146/2410536 v37296/5314026/4251306 v40978/3412056/4230156 v41557/2630145/3402561;v20\
      138/0213456/0213456 v28537/0213546/0213546 v28537/0213564/0213645 v35253/0321456/032145\
      6 v29094/1205346/2014536 v37265/0314526/0251346 v40964/0412356/0234156 v41553/1630245/30\
      42561 v29094/1205364/2014635 v40964/0412365/0234165 v37265/0314562/0261345 v41553/163025\
      4/3042651 v35884/1304256/2041356 v42075/0523146/0423516 v42075/0523164/0423615 v42920/16\
      30245/3042561;v20150/0213456/0213456 v28546/0213546/0213546 v28561/0213564/0213645 v3526\
      7/0321456/0321456 v29096/1205346/2014536 v37255/0314526/0251346 v40964/0521346/0324516 v\
      41551/1630245/3042561 v29097/1205364/2014635 v40972/0521364/0324615 v37282/0314562/02613\
      45 v41552/1630254/3042651 v35885/1304256/2041356 v42068/0632145/0432561 v42075/0632154/0\
      432651 v42919/1630245/3042561;v20156/0213456/0213456 v28568/0213546/0213546 v28569/02135\
      64/0213645 v35277/0321456/0321456 v29083/1205346/2014536 v37289/0314526/0251346 v40977/0\
      412356/0234156 v41556/1630245/3042561 v29093/1205364/2014635 v40978/0412365/0234165 v372\
      96/0314562/0261345 v41557/1630254/3042651 v35882/1304256/2041356 v42081/0523146/0423516 \
      v42082/0523164/0423615 v42921/1630245/3042561;v07238/201435/120435 v12367/104253/103524 \
      v09978/502413/142530 v12730/504312/145320;v17280/2104356/2104356 v24271/2103546/2103546 \
      v25159/2013564/1203645 v32088/3210456/3210456 v19518/4105236/2145036 v26733/5104236/2145\
      306 v32185/6023154/1423650 v38154/5210346/3214506 v20145/4015263/1246035 v31339/6123045/\
      4123560 v28555/5014263/1246305 v38320/6032154/1432650 v21126/6025134/1425630 v31460/6124\
      035/4125360 v33364/6024153/1426350 v39247/6132045/4132560;v07267/201534/120453 v12403/10\
      4352/105324 v09901/502413/142530 v12665/425130/531402;v17282/2104356/2104356 v24273/2103\
      546/2103546 v25172/2013564/1203645 v32089/3210456/3210456 v19517/4105236/2145036 v26731/\
      5104236/2145306 v32178/6023154/1423650 v38153/5210346/3214506 v20152/4016253/1246053 v31\
      335/6124035/4125360 v28562/5014263/1246305 v38312/6032154/1432650 v21114/6025134/142563\
      0 v31449/6124035/4125360 v33358/6024153/1426350 v39241/6132045/4132560;v07284/201435/120\
      435 v12442/104253/103524 v10041/502413/142530 v12718/425130/531402;v17278/2104356/210435\
      6 v24269/2103546/2103546 v25179/2013564/1203645 v32086/3210456/3210456 v19506/4105236/21\
      45036 v26719/5104236/2145306 v32202/6023154/1423650 v38150/5210346/3214506 v20160/401526\
      3/1246035 v31343/6123045/4123560 v28574/5014263/1246305 v38342/6032154/1432650 v21128/61\
      24035/4125360 v31464/6124035/4125360 v33369/6123054/4123650 v39255/6132045/4132560"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1 = true

theorem Row017From000Slice0 : ∀ j : Fin (indexSliceWidth 17 (0 : Fin ((17 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) j)) := by
  decide +kernel

theorem Row017From000Slice1 : ∀ j : Fin (indexSliceWidth 17 (1 : Fin ((17 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) / 16)) j)) := by
  decide +kernel

theorem Row017From000Tail : ∀ j : Fin 17, Row017From000Claim (indexAfter (n := 34) 17 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row017From000Slice0
  · exact Row017From000Slice1

theorem Row017From000Check : ∀ j : Fin 34, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 34) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v01382 v02154;v04249 v05868 v06303 v08765;v01323 v02070;v04227 v05839 v0626\
    8 v08723;v01402 v02186;v04244 v05856 v06324 v08793;v04254 v05873 v06317 v08800;v04352 v06745 v\
    06745 v09275;v04334 v06680 v06720 v09234;v04358 v06752 v06758 v09295;v02524 v02774;v05470 v083\
    36 v09606 v10049;v02533 v02698;v05477 v08331 v09611 v10042;v02550 v02753;v05434 v08273 v09566 \
    v10007"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v01382/04123/02341 v02154/04312/03421;v04249/051234/023451 v05868/051234/023\
    451 v06303/051243/023541 v08765/052134/032451;v01323/04132/02431 v02070/04321/04321;v04227/051\
    324/024351 v05839/051324/024351 v06268/051243/023541 v08723/052134/032451;v01402/04132/02431 v\
    02186/04321/04321;v04244/140325/204315 v05856/140325/204315 v06324/051243/023541 v08793/052134\
    /032451;v04254/051234/023451 v05873/051234/023451 v06317/051243/023541 v08800/052134/032451;v0\
    4352/051234/023451 v06745/051234/023451 v06745/051243/023541 v09275/052134/032451;v04334/05132\
    4/024351 v06680/051324/024351 v06720/051243/023541 v09234/052134/032451;v04358/051324/024351 v\
    06752/051324/024351 v06758/051243/023541 v09295/052134/032451;v02524/30124/12304 v02774/32401/\
    34102;v05470/210345/210345 v08336/420135/231405 v09606/320145/231045 v10049/421035/321405;v025\
    33/40213/13240 v02698/23410/43012;v05477/210345/210345 v08331/240315/240315 v09611/421035/3214\
    05 v10042/421035/321405;v02550/03142/02413 v02753/23410/43012;v05434/120435/201435 v08273/2403\
    15/240315 v09566/320145/231045 v10007/421035/321405"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1 = true

theorem Row018From000Tail : ∀ j : Fin 16, Row018From000Claim (indexAfter (n := 34) 18 j) := by
  decide +kernel

theorem Row018From000Check : ∀ j : Fin 34, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 34) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v16045 v16482 v16966 v18551 v16966 v18551 v24221 v26438 v17284 v24276 v1952\
    2 v26737 v19522 v26737 v26993 v36790;v04227 v05839 v06226 v08674;v16044 v16480 v16964 v18548 v\
    16961 v18544 v24214 v26430 v17279 v24270 v19515 v26729 v19507 v26720 v26985 v36781;v04244 v058\
    56 v06310 v08772;v16037 v16471 v16952 v18526 v16939 v18518 v24222 v26439 v17286 v24278 v19526 \
    v26740 v19524 v26739 v26995 v36791;v16041 v16476 v16946 v18533 v16957 v18539 v24223 v26440 v17\
    285 v24277 v19523 v26738 v19525 v26741 v26994 v36792;v16095 v17250 v17250 v19350 v17336 v1963\
    2 v24342 v26869 v17336 v24342 v19632 v26869 v19742 v27082 v27082 v36882;v16091 v17239 v17246 v\
    19344 v17323 v19608 v24327 v26842 v17330 v24335 v19625 v26861 v19729 v27055 v27065 v36866;v160\
    94 v17243 v17248 v19347 v17337 v19633 v24343 v26870 v17339 v24344 v19636 v26872 v19744 v27083 \
    v27085 v36883;v05470 v08336 v09606 v10049;v16343 v17697 v18249 v19097 v18249 v19097 v27443 v27\
    756 v24555 v32075 v27540 v32250 v27540 v32250 v38280 v38525;v05477 v08331 v09572 v09944;v1634\
    4 v17696 v18250 v19096 v18244 v19091 v27439 v27752 v24556 v32072 v27541 v32245 v27544 v32239 v\
    38276 v38521;v05434 v08273 v09533 v09853;v16336 v17685 v18229 v19069 v18222 v19061 v27427 v277\
    35 v24551 v32061 v27535 v32253 v27522 v32215 v38260 v38499"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v16045/1402536/2035146 v16482/1402536/2035146 v16966/1502643/2036514 v\
      18551/1502634/2035614 v16966/1504326/2054316 v18551/1503426/2053416 v24221/0613524/02536\
      41 v26438/0613524/0253641 v17284/0614253/0246351 v24276/0613245/0243561 v19522/0613452/0\
      263451 v26737/0613542/0263541 v19522/0615234/0245631 v26737/0614235/0245361 v26993/06142\
      53/0246351 v36790/0614523/0256341;v04227/051342/025341 v05839/051342/025341 v06226/05143\
      2/025431 v08674/052341/052341;v16044/1403526/2053146 v16480/1403526/2053146 v16964/15026\
      43/2036514 v18548/1502634/2035614 v16961/1504326/2054316 v18544/1503426/2053416 v24214/0\
      613524/0253641 v26430/0613524/0253641 v17279/0615243/0246531 v24270/0614235/0245361 v195\
      15/0613452/0263451 v26729/0613542/0263541 v19507/0615234/0245631 v26720/0614235/0245361 \
      v26985/0615342/0264531 v36781/0614523/0256341;v04244/140352/205314 v05856/140352/205314 \
      v06310/051432/025431 v08772/052341/052341;v16037/1403526/2053146 v16471/1403526/2053146 \
      v16952/1502643/2036514 v18526/1502634/2035614 v16939/1504326/2054316 v18518/1503426/2053\
      416 v24222/0613524/0253641 v26439/0613524/0253641 v17286/0615243/0246531 v24278/0614235/\
      0245361 v19526/0613452/0263451 v26740/0613542/0263541 v19524/0615234/0245631 v26739/0614\
      235/0245361 v26995/0615342/0264531 v36791/0614523/0256341;v16041/1402635/2035164 v16476/\
      1402635/2035164 v16946/1502643/2036514 v18533/1502634/2035614 v16957/1504326/2054316 v18\
      539/1503426/2053416 v24223/0613524/0253641 v26440/0613524/0253641 v17285/0614352/026435\
      1 v24277/0613542/0263541 v19523/0613452/0263451 v26738/0613542/0263541 v19525/0615234/02\
      45631 v26741/0614235/0245361 v26994/0615342/0264531 v36792/0614523/0256341;v16095/061253\
      4/0235641 v17250/0612534/0235641 v17250/0612543/0236541 v19350/0612534/0235641 v17336/06\
      14325/0254361 v19632/0613425/0253461 v24342/0613524/0253641 v26869/0613524/0253641 v1733\
      6/0614352/0264351 v24342/0613542/0263541 v19632/0613452/0263451 v26869/0613542/0263541 v\
      19742/0615234/0245631 v27082/0615324/0254631 v27082/0615342/0264531 v36882/0614523/02563\
      41;v16091/0613524/0253641 v17239/0613524/0253641 v17246/0612543/0236541 v19344/0612534/0\
      235641 v17323/0614325/0254361 v19608/0613425/0253461 v24327/0613524/0253641 v26842/06135\
      24/0253641 v17330/0615342/0264531 v24335/0614532/0265341 v19625/0613452/0263451 v26861/0\
      613542/0263541 v19729/0615234/0245631 v27055/0615324/0254631 v27065/0615342/0264531 v368\
      66/0614523/0256341;v16094/1503624/2053614 v17243/1503624/2053614 v17248/1502643/2036514 \
      v19347/1502634/2035614 v17337/0614325/0254361 v19633/0613425/0253461 v24343/0613524/0253\
      641 v26870/0613524/0253641 v17339/0615342/0264531 v24344/0614532/0265341 v19636/0613452/\
      0263451 v26872/0613542/0263541 v19744/0615234/0245631 v27083/0615324/0254631 v27085/0615\
      342/0264531 v36883/0614523/0256341;v05470/120453/201534 v08336/420153/231504 v09606/2304\
      51/250134 v10049/241350/520314;v16343/1204536/2015346 v17697/4201536/2315046 v18249/3201\
      645/2310564 v19097/4201635/2315064 v18249/2304516/2501346 v19097/2403516/2503146 v27443/\
      3402615/2530164 v27756/3402615/2530164 v24555/1206354/2014653 v32075/6120354/3124650 v27\
      540/4103562/2163045 v32250/6120453/3126450 v27540/1406235/2045163 v32250/1625304/502463\
      1 v38280/1624503/5026341 v38525/1624503/5026341;v05477/210354/210354 v08331/240351/25031\
      4 v09572/241350/520314 v09944/241350/520314;v16344/2103546/2103546 v17696/2403516/250314\
      6 v18250/3201645/2310564 v19096/4201635/2315064 v18244/2304516/2501346 v19091/2403516/25\
      03146 v27439/3402615/2530164 v27752/3402615/2530164 v24556/2105364/2104635 v32072/162530\
      4/5024631 v27541/4103562/2163045 v32245/6120453/3126450 v27544/1406235/2045163 v32239/16\
      25304/5024631 v38276/1624503/5026341 v38521/1624503/5026341;v05434/120453/201534 v08273/\
      240351/250314 v09533/230451/250134 v09853/241350/520314;v16336/1204536/2015346 v17685/24\
      03516/2503146 v18229/3201645/2310564 v19069/4201635/2315064 v18222/2304516/2501346 v1906\
      1/2403516/2503146 v27427/3402615/2530164 v27735/3402615/2530164 v24551/1206354/2014653 v\
      32061/1625304/5024631 v27535/4103562/2163045 v32253/6120453/3126450 v27522/1406235/20451\
      63 v32215/1625304/5024631 v38260/1624503/5026341 v38499/1624503/5026341"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1 = true

theorem Row019From000Tail : ∀ j : Fin 15, Row019From000Claim (indexAfter (n := 34) 19 j) := by
  decide +kernel

theorem Row019From000Check : ∀ j : Fin 34, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 34) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v01303 v02054;v04220 v05832 v06219 v08667;v01365 v02133;v04237 v05849 v062\
    47 v08702;v04243 v05855 v06240 v08709;v04334 v06680 v06680 v09194;v04328 v06666 v06673 v09188;\
    v04347 v06694 v06701 v09214;v02533 v02698;v05477 v08331 v09572 v09944;v02541 v02664;v05489 v08\
    324 v09565 v09937;v02544 v02677;v05441 v08266 v09552 v09923"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v01303/04123/02341 v02054/04312/03421;v04220/051234/023451 v05832/051234/0\
    23451 v06219/051243/023541 v08667/052134/032451;v01365/04123/02341 v02133/04312/03421;v04237/0\
    51234/023451 v05849/051234/023451 v06247/051243/023541 v08702/052134/032451;v04243/051234/0234\
    51 v05855/051234/023451 v06240/051243/023541 v08709/052134/032451;v04334/051234/023451 v06680/\
    051234/023451 v06680/051243/023541 v09194/052134/032451;v04328/051234/023451 v06666/051234/023\
    451 v06673/051243/023541 v09188/052134/032451;v04347/051234/023451 v06694/051234/023451 v06701\
    /051243/023541 v09214/052134/032451;v02533/04231/04231 v02698/32401/34102;v05477/120435/20143\
    5 v08331/420135/231405 v09572/421035/321405 v09944/421035/321405;v02541/32401/34102 v02664/324\
    01/34102;v05489/210345/210345 v08324/420135/231405 v09565/421035/321405 v09937/421035/321405;v\
    02544/14320/40321 v02677/32401/34102;v05441/120435/201435 v08266/240315/240315 v09552/421035/3\
    21405 v09923/421035/321405"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1 = true

theorem Row020From000Tail : ∀ j : Fin 14, Row020From000Claim (indexAfter (n := 34) 20 j) := by
  decide +kernel

theorem Row020From000Check : ∀ j : Fin 34, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 34) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v16043 v16479 v16960 v18543 v16960 v18543 v24213 v26429 v17278 v24269 v19\
    506 v26719 v19506 v26719 v26984 v36780;v04237 v05849 v06275 v08730;v16036 v16470 v16950 v1852\
    4 v16938 v18517 v24216 v26432 v17282 v24273 v19511 v26723 v19517 v26731 v26989 v36784;v16040 v\
    16475 v16944 v18531 v16956 v18538 v24218 v26434 v17280 v24271 v19508 v26721 v19518 v26733 v269\
    87 v36785;v16091 v17239 v17239 v19337 v17330 v19617 v24335 v26852 v17330 v24335 v19617 v26852 \
    v19737 v27074 v27074 v36876;v16090 v17237 v17238 v19336 v17322 v19606 v24326 v26840 v17329 v24\
    334 v19616 v26851 v19728 v27054 v27064 v36865;v16093 v17241 v17242 v19339 v17331 v19618 v2433\
    6 v26853 v17334 v24338 v19621 v26855 v19739 v27075 v27077 v36877;v05477 v08331 v09611 v10042;v\
    16344 v17696 v18244 v19091 v18250 v19096 v27439 v27752 v24556 v32072 v27544 v32239 v27541 v322\
    45 v38276 v38521;v05489 v08324 v09565 v09937;v16346 v17695 v18245 v19090 v18245 v19090 v27437 \
    v27750 v24559 v32071 v27548 v32238 v27548 v32238 v38275 v38520;v05441 v08266 v09532 v09846;v16\
    337 v17684 v18227 v19066 v18223 v19060 v27425 v27733 v24552 v32060 v27539 v32242 v27523 v3221\
    4 v38259 v38498"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v16043/1402536/2035146 v16479/1402536/2035146 v16960/1502643/2036514 v185\
    43/1502634/2035614 v16960/1504326/2054316 v18543/1503426/2053416 v24213/0613524/0253641 v26429\
    /0613524/0253641 v17278/0614253/0246351 v24269/0613245/0243561 v19506/0613452/0263451 v26719/0\
    613542/0263541 v19506/0615234/0245631 v26719/0614235/0245361 v26984/0614253/0246351 v36780/061\
    4523/0256341;v04237/051243/023541 v05849/051243/023541 v06275/051432/025431 v08730/052341/0523\
    41;v16036/1403526/2053146 v16470/1403526/2053146 v16950/1502643/2036514 v18524/1502634/203561\
    4 v16938/1504326/2054316 v18517/1503426/2053416 v24216/0612435/0235461 v26432/0612435/0235461 \
    v17282/0614253/0246351 v24273/0613245/0243561 v19511/0613452/0263451 v26723/0613542/0263541 v1\
    9517/0615234/0245631 v26731/0614235/0245361 v26989/0614253/0246351 v36784/0612345/0234561;v160\
    40/1402635/2035164 v16475/1402635/2035164 v16944/1502643/2036514 v18531/1502634/2035614 v16956\
    /1504326/2054316 v18538/1503426/2053416 v24218/0612435/0235461 v26434/0612435/0235461 v17280/0\
    614352/0264351 v24271/0613542/0263541 v19508/0613452/0263451 v26721/0613542/0263541 v19518/061\
    5234/0245631 v26733/0614235/0245361 v26987/0614253/0246351 v36785/0612345/0234561;v16091/06125\
    34/0235641 v17239/0612534/0235641 v17239/0612543/0236541 v19337/0612534/0235641 v17330/0614325\
    /0254361 v19617/0613425/0253461 v24335/0613524/0253641 v26852/0613524/0253641 v17330/0614352/0\
    264351 v24335/0613542/0263541 v19617/0613452/0263451 v26852/0613542/0263541 v19737/0615234/024\
    5631 v27074/0615324/0254631 v27074/0615342/0264531 v36876/0614523/0256341;v16090/0612534/02356\
    41 v17237/0612534/0235641 v17238/0612543/0236541 v19336/0612534/0235641 v17322/0614325/025436\
    1 v19606/0613425/0253461 v24326/0613524/0253641 v26840/0613524/0253641 v17329/0614352/0264351 \
    v24334/0613542/0263541 v19616/0613452/0263451 v26851/0613542/0263541 v19728/0615234/0245631 v2\
    7054/0615324/0254631 v27064/0615342/0264531 v36865/0614523/0256341;v16093/0612534/0235641 v172\
    41/0612534/0235641 v17242/0612543/0236541 v19339/0612534/0235641 v17331/0614325/0254361 v19618\
    /0613425/0253461 v24336/0613524/0253641 v26853/0613524/0253641 v17334/0614352/0264351 v24338/0\
    613542/0263541 v19621/0613452/0263451 v26855/0613542/0263541 v19739/0615234/0245631 v27075/061\
    5324/0254631 v27077/0615342/0264531 v36877/0614523/0256341;v05477/120453/201534 v08331/420153/\
    231504 v09611/241350/520314 v10042/241350/520314;v16344/1204536/2015346 v17696/4201536/231504\
    6 v18244/3201645/2310564 v19091/4201635/2315064 v18250/2304516/2501346 v19096/2403516/2503146 \
    v27439/4301526/2351046 v27752/4301526/2351046 v24556/1206354/2014653 v32072/6120354/3124650 v2\
    7544/4103562/2163045 v32239/6120453/3126450 v27541/1406235/2045163 v32245/1625304/5024631 v382\
    76/6120345/3124560 v38521/6120345/3124560;v05489/120453/201534 v08324/420153/231504 v09565/241\
    350/520314 v09937/241350/520314;v16346/1204536/2015346 v17695/4201536/2315046 v18245/3201645/2\
    310564 v19090/4201635/2315064 v18245/2304516/2501346 v19090/2403516/2503146 v27437/3402615/253\
    0164 v27750/3402615/2530164 v24559/1206354/2014653 v32071/6120354/3124650 v27548/4103562/21630\
    45 v32238/6120453/3126450 v27548/1406235/2045163 v32238/1625304/5024631 v38275/1624503/502634\
    1 v38520/1624503/5026341;v05441/120453/201534 v08266/240351/250314 v09532/241350/520314 v09846\
    /241350/520314;v16337/1204536/2015346 v17684/2403516/2503146 v18227/3201645/2310564 v19066/420\
    1635/2315064 v18223/2304516/2501346 v19060/2403516/2503146 v27425/3402615/2530164 v27733/34026\
    15/2530164 v24552/1206354/2014653 v32060/1625304/5024631 v27539/4103562/2163045 v32242/6120453\
    /3126450 v27523/1406235/2045163 v32214/1625304/5024631 v38259/1624503/5026341 v38498/1624503/5\
    026341"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1 = true

theorem Row021From000Tail : ∀ j : Fin 13, Row021From000Claim (indexAfter (n := 34) 21 j) := by
  decide +kernel

theorem Row021From000Check : ∀ j : Fin 34, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 34) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01440 v02265;v04221 v05833 v06352 v08828;v04228 v05840 v06345 v08835;v0\
    4358 v06752 v06752 v09281;v04347 v06694 v06727 v09241;v04370 v06777 v06784 v09315;v02550 v0275\
    3;v05434 v08273 v09533 v09853;v02544 v02677;v05441 v08266 v09532 v09846;v02538 v02740;v05420 v\
    08238 v09519 v09832"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v01440/04123/02341 v02265/04312/03421;v04221/140235/203415 v05833/140235\
    /203415 v06352/051243/023541 v08828/052134/032451;v04228/140235/203415 v05840/140235/203415 v0\
    6345/051243/023541 v08835/052134/032451;v04358/051234/023451 v06752/051234/023451 v06752/05124\
    3/023541 v09281/052134/032451;v04347/051324/024351 v06694/051324/024351 v06727/051243/023541 v\
    09241/052134/032451;v04370/051234/023451 v06777/051234/023451 v06784/051243/023541 v09315/0521\
    34/032451;v02550/30124/12304 v02753/32401/34102;v05434/210345/210345 v08273/420135/231405 v095\
    33/320145/231045 v09853/421035/321405;v02544/41302/31420 v02677/23410/43012;v05441/210345/2103\
    45 v08266/420135/231405 v09532/421035/321405 v09846/421035/321405;v02538/21034/21034 v02740/32\
    401/34102;v05420/210345/210345 v08238/420135/231405 v09519/320145/231045 v09832/421035/321405"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1 = true

theorem Row022From000Tail : ∀ j : Fin 12, Row022From000Claim (indexAfter (n := 34) 22 j) := by
  decide +kernel

theorem Row022From000Check : ∀ j : Fin 34, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 34) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v16033 v16467 v16935 v18513 v16935 v18513 v24226 v26444 v17293 v24\
      287 v19537 v26753 v19537 v26753 v27006 v36798;v16034 v16468 v16934 v18514 v16949 v18523 \
      v24228 v26446 v17290 v24282 v19530 v26746 v19541 v26759 v27001 v36799;v16094 v17243 v172\
      43 v19340 v17339 v19634 v24344 v26871 v17339 v24344 v19634 v26871 v19745 v27086 v27086 v\
      36884;v16093 v17241 v17242 v19339 v17326 v19610 v24329 v26844 v17334 v24338 v19627 v2686\
      3 v19733 v27059 v27069 v36869;v16090 v17237 v17238 v19336 v17343 v19640 v24349 v26878 v1\
      7349 v24354 v19647 v26885 v19753 v27093 v27104 v36890;v05434 v08273 v09566 v10007;v1633\
      6 v17685 v18222 v19061 v18229 v19069 v27427 v27735 v24551 v32061 v27522 v32215 v27535 v3\
      2253 v38260 v38499;v05441 v08266 v09552 v09923;v16337 v17684 v18223 v19060 v18227 v1906\
      6 v27425 v27733 v24552 v32060 v27523 v32214 v27539 v32242 v38259 v38498;v05420 v08238 v0\
      9519 v09832;v16334 v17680 v18217 v19054 v18217 v19054 v27420 v27727 v24550 v32063 v2752\
      1 v32218 v27521 v32218 v38262 v38501"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v16033/1402536/2035146 v16467/1402536/2035146 v16935/1502643/2036514 v1\
    8513/1502634/2035614 v16935/1504326/2054316 v18513/1503426/2053416 v24226/0613524/0253641 v264\
    44/0613524/0253641 v17293/0614253/0246351 v24287/0613245/0243561 v19537/0613452/0263451 v26753\
    /0613542/0263541 v19537/0615234/0245631 v26753/0614235/0245361 v27006/0614253/0246351 v36798/0\
    614523/0256341;v16034/1402635/2035164 v16468/1402635/2035164 v16934/1502643/2036514 v18514/150\
    2634/2035614 v16949/1504326/2054316 v18523/1503426/2053416 v24228/0612435/0235461 v26446/06124\
    35/0235461 v17290/0614352/0264351 v24282/0613542/0263541 v19530/0613452/0263451 v26746/0613542\
    /0263541 v19541/0615234/0245631 v26759/0614235/0245361 v27001/0615342/0264531 v36799/0612345/0\
    234561;v16094/1502634/2035614 v17243/1502634/2035614 v17243/1502643/2036514 v19340/1502634/203\
    5614 v17339/0614325/0254361 v19634/0613425/0253461 v24344/0613524/0253641 v26871/0613524/02536\
    41 v17339/0614352/0264351 v24344/0613542/0263541 v19634/0613452/0263451 v26871/0613542/026354\
    1 v19745/0615234/0245631 v27086/0615324/0254631 v27086/0615342/0264531 v36884/0614523/0256341;\
    v16093/0613524/0253641 v17241/0613524/0253641 v17242/1502643/2036514 v19339/1502634/2035614 v1\
    7326/0614325/0254361 v19610/0613425/0253461 v24329/0613524/0253641 v26844/0613524/0253641 v173\
    34/0615342/0264531 v24338/0614532/0265341 v19627/0613452/0263451 v26863/0613542/0263541 v19733\
    /0615234/0245631 v27059/0615324/0254631 v27069/0615342/0264531 v36869/0614523/0256341;v16090/1\
    502634/2035614 v17237/1502634/2035614 v17238/1502643/2036514 v19336/1502634/2035614 v17343/061\
    4325/0254361 v19640/0613425/0253461 v24349/0613524/0253641 v26878/0613524/0253641 v17349/06143\
    52/0264351 v24354/0613542/0263541 v19647/0613452/0263451 v26885/0613542/0263541 v19753/0615234\
    /0245631 v27093/0615324/0254631 v27104/0615342/0264531 v36890/0614523/0256341;v05434/210354/21\
    0354 v08273/420153/231504 v09566/230451/250134 v10007/241350/520314;v16336/2103546/2103546 v17\
    685/4201536/2315046 v18222/3201645/2310564 v19061/4201635/2315064 v18229/2304516/2501346 v1906\
    9/2403516/2503146 v27427/4301526/2351046 v27735/4301526/2351046 v24551/2105364/2104635 v32061/\
    6120354/3124650 v27522/4103562/2163045 v32215/6120453/3126450 v27535/1406235/2045163 v32253/16\
    25304/5024631 v38260/6120345/3124560 v38499/6120345/3124560;v05441/210354/210354 v08266/420153\
    /231504 v09552/241350/520314 v09923/241350/520314;v16337/2103546/2103546 v17684/4201536/231504\
    6 v18223/3201645/2310564 v19060/4201635/2315064 v18227/2304516/2501346 v19066/2403516/2503146 \
    v27425/4301526/2351046 v27733/4301526/2351046 v24552/2105364/2104635 v32060/6120354/3124650 v2\
    7523/4103562/2163045 v32214/6120453/3126450 v27539/1406235/2045163 v32242/1625304/5024631 v382\
    59/6120345/3124560 v38498/6120345/3124560;v05420/120453/201534 v08238/420153/231504 v09519/230\
    451/250134 v09832/241350/520314;v16334/1204536/2015346 v17680/4201536/2315046 v18217/3201645/2\
    310564 v19054/4201635/2315064 v18217/2304516/2501346 v19054/2403516/2503146 v27420/3402615/253\
    0164 v27727/3402615/2530164 v24550/1206354/2014653 v32063/6120354/3124650 v27521/4103562/21630\
    45 v32218/6120453/3126450 v27521/1406235/2045163 v32218/1625304/5024631 v38262/1624503/502634\
    1 v38501/1624503/5026341"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1 = true

theorem Row023From000Tail : ∀ j : Fin 11, Row023From000Claim (indexAfter (n := 34) 23 j) := by
  decide +kernel

theorem Row023From000Check : ∀ j : Fin 34, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 34) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock054.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v16039 v16474 v16943 v18530 v16943 v18530 v24232 v26451 v17289 v2\
      4283 v19531 v26748 v19531 v26748 v26999 v36805;v16096 v17251 v17251 v19351 v17338 v1963\
      5 v24345 v26873 v17338 v24345 v19635 v26873 v19743 v27084 v27084 v36885;v16094 v17243 v1\
      7248 v19347 v17325 v19611 v24330 v26846 v17332 v24339 v19628 v26865 v19730 v27057 v2706\
      7 v36870;v16091 v17239 v17246 v19344 v17342 v19641 v24350 v26880 v17346 v24355 v19651 v2\
      6891 v19748 v27091 v27098 v36891;v05458 v08295 v09592 v10028;v16341 v17690 v18240 v1908\
      2 v18235 v19076 v27434 v27743 v24546 v32076 v27529 v32252 v27514 v32251 v38281 v38526;v0\
      5465 v08290 v09558 v09930;v16342 v17689 v18241 v19081 v18233 v19073 v27432 v27741 v2454\
      7 v32073 v27530 v32247 v27518 v32240 v38278 v38523;v05427 v08245 v09526 v09839;v16335 v1\
      7681 v18226 v19064 v18218 v19055 v27422 v27729 v24545 v32062 v27528 v32260 v27511 v3221\
      6 v38263 v38502"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v16039/1402536/2035146 v16474/1402536/2035146 v16943/1502643/2036514 v\
    18530/1502634/2035614 v16943/1504326/2054316 v18530/1503426/2053416 v24232/0613524/0253641 v26\
    451/0613524/0253641 v17289/0614253/0246351 v24283/0613245/0243561 v19531/0613452/0263451 v2674\
    8/0613542/0263541 v19531/0615234/0245631 v26748/0614235/0245361 v26999/0614253/0246351 v36805/\
    0614523/0256341;v16096/0612534/0235641 v17251/0612534/0235641 v17251/0612543/0236541 v19351/06\
    12534/0235641 v17338/0614325/0254361 v19635/0613425/0253461 v24345/0613524/0253641 v26873/0613\
    524/0253641 v17338/0614352/0264351 v24345/0613542/0263541 v19635/0613452/0263451 v26873/061354\
    2/0263541 v19743/0615234/0245631 v27084/0615324/0254631 v27084/0615342/0264531 v36885/0614523/\
    0256341;v16094/0613524/0253641 v17243/0613524/0253641 v17248/0612543/0236541 v19347/0612534/02\
    35641 v17325/0614325/0254361 v19611/0613425/0253461 v24330/0613524/0253641 v26846/0613524/0253\
    641 v17332/0615342/0264531 v24339/0614532/0265341 v19628/0613452/0263451 v26865/0613542/026354\
    1 v19730/0615234/0245631 v27057/0615324/0254631 v27067/0615342/0264531 v36870/0614523/0256341;\
    v16091/1503624/2053614 v17239/1503624/2053614 v17246/1502643/2036514 v19344/1502634/2035614 v1\
    7342/0614325/0254361 v19641/0613425/0253461 v24350/0613524/0253641 v26880/0613524/0253641 v173\
    46/0615342/0264531 v24355/0614532/0265341 v19651/0613452/0263451 v26891/0613542/0263541 v19748\
    /0615234/0245631 v27091/0615324/0254631 v27098/0615342/0264531 v36891/0614523/0256341;v05458/1\
    20453/201534 v08295/420153/231504 v09592/230451/250134 v10028/241350/520314;v16341/1204536/201\
    5346 v17690/4201536/2315046 v18240/3201645/2310564 v19082/4201635/2315064 v18235/2304516/25013\
    46 v19076/2403516/2503146 v27434/4301526/2351046 v27743/4301526/2351046 v24546/1206354/201465\
    3 v32076/6120354/3124650 v27529/4103562/2163045 v32252/6120453/3126450 v27514/1406235/2045163 \
    v32251/1625304/5024631 v38281/6120345/3124560 v38526/6120345/3124560;v05465/210354/210354 v082\
    90/240351/250314 v09558/241350/520314 v09930/241350/520314;v16342/2103546/2103546 v17689/24035\
    16/2503146 v18241/3201645/2310564 v19081/4201635/2315064 v18233/2304516/2501346 v19073/2403516\
    /2503146 v27432/4301526/2351046 v27741/4301526/2351046 v24547/2105364/2104635 v32073/1625304/5\
    024631 v27530/4103562/2163045 v32247/6120453/3126450 v27518/1406235/2045163 v32240/1625304/502\
    4631 v38278/1624503/5026341 v38523/1624503/5026341;v05427/120453/201534 v08245/240351/250314 v\
    09526/230451/250134 v09839/241350/520314;v16335/1204536/2015346 v17681/2403516/2503146 v18226/\
    3201645/2310564 v19064/4201635/2315064 v18218/2304516/2501346 v19055/2403516/2503146 v27422/34\
    02615/2530164 v27729/3402615/2530164 v24545/1206354/2014653 v32062/1625304/5024631 v27528/4103\
    562/2163045 v32260/6120453/3126450 v27511/1406235/2045163 v32216/1625304/5024631 v38263/162450\
    3/5026341 v38502/1624503/5026341"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1 = true

theorem Row024From000Tail : ∀ j : Fin 10, Row024From000Claim (indexAfter (n := 34) 24 j) := by
  decide +kernel

theorem Row024From000Check : ∀ j : Fin 34, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 34) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v16113 v17406 v17406 v19826 v17406 v19826 v24421 v27218 v17406 v2442\
    1 v19826 v27218 v19826 v27218 v27218 v36973;v16110 v17394 v17401 v19813 v17394 v19805 v24415 v\
    27200 v17401 v24415 v19821 v27210 v19813 v27200 v27210 v36967;v16114 v17407 v17408 v19828 v174\
    07 v19827 v24422 v27219 v17408 v24422 v19829 v27220 v19828 v27219 v27220 v36974;v07568 v10312 \
    v10312 v11233;v17128 v19133 v24921 v27853 v19133 v20856 v32606 v33212 v24921 v32606 v34948 v39\
    144 v27853 v33212 v39144 v40398;v07592 v10352 v10352 v11186;v17130 v19136 v24924 v27857 v1913\
    6 v20852 v32609 v33194 v24924 v32609 v34951 v39147 v27857 v33194 v39147 v40386;v07580 v10324 v\
    10324 v11105;v17114 v19103 v24899 v27827 v19103 v20829 v32607 v33167 v24899 v32607 v34936 v391\
    45 v27827 v33167 v39145 v40369"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v16113/0612345/0234561 v17406/0612435/0235461 v17406/0612453/023\
      6451 v19826/0612534/0235641 v17406/0614235/0245361 v19826/0613425/0253461 v24421/0612345\
      /0234561 v27218/0613524/0253641 v17406/0614253/0246351 v24421/0613245/0243561 v19826/061\
      3452/0263451 v27218/0612453/0236451 v19826/0615234/0245631 v27218/0615324/0254631 v27218\
      /0614253/0246351 v36973/0612345/0234561;v16110/0613425/0253461 v17394/0613425/0253461 v1\
      7401/0612543/0236541 v19813/0612534/0235641 v17394/0614325/0254361 v19805/0613425/025346\
      1 v24415/0613524/0253641 v27200/0613524/0253641 v17401/0615243/0246531 v24415/0615324/02\
      54631 v19821/0613452/0263451 v27210/0613542/0263541 v19813/0615234/0245631 v27200/061532\
      4/0254631 v27210/0615342/0264531 v36967/0614523/0256341;v16114/0613425/0253461 v17407/06\
      13425/0253461 v17408/0612543/0236541 v19828/0612534/0235641 v17407/0614325/0254361 v1982\
      7/0613425/0253461 v24422/0613524/0253641 v27219/0613524/0253641 v17408/0615243/0246531 v\
      24422/0615324/0254631 v19829/0613452/0263451 v27220/0613542/0263541 v19828/0615234/02456\
      31 v27219/0615324/0254631 v27220/0615342/0264531 v36974/0614523/0256341;v07568/031452/02\
      5134 v10312/041352/025314 v10312/041532/025413 v11233/152340/502341;v17128/1204536/20153\
      46 v19133/1403526/2053146 v24921/1302645/2031564 v27853/1402635/2035164 v19133/1405326/2\
      054136 v20856/2503416/2503416 v32606/0623514/0523641 v33212/1623504/5023641 v24921/13062\
      45/2041563 v32606/0625314/0524631 v34948/1305642/2061534 v39144/0624513/0526341 v27853/1\
      406235/2045163 v33212/1625304/5024631 v39144/0625413/0526431 v40398/1624503/5026341;v075\
      92/031452/025134 v10352/041352/025314 v10352/041532/025413 v11186/152340/502341;v17130/1\
      204536/2015346 v19136/1403526/2053146 v24924/1302645/2031564 v27857/1402635/2035164 v191\
      36/1405326/2054136 v20852/2503416/2503416 v32609/0623514/0523641 v33194/1623504/5023641 \
      v24924/1306245/2041563 v32609/0625314/0524631 v34951/1305642/2061534 v39147/0624513/0526\
      341 v27857/1406235/2045163 v33194/1625304/5024631 v39147/0625413/0526431 v40386/1624503/\
      5026341;v07580/031452/025134 v10324/041352/025314 v10324/041532/025413 v11105/152340/502\
      341;v17114/1204536/2015346 v19103/1403526/2053146 v24899/1302645/2031564 v27827/1402635/\
      2035164 v19103/1405326/2054136 v20829/2503416/2503416 v32607/0623514/0523641 v33167/1623\
      504/5023641 v24899/1306245/2041563 v32607/0625314/0524631 v34936/1305642/2061534 v39145/\
      0624513/0526341 v27827/1406235/2045163 v33167/1625304/5024631 v39145/0625413/0526431 v40\
      369/1624503/5026341"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1 = true

theorem Row025From000Tail : ∀ j : Fin 9, Row025From000Claim (indexAfter (n := 34) 25 j) := by
  decide +kernel

theorem Row025From000Check : ∀ j : Fin 34, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 34) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v16109 v17392 v17393 v19803 v17393 v19803 v24413 v27197 v17400 v2441\
    4 v19812 v27199 v19812 v27199 v27209 v36966;v16112 v17396 v17397 v19807 v17402 v19814 v24417 v\
    27202 v17404 v24418 v19817 v27204 v19823 v27212 v27214 v36970;v07575 v10286 v10317 v11213;v171\
    29 v19129 v24917 v27848 v19134 v20855 v32589 v33201 v24922 v32598 v34949 v39125 v27854 v33207 \
    v39135 v40392;v07621 v10304 v10337 v11180;v17133 v19132 v24920 v27852 v19139 v20851 v32592 v33\
    192 v24927 v32601 v34956 v39128 v27861 v33193 v39138 v40385;v07587 v10291 v10323 v11099;v1711\
    5 v19102 v24898 v27826 v19104 v20828 v32590 v33165 v24900 v32599 v34937 v39126 v27828 v33166 v\
    39136 v40368"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v16109/0612435/0235461 v17392/0612435/0235461 v17393/0612543/02\
      36541 v19803/0612534/0235641 v17393/0614325/0254361 v19803/0613425/0253461 v24413/061243\
      5/0235461 v27197/0613524/0253641 v17400/0614253/0246351 v24414/0612354/0234651 v19812/06\
      13452/0263451 v27199/0612453/0236451 v19812/0615234/0245631 v27199/0615324/0254631 v2720\
      9/0614253/0246351 v36966/0612345/0234561;v16112/0612435/0235461 v17396/0612435/0235461 v\
      17397/0612543/0236541 v19807/0612534/0235641 v17402/0614325/0254361 v19814/0613425/02534\
      61 v24417/0612435/0235461 v27202/0612435/0235461 v17404/0614253/0246351 v24418/0612354/0\
      234651 v19817/0613452/0263451 v27204/0612453/0236451 v19823/0615234/0245631 v27212/06142\
      35/0245361 v27214/0614253/0246351 v36970/0612345/0234561;v07575/031452/025134 v10286/041\
      352/025314 v10317/052431/052431 v11213/152340/502341;v17129/1204536/2015346 v19129/14035\
      26/2053146 v24917/1302645/2031564 v27848/1402635/2035164 v19134/1405326/2054136 v20855/2\
      503416/2503416 v32589/0623514/0523641 v33201/1623504/5023641 v24922/1306245/2041563 v325\
      98/0625314/0524631 v34949/1305642/2061534 v39125/0624513/0526341 v27854/1406235/2045163 \
      v33207/1625304/5024631 v39135/0625413/0526431 v40392/1624503/5026341;v07621/031452/02513\
      4 v10304/052341/052341 v10337/052431/052431 v11180/152340/502341;v17133/1204536/2015346 \
      v19132/1403526/2053146 v24920/1302645/2031564 v27852/1402635/2035164 v19139/1405326/2054\
      136 v20851/2503416/2503416 v32592/0623514/0523641 v33192/1623504/5023641 v24927/1306245/\
      2041563 v32601/0625314/0524631 v34956/1305642/2061534 v39128/0624513/0526341 v27861/1406\
      235/2045163 v33193/1625304/5024631 v39138/0625413/0526431 v40385/1624503/5026341;v07587/\
      120453/201534 v10291/052341/052341 v10323/052431/052431 v11099/152340/502341;v17115/1204\
      536/2015346 v19102/1403526/2053146 v24898/1302645/2031564 v27826/1402635/2035164 v19104/\
      1405326/2054136 v20828/2503416/2503416 v32590/0623514/0523641 v33165/1623504/5023641 v24\
      900/1306245/2041563 v32599/0625314/0524631 v34937/1305642/2061534 v39126/0624513/052634\
      1 v27828/1406235/2045163 v33166/1625304/5024631 v39136/0625413/0526431 v40368/1624503/50\
      26341"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1 = true

theorem Row026From000Tail : ∀ j : Fin 8, Row026From000Claim (indexAfter (n := 34) 26 j) := by
  decide +kernel

theorem Row026From000Check : ∀ j : Fin 34, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 34) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v16116 v17411 v17412 v19832 v17412 v19832 v24425 v27224 v17415 v244\
    26 v19837 v27226 v19837 v27226 v27231 v36978;v07586 v10331 v10338 v11240;v17120 v19111 v24891 \
    v27818 v19118 v20838 v32610 v33213 v24912 v32612 v34942 v39149 v27842 v33215 v39150 v40400;v07\
    622 v10397 v10409 v11193;v17123 v19114 v24894 v27822 v19121 v20835 v32628 v33195 v24915 v3263\
    0 v34947 v39170 v27846 v33197 v39171 v40388;v07576 v10364 v10371 v11112;v17112 v19099 v24887 v\
    27814 v19100 v20824 v32617 v33168 v24897 v32619 v34935 v39157 v27825 v33170 v39158 v40371"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v16116/0612435/0235461 v17411/0612435/0235461 v17412/0612543/0\
      236541 v19832/0612534/0235641 v17412/0614325/0254361 v19832/0613425/0253461 v24425/06124\
      35/0235461 v27224/0613524/0253641 v17415/0614253/0246351 v24426/0612354/0234651 v19837/0\
      613452/0263451 v27226/0612453/0236451 v19837/0615234/0245631 v27226/0615324/0254631 v272\
      31/0614253/0246351 v36978/0612345/0234561;v07586/031452/025134 v10331/041352/025314 v103\
      38/041532/025413 v11240/152340/502341;v17120/1204536/2015346 v19111/1403526/2053146 v248\
      91/1302645/2031564 v27818/1402635/2035164 v19118/1405326/2054136 v20838/2503416/2503416 \
      v32610/0623514/0523641 v33213/1623504/5023641 v24912/1306245/2041563 v32612/0625314/0524\
      631 v34942/1305642/2061534 v39149/0624513/0526341 v27842/1406235/2045163 v33215/1625304/\
      5024631 v39150/0625413/0526431 v40400/1624503/5026341;v07622/120453/201534 v10397/041352\
      /025314 v10409/052431/052431 v11193/152340/502341;v17123/1204536/2015346 v19114/1403526/\
      2053146 v24894/1302645/2031564 v27822/1402635/2035164 v19121/1405326/2054136 v20835/2503\
      416/2503416 v32628/0623514/0523641 v33195/1623504/5023641 v24915/1306245/2041563 v32630/\
      0625314/0524631 v34947/1305642/2061534 v39170/0624513/0526341 v27846/1406235/2045163 v33\
      197/1625304/5024631 v39171/0625413/0526431 v40388/1624503/5026341;v07576/120453/201534 v\
      10364/041352/025314 v10371/041532/025413 v11112/152340/502341;v17112/1204536/2015346 v19\
      099/1403526/2053146 v24887/1302645/2031564 v27814/1402635/2035164 v19100/1405326/205413\
      6 v20824/2503416/2503416 v32617/0623514/0523641 v33168/1623504/5023641 v24897/1306245/20\
      41563 v32619/0625314/0524631 v34935/1305642/2061534 v39157/0624513/0526341 v27825/140623\
      5/2045163 v33170/1625304/5024631 v39158/0625413/0526431 v40371/1624503/5026341"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1 = true

theorem Row027From000Tail : ∀ j : Fin 7, Row027From000Claim (indexAfter (n := 34) 27 j) := by
  decide +kernel

theorem Row027From000Check : ∀ j : Fin 34, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 34) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01382 v02154;v04249 v05868 v06303 v08765;v01323 v02070;v04227 v05\
    839 v06268 v08723;v01402 v02186;v04244 v05856 v06324 v08793"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01382/40123/12340 v02154/40312/13420;v04249/501234/123450 v05868/\
    501234/123450 v06303/501243/123540 v08765/502134/132450;v01323/40132/12430 v02070/40321/14320;\
    v04227/501324/124350 v05839/501324/124350 v06268/501243/123540 v08723/502134/132450;v01402/401\
    32/12430 v02186/40321/14320;v04244/410325/214305 v05856/410325/214305 v06324/501243/123540 v08\
    793/502134/132450"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1 = true

theorem Row028From000Tail : ∀ j : Fin 6, Row028From000Claim (indexAfter (n := 34) 28 j) := by
  decide +kernel

theorem Row028From000Check : ∀ j : Fin 34, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 34) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16045 v16482 v16966 v18551 v16966 v18551 v24221 v26438 v17284 v2\
    4276 v19522 v26737 v19522 v26737 v26993 v36790;v04227 v05839 v06226 v08674;v16044 v16480 v1696\
    4 v18548 v16961 v18544 v24214 v26430 v17279 v24270 v19515 v26729 v19507 v26720 v26985 v36781;v\
    04244 v05856 v06310 v08772;v16037 v16471 v16952 v18526 v16939 v18518 v24222 v26439 v17286 v242\
    78 v19526 v26740 v19524 v26739 v26995 v36791"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16045/4102536/2135046 v16482/4102536/2135046 v16966/5102643/2136\
    504 v18551/5102634/2135604 v16966/5104326/2154306 v18551/5103426/2153406 v24221/6013524/125364\
    0 v26438/6013524/1253640 v17284/6014253/1246350 v24276/6013245/1243560 v19522/6013452/1263450 \
    v26737/6013542/1263540 v19522/6015234/1245630 v26737/6014235/1245360 v26993/6014253/1246350 v3\
    6790/6014523/1256340;v04227/501342/125340 v05839/501342/125340 v06226/501432/125430 v08674/502\
    341/152340;v16044/4103526/2153046 v16480/4103526/2153046 v16964/5102643/2136504 v18548/5102634\
    /2135604 v16961/5104326/2154306 v18544/5103426/2153406 v24214/6013524/1253640 v26430/6013524/1\
    253640 v17279/6015243/1246530 v24270/6014235/1245360 v19515/6013452/1263450 v26729/6013542/126\
    3540 v19507/6015234/1245630 v26720/6014235/1245360 v26985/6015342/1264530 v36781/6014523/12563\
    40;v04244/410352/215304 v05856/410352/215304 v06310/501432/125430 v08772/502341/152340;v16037/\
    4103526/2153046 v16471/4103526/2153046 v16952/5102643/2136504 v18526/5102634/2135604 v16939/51\
    04326/2154306 v18518/5103426/2153406 v24222/6013524/1253640 v26439/6013524/1253640 v17286/6015\
    243/1246530 v24278/6014235/1245360 v19526/6013452/1263450 v26740/6013542/1263540 v19524/601523\
    4/1245630 v26739/6014235/1245360 v26995/6015342/1264530 v36791/6014523/1256340"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1 = true

theorem Row029From000Tail : ∀ j : Fin 5, Row029From000Claim (indexAfter (n := 34) 29 j) := by
  decide +kernel

theorem Row029From000Check : ∀ j : Fin 34, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 34) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01303 v02054;v04220 v05832 v06219 v08667;v01365 v02133;v04237 v\
    05849 v06247 v08702"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01303/40123/12340 v02054/40312/13420;v04220/501234/123450 v0583\
    2/501234/123450 v06219/501243/123540 v08667/502134/132450;v01365/40123/12340 v02133/40312/1342\
    0;v04237/501234/123450 v05849/501234/123450 v06247/501243/123540 v08702/502134/132450"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1 = true

theorem Row030From000Tail : ∀ j : Fin 4, Row030From000Claim (indexAfter (n := 34) 30 j) := by
  decide +kernel

theorem Row030From000Check : ∀ j : Fin 34, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 34) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16043 v16479 v16960 v18543 v16960 v18543 v24213 v26429 v17278 \
    v24269 v19506 v26719 v19506 v26719 v26984 v36780;v04237 v05849 v06275 v08730;v16036 v16470 v16\
    950 v18524 v16938 v18517 v24216 v26432 v17282 v24273 v19511 v26723 v19517 v26731 v26989 v36784"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16043/4102536/2135046 v16479/4102536/2135046 v16960/5102643/21\
    36504 v18543/5102634/2135604 v16960/5104326/2154306 v18543/5103426/2153406 v24213/6013524/1253\
    640 v26429/6013524/1253640 v17278/6014253/1246350 v24269/6013245/1243560 v19506/6013452/126345\
    0 v26719/6013542/1263540 v19506/6015234/1245630 v26719/6014235/1245360 v26984/6014253/1246350 \
    v36780/6014523/1256340;v04237/501243/123540 v05849/501243/123540 v06275/501432/125430 v08730/5\
    02341/152340;v16036/4103526/2153046 v16470/4103526/2153046 v16950/5102643/2136504 v18524/51026\
    34/2135604 v16938/5104326/2154306 v18517/5103426/2153406 v24216/6012435/1235460 v26432/6012435\
    /1235460 v17282/6014253/1246350 v24273/6013245/1243560 v19511/6013452/1263450 v26723/6013542/1\
    263540 v19517/6015234/1245630 v26731/6014235/1245360 v26989/6014253/1246350 v36784/6012345/123\
    4560"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1 = true

theorem Row031From000Tail : ∀ j : Fin 3, Row031From000Claim (indexAfter (n := 34) 31 j) := by
  decide +kernel

theorem Row031From000Check : ∀ j : Fin 34, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 34) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block054.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01440 v02265;v04221 v05833 v06352 v08828"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01440/40123/12340 v02265/40312/13420;v04221/410235/213405 v05\
    833/410235/213405 v06352/501243/123540 v08828/502134/132450"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1 = true

theorem Row032From000Tail : ∀ j : Fin 2, Row032From000Claim (indexAfter (n := 34) 32 j) := by
  decide +kernel

theorem Row032From000Check : ∀ j : Fin 34, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 34) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16033 v16467 v16935 v18513 v16935 v18513 v24226 v26444 v1729\
    3 v24287 v19537 v26753 v19537 v26753 v27006 v36798"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16033/4102536/2135046 v16467/4102536/2135046 v16935/5102643/\
    2136504 v18513/5102634/2135604 v16935/5104326/2154306 v18513/5103426/2153406 v24226/6013524/12\
    53640 v26444/6013524/1253640 v17293/6014253/1246350 v24287/6013245/1243560 v19537/6013452/1263\
    450 v26753/6013542/1263540 v19537/6015234/1245630 v26753/6014235/1245360 v27006/6014253/124635\
    0 v36798/6014523/1256340"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1 = true

theorem Row033From000Tail : ∀ j : Fin 1, Row033From000Claim (indexAfter (n := 34) 33 j) := by
  decide +kernel

theorem Row033From000Check : ∀ j : Fin 34, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 34) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block054.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block054 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block054



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block054.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block054.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block054.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block054.Rows032From000.Row033From000OK j hupper


theorem flagPresent (i : Fin block.flags.size) : (decodeFlag root block.flags[i.val]).isSome := by
  obtain ⟨F, G, hF, hG, h⟩ := cellsOK i i le_rfl
  simp [hF]

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  (decodeFlag root block.flags[i.val]).get (flagPresent i)

theorem decode_eq (i : Fin block.flags.size) : decodeFlag root block.flags[i.val] = some (flags
    i) :=
  (Option.some_get (flagPresent i)).symm

theorem keys_eq (i j : Fin block.flags.size) (hupper : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  obtain ⟨F, G, hf, hg, hkeys⟩ := cellsOK i j hupper
  rw [decode_eq i, Option.some.injEq] at hf
  rw [decode_eq j, Option.some.injEq] at hg
  rw [hf, hg]
  exact hkeys



theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block054.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block054.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block054.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block054.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block054
end
end
