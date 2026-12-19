/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block052.Rows000From000.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block040Matrix

/-! Check gluing witnesses and assemble the verified table for block 052. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock052.B0000 -/
section
/- ENReplay.Batches.GluingBlock052.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02526 v02696;v02539 v02751;v02717 v03\
    055;v02586 v02882;v02738 v03000;v02675 v02979;v01383 v02160;v04098 v04596 v05616 v06550;v0132\
    4 v02080;v04079 v04571 v05553 v06473;v04104 v04602 v05588 v06515;v01403 v02196;v04109 v04613 v\
    05637 v06578;v02516 v02775;v05409 v06256 v09534 v09706;v05421 v06263 v09541 v09713;v02527 v027\
    02;v05442 v06284 v09567 v09720;v02546 v02757;v05428 v06277 v09560 v09725;v02732 v03065;v05581 \
    v06508 v09666 v10247;v02601 v02892;v05504 v06417 v09631 v10233;v05588 v06515 v09673 v10254;v02\
    745 v03006;v05602 v06536 v09699 v10271;v02685 v02989;v05595 v06529 v09692 v10264;v01373 v02150"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v01372/04123/02341 v02149/04312/03421;v01309/04132/02431 v02065/04321/04321;v01388/04132/0243\
    1 v02181/04321/04321;v02513/30124/12304 v02772/32401/34102;v02526/30124/12304 v02696/23410/430\
    12;v02539/12043/20143 v02751/23410/43012;v02717/04231/04231 v03055/14320/40321;v02586/04231/04\
    231 v02882/14320/40321;v02738/04231/04231 v03000/23410/43012;v02675/14320/40321 v02979/14320/4\
    0321;v01383/04123/02341 v02160/04312/03421;v04098/041235/023415 v04596/043125/034215 v05616/05\
    2134/032451 v06550/053124/034251;v01324/04132/02431 v02080/04321/04321;v04079/041325/024315 v0\
    4571/043215/043215 v05553/052134/032451 v06473/053124/034251;v04104/041235/023415 v04602/04312\
    5/034215 v05588/052134/032451 v06515/053124/034251;v01403/04132/02431 v02196/04321/04321;v0410\
    9/041325/024315 v04613/043215/043215 v05637/052134/032451 v06578/053124/034251;v02516/30124/12\
    304 v02775/32401/34102;v05409/031425/024135 v06256/043215/043215 v09534/043125/034215 v09706/1\
    34025/304125;v05421/031425/024135 v06263/043215/043215 v09541/043125/034215 v09713/134025/3041\
    25;v02527/40213/13240 v02702/23410/43012;v05442/031425/024135 v06284/043215/043215 v09567/0431\
    25/034215 v09720/235014/340152;v02546/12043/20143 v02757/23410/43012;v05428/031425/024135 v062\
    77/043215/043215 v09560/043125/034215 v09725/134025/304125;v02732/04231/04231 v03065/14320/403\
    21;v05581/042315/042315 v06508/043215/043215 v09666/043125/034215 v10247/043125/034215;v02601/\
    04231/04231 v02892/14320/40321;v05504/042315/042315 v06417/043215/043215 v09631/053214/043251 \
    v10233/053214/043251;v05588/042315/042315 v06515/043215/043215 v09673/053214/043251 v10254/053\
    214/043251;v02745/14320/40321 v03006/23410/43012;v05602/042315/042315 v06536/043215/043215 v09\
    699/043125/034215 v10271/245103/430512;v02685/14320/40321 v02989/14320/40321;v05595/042315/042\
    315 v06529/043215/043215 v09692/043125/034215 v10264/154203/403521;v01373/04123/02341 v02150/0\
    4312/03421"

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
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02662;v02539 v02675;v02641 v03034;v02565 v0\
    2861;v02675 v02958;v02662 v02958;v01324 v02080;v04079 v04571 v05511 v06424;v01304 v02060;v0407\
    4 v04566 v05497 v06410;v04079 v04571 v05504 v06417;v01366 v02143;v04092 v04590 v05532 v06452;v\
    02535 v02699;v05416 v06214 v09513 v09638;v05421 v06221 v09520 v09645;v02542 v02665;v05435 v062\
    42 v09527 v09652;v02546 v02678;v05428 v06235 v09527 v09659;v02656 v03044;v05546 v06466 v09624 \
    v10226;v02580 v02871;v05497 v06410 v09619 v10221;v05553 v06473 v09631 v10233;v02690 v02964;v05\
    567 v06494 v09659 v10240;v02669 v02968;v05560 v06487 v09652 v10240;v01310 v02066"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v01293/04123/02341 v02049/04312/03421;v01351/04123/02341 v02128/04312/03421;v02526/03142\
      /02413 v02696/32401/34102;v02539/32401/34102 v02662/32401/34102;v02539/04231/04231 v0267\
      5/32401/34102;v02641/04231/04231 v03034/14320/40321;v02565/04231/04231 v02861/14320/4032\
      1;v02675/04231/04231 v02958/23410/43012;v02662/04231/04231 v02958/14320/40321;v01324/041\
      23/02341 v02080/04312/03421;v04079/041235/023415 v04571/043125/034215 v05511/052134/0324\
      51 v06424/053124/034251;v01304/04123/02341 v02060/04312/03421;v04074/041235/023415 v0456\
      6/043125/034215 v05497/052134/032451 v06410/053124/034251;v04079/051234/023451 v04571/05\
      3124/034251 v05504/052134/032451 v06417/053124/034251;v01366/04123/02341 v02143/04312/03\
      421;v04092/041235/023415 v04590/043125/034215 v05532/052134/032451 v06452/053124/034251;\
      v02535/03142/02413 v02699/32401/34102;v05416/031425/024135 v06214/043215/043215 v09513/0\
      43125/034215 v09638/134025/304125;v05421/042315/042315 v06221/043215/043215 v09520/04312\
      5/034215 v09645/134025/304125;v02542/32401/34102 v02665/32401/34102;v05435/042315/04231\
      5 v06242/043215/043215 v09527/134025/304125 v09652/134025/304125;v02546/14320/40321 v026\
      78/32401/34102;v05428/042315/042315 v06235/043215/043215 v09527/043125/034215 v09659/134\
      025/304125;v02656/04231/04231 v03044/14320/40321;v05546/042315/042315 v06466/043215/0432\
      15 v09624/043125/034215 v10226/043125/034215;v02580/04231/04231 v02871/14320/40321;v0549\
      7/042315/042315 v06410/043215/043215 v09619/053214/043251 v10221/053214/043251;v05553/04\
      2315/042315 v06473/043215/043215 v09631/043125/034215 v10233/043125/034215;v02690/04231/\
      04231 v02964/23410/43012;v05567/042315/042315 v06494/043215/043215 v09659/043125/034215 \
      v10240/134025/304125;v02669/14320/40321 v02968/14320/40321;v05560/042315/042315 v06487/0\
      43215/043215 v09652/043125/034215 v10240/043125/034215;v01310/04123/02341 v02066/04312/0\
      3421"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02539 v02675;v02526 v02738;v02751 v03076;v02607 v02903;v02751 v\
    02979;v02696 v03000;v01403 v02196;v04109 v04613 v05623 v06564;v01366 v02143;v04092 v04590 v055\
    60 v06487;v04109 v04613 v05595 v06529;v01441 v02271;v04122 v04637 v05658 v06627;v02542 v02754;\
    v05435 v06291 v09548 v09678;v05459 v06326 v09553 v09685;v02540 v02681;v05485 v06389 v09560 v09\
    692;v02530 v02741;v05471 v06375 v09567 v09699;v02766 v03080;v05609 v06543 v09678 v10259;v0261\
    4 v02913;v05532 v06452 v09652 v10240;v05637 v06578 v09692 v10264;v02761 v02985;v05672 v06641 v\
    09725 v10264;v02706 v03010;v05658 v06627 v09720 v10271;v01389 v02182"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v01430/04123/02341 v02260/04312/03421;v02539/21034/21034 v02751/32401/34102;v02539/40213/132\
    40 v02675/23410/43012;v02526/21034/21034 v02738/32401/34102;v02751/04231/04231 v03076/14320/40\
    321;v02607/04231/04231 v02903/14320/40321;v02751/14320/40321 v02979/23410/43012;v02696/14320/4\
    0321 v03000/14320/40321;v01403/04123/02341 v02196/04312/03421;v04109/041235/023415 v04613/0431\
    25/034215 v05623/052134/032451 v06564/053124/034251;v01366/04132/02431 v02143/04321/04321;v040\
    92/041325/024315 v04590/043215/043215 v05560/052134/032451 v06487/053124/034251;v04109/051234/\
    023451 v04613/053124/034251 v05595/052134/032451 v06529/053124/034251;v01441/04123/02341 v0227\
    1/04312/03421;v04122/041235/023415 v04637/043125/034215 v05658/052134/032451 v06627/053124/034\
    251;v02542/30124/12304 v02754/32401/34102;v05435/031425/024135 v06291/043215/043215 v09548/043\
    125/034215 v09678/134025/304125;v05459/031425/024135 v06326/043215/043215 v09553/134025/30412\
    5 v09685/134025/304125;v02540/40213/13240 v02681/23410/43012;v05485/031425/024135 v06389/04321\
    5/043215 v09560/134025/304125 v09692/134025/304125;v02530/21034/21034 v02741/32401/34102;v0547\
    1/031425/024135 v06375/043215/043215 v09567/134025/304125 v09699/134025/304125;v02766/04231/04\
    231 v03080/23410/43012;v05609/042315/042315 v06543/043215/043215 v09678/043125/034215 v10259/1\
    34025/304125;v02614/14320/40321 v02913/14320/40321;v05532/042315/042315 v06452/043215/043215 v\
    09652/053214/043251 v10240/053214/043251;v05637/042315/042315 v06578/043215/043215 v09692/0532\
    14/043251 v10264/134025/304125;v02761/14320/40321 v02985/23410/43012;v05672/042315/042315 v066\
    41/043215/043215 v09725/043125/034215 v10264/245103/430512;v02706/14320/40321 v03010/14320/403\
    21;v05658/042315/042315 v06627/043215/043215 v09720/053214/043251 v10271/154203/403521;v01389/\
    04123/02341 v02182/04312/03421"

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
    ";;;v01372 v02149;v01309 v02065;v01388 v02181;v02717 v03055;v02738 v03000;v02586 v02882;v02675 \
    v02979;v02516 v02775;v05409 v06256 v07594 v07841;v02535 v02699;v05416 v06214 v07570 v07828;v05\
    421 v06263 v07601 v07848;v02542 v02754;v05435 v06291 v07616 v07854;v01373 v02150;v07011 v0853\
    8 v09758 v10030;v07031 v08544 v09785 v10037;v01310 v02066;v07017 v08556 v09765 v09995;v01389 v\
    02182;v07024 v08563 v09774 v10016;v02718 v03056;v08227 v08712 v10373 v10705;v02739 v03003;v082\
    34 v08663 v10359 v10642;v08239 v08719 v10380 v10712;v02587 v02883;v08246 v08733 v10387 v10670;\
    v02676 v02980;v08260 v08740 v10392 v10691;v02516 v02775"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v01372/40123/12340 v02149/40312/13420;v01309/40132/12430 v02065/40321/14320;v01388/40132/12\
    430 v02181/40321/14320;v02717/40231/14230 v03055/41320/41320;v02738/40231/14230 v03000/32410/4\
    3102;v02586/40231/14230 v02882/41320/41320;v02675/41320/41320 v02979/41320/41320;v02516/30142/\
    12403 v02775/32410/43102;v05409/031245/023145 v06256/043125/034215 v07594/042135/032415 v07841\
    /143025/304215;v02535/03124/02314 v02699/32410/43102;v05416/031245/023145 v06214/043125/03421\
    5 v07570/042135/032415 v07828/143025/304215;v05421/031245/023145 v06263/043125/034215 v07601/0\
    42135/032415 v07848/143025/304215;v02542/30142/12403 v02754/32410/43102;v05435/031245/023145 v\
    06291/043125/034215 v07616/042135/032415 v07854/143025/304215;v01373/40123/12340 v02150/40312/\
    13420;v07011/201453/120534 v08538/034125/034125 v09758/401352/125304 v10030/235014/340152;v070\
    31/201453/120534 v08544/034125/034125 v09785/401352/125304 v10037/235014/340152;v01310/40132/1\
    2430 v02066/40321/14320;v07017/201543/120543 v08556/034215/043125 v09765/401352/125304 v09995/\
    235014/340152;v01389/40132/12430 v02182/40321/14320;v07024/201543/120543 v08563/034215/043125 \
    v09774/401352/125304 v10016/235014/340152;v02718/40231/14230 v03056/41320/41320;v08227/012435/\
    012435 v08712/034215/043125 v10373/134025/304125 v10705/235014/340152;v02739/40231/14230 v0300\
    3/32410/43102;v08234/012435/012435 v08663/034215/043125 v10359/134025/304125 v10642/235014/340\
    152;v08239/012435/012435 v08719/034215/043125 v10380/134025/304125 v10712/235014/340152;v02587\
    /40231/14230 v02883/41320/41320;v08246/012435/012435 v08733/034215/043125 v10387/235014/34015\
    2 v10670/235014/340152;v02676/41320/41320 v02980/41320/41320;v08260/012435/012435 v08740/03421\
    5/043125 v10392/134025/304125 v10691/235014/340152;v02516/03124/02314 v02775/23401/34012"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01293 v02049;v01351 v02128;v02641 v03034;v02675 v02958;v02565 v02861;v02662 v02958;v\
      02527 v02702;v05442 v06284 v07607 v07801;v02542 v02665;v05435 v06242 v07581 v07794;v0545\
      9 v06319 v07612 v07808;v02540 v02681;v05485 v06389 v07616 v07815;v01310 v02066;v07017 v0\
      8556 v09747 v09890;v07064 v08582 v09754 v09897;v01294 v02050;v07044 v08630 v09747 v09876\
      \x3bv01352 v02129;v07057 v08636 v09754 v09883;v02642 v03035;v08253 v08747 v10293 v10516;\
      v02676 v02961;v08260 v08698 v10288 v10495;v08284 v08789 v10300 v10523;v02566 v02862;v083\
      01 v08852 v10293 v10502;v02663 v02959;v08320 v08873 v10300 v10509;v02535 v02699"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v01293/40123/12340 v02049/40312/13420;v01351/40123/12340 v02128/40312/13420;v02641/40231/1\
    4230 v03034/41320/41320;v02675/40231/14230 v02958/32410/43102;v02565/40231/14230 v02861/41320/\
    41320;v02662/40231/14230 v02958/41320/41320;v02527/40231/14230 v02702/23401/34012;v05442/03124\
    5/023145 v06284/043125/034215 v07607/042135/032415 v07801/143025/304215;v02542/32410/43102 v02\
    665/32410/43102;v05435/042135/032415 v06242/043125/034215 v07581/042135/032415 v07794/143025/3\
    04215;v05459/042135/032415 v06319/043125/034215 v07612/052134/032451 v07808/143025/304215;v025\
    40/40231/14230 v02681/23401/34012;v05485/031245/023145 v06389/043125/034215 v07616/143025/3042\
    15 v07815/143025/304215;v01310/40123/12340 v02066/40312/13420;v07017/201453/120534 v08556/0341\
    25/034125 v09747/401352/125304 v09890/235014/340152;v07064/201453/120534 v08582/034125/034125 \
    v09754/134025/304125 v09897/235014/340152;v01294/40123/12340 v02050/40312/13420;v07044/201453/\
    120534 v08630/034125/034125 v09747/502341/152340 v09876/235014/340152;v01352/40123/12340 v0212\
    9/40312/13420;v07057/201453/120534 v08636/034125/034125 v09754/235014/340152 v09883/235014/340\
    152;v02642/40231/14230 v03035/41320/41320;v08253/012435/012435 v08747/034215/043125 v10293/134\
    025/304125 v10516/235014/340152;v02676/40231/14230 v02961/32410/43102;v08260/034215/043125 v08\
    698/034215/043125 v10288/235014/340152 v10495/235014/340152;v08284/012435/012435 v08789/034215\
    /043125 v10300/134025/304125 v10523/235014/340152;v02566/40231/14230 v02862/41320/41320;v08301\
    /012435/012435 v08852/034215/043125 v10293/235014/340152 v10502/235014/340152;v02663/40231/142\
    30 v02959/41320/41320;v08320/012435/012435 v08873/034215/043125 v10300/235014/340152 v10509/23\
    5014/340152;v02535/30142/12403 v02699/23401/34012"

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
    ";;;;;v01430 v02260;v02751 v03076;v02751 v02979;v02607 v02903;v02696 v03000;v02546 v02757;v0542\
    8 v06277 v07581 v07768;v02546 v02678;v05428 v06235 v07577 v07762;v05454 v06312 v07581 v07768;v\
    02530 v02741;v05471 v06375 v07588 v07775;v01389 v02182;v07024 v08563 v09770 v09967;v07084 v085\
    89 v09774 v09974;v01352 v02129;v07057 v08636 v09781 v09953;v01431 v02261;v07078 v08650 v09785 \
    v09960;v02752 v03077;v08267 v08754 v10326 v10607;v02752 v02982;v08267 v08705 v10319 v10586;v08\
    291 v08796 v10333 v10614;v02608 v02904;v08308 v08859 v10340 v10593;v02697 v03001;v08325 v0888\
    0 v10347 v10600;v02542 v02754"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v01430/40123/12340 v02260/40312/13420;v02751/40231/14230 v03076/41320/41320;v02751/41320/\
    41320 v02979/32410/43102;v02607/40231/14230 v02903/41320/41320;v02696/41320/41320 v03000/41320\
    /41320;v02546/12034/20134 v02757/23401/34012;v05428/031245/023145 v06277/043125/034215 v07581/\
    143025/304215 v07768/143025/304215;v02546/14302/30421 v02678/32410/43102;v05428/042135/032415 \
    v06235/043125/034215 v07577/042135/032415 v07762/143025/304215;v05454/031245/023145 v06312/043\
    125/034215 v07581/153024/304251 v07768/153024/304251;v02530/21043/21043 v02741/32410/43102;v05\
    471/031245/023145 v06375/043125/034215 v07588/143025/304215 v07775/143025/304215;v01389/40123/\
    12340 v02182/40312/13420;v07024/201453/120534 v08563/034125/034125 v09770/134025/304125 v09967\
    /235014/340152;v07084/201453/120534 v08589/034125/034125 v09774/134025/304125 v09974/235014/34\
    0152;v01352/40132/12430 v02129/40321/14320;v07057/201543/120543 v08636/034215/043125 v09781/13\
    4025/304125 v09953/235014/340152;v01431/40123/12340 v02261/40312/13420;v07078/201453/120534 v0\
    8650/034125/034125 v09785/134025/304125 v09960/235014/340152;v02752/40231/14230 v03077/41320/4\
    1320;v08267/012435/012435 v08754/034215/043125 v10326/134025/304125 v10607/235014/340152;v0275\
    2/41320/41320 v02982/32410/43102;v08267/034215/043125 v08705/034215/043125 v10319/134025/30412\
    5 v10586/235014/340152;v08291/012435/012435 v08796/034215/043125 v10333/134025/304125 v10614/2\
    35014/340152;v02608/40231/14230 v02904/41320/41320;v08308/012435/012435 v08859/034215/043125 v\
    10340/134025/304125 v10593/235014/340152;v02697/41320/41320 v03001/41320/41320;v08325/034215/0\
    43125 v08880/034215/043125 v10347/134025/304125 v10600/235014/340152;v02542/03124/02314 v02754\
    /23401/34012"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v03246 v03492;v02732 v03065;v05581 v06508 v076\
    78 v08041;v02656 v03044;v05546 v06466 v07654 v08028;v05588 v06515 v07685 v08048;v02766 v03080;\
    v05609 v06543 v07700 v08054;v02718 v03056;v08227 v08712 v09981 v10178;v08239 v08719 v09988 v10\
    185;v02642 v03035;v08253 v08747 v09995 v10192;v02752 v03077;v08267 v08754 v10002 v10197;v0326\
    5 v03511;v08392 v08970 v10656 v10891;v03203 v03449;v08350 v08921 v10628 v10877;v08398 v08976 v\
    10663 v10898;v03200 v03446;v08404 v08988 v10670 v10905;v03249 v03495;v08411 v08995 v10677 v109\
    10;v02718 v03056"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v03262/23401/34012 v03508/23401/34012;v03197/23410/43012 v03443/23410/43012;v03197/32410\
    /43102 v03443/32410/43102;v03246/23410/43012 v03492/23410/43012;v02732/04213/03241 v03065/1430\
    2/30421;v05581/042135/032415 v06508/043125/034215 v07678/042135/032415 v08041/143025/304215;v0\
    2656/04213/03241 v03044/14302/30421;v05546/042135/032415 v06466/043125/034215 v07654/042135/03\
    2415 v08028/143025/304215;v05588/042135/032415 v06515/043125/034215 v07685/042135/032415 v0804\
    8/143025/304215;v02766/04213/03241 v03080/23401/34012;v05609/042135/032415 v06543/043125/03421\
    5 v07700/042135/032415 v08054/143025/304215;v02718/40213/13240 v03056/41302/31420;v08227/01234\
    5/012345 v08712/034125/034125 v09981/134025/304125 v10178/134025/304125;v08239/012345/012345 v\
    08719/034125/034125 v09988/134025/304125 v10185/134025/304125;v02642/40213/13240 v03035/41302/\
    31420;v08253/012345/012345 v08747/034125/034125 v09995/134025/304125 v10192/235014/340152;v027\
    52/40213/13240 v03077/41302/31420;v08267/012345/012345 v08754/034125/034125 v10002/134025/3041\
    25 v10197/134025/304125;v03265/32401/34102 v03511/32401/34102;v08392/034125/034125 v08970/0341\
    25/034125 v10656/134025/304125 v10891/134025/304125;v03203/23410/43012 v03449/23410/43012;v083\
    50/034215/043125 v08921/034215/043125 v10628/134025/304125 v10877/134025/304125;v08398/034125/\
    034125 v08976/034125/034125 v10663/134025/304125 v10898/134025/304125;v03200/32410/43102 v0344\
    6/32410/43102;v08404/034215/043125 v08988/034215/043125 v10670/134025/304125 v10905/235014/340\
    152;v03249/32410/43102 v03495/32410/43102;v08411/034215/043125 v08995/034215/043125 v10677/134\
    025/304125 v10910/134025/304125;v02718/04213/03241 v03056/14302/30421"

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
    ";;;;;;;v03147 v03393;v03163 v03409;v03176 v03422;v02601 v02892;v05504 v06417 v07637 v07898;v02\
    580 v02871;v05497 v06410 v07631 v07892;v05511 v06424 v07637 v07898;v02614 v02913;v05532 v0645\
    2 v07644 v07905;v02739 v03003;v08234 v08663 v09827 v10084;v08239 v08670 v09834 v10091;v02676 v\
    02961;v08260 v08698 v09841 v10098;v02752 v02982;v08267 v08705 v09848 v10105;v03203 v03449;v083\
    50 v08921 v10446 v10766;v03153 v03399;v08344 v08915 v10439 v10759;v08357 v08928 v10453 v10773;\
    v03166 v03412;v08378 v08956 v10460 v10780;v03182 v03428;v08385 v08963 v10467 v10787;v02587 v02\
    883"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v03147/23401/34012 v03393/23401/34012;v03163/23401/34012 v03409/23401/34012;v03176/2340\
    1/34012 v03422/23401/34012;v02601/04213/03241 v02892/14302/30421;v05504/042135/032415 v06417/0\
    43125/034215 v07637/042135/032415 v07898/143025/304215;v02580/04213/03241 v02871/14302/30421;v\
    05497/042135/032415 v06410/043125/034215 v07631/042135/032415 v07892/143025/304215;v05511/0421\
    35/032415 v06424/043125/034215 v07637/052134/032451 v07898/153024/304251;v02614/14302/30421 v0\
    2913/14302/30421;v05532/042135/032415 v06452/043125/034215 v07644/143025/304215 v07905/143025/\
    304215;v02739/41302/31420 v03003/32401/34102;v08234/034125/034125 v08663/034125/034125 v09827/\
    134025/304125 v10084/134025/304125;v08239/034125/034125 v08670/034125/034125 v09834/134025/304\
    125 v10091/134025/304125;v02676/40213/13240 v02961/32401/34102;v08260/034125/034125 v08698/034\
    125/034125 v09841/134025/304125 v10098/134025/304125;v02752/41302/31420 v02982/32401/34102;v08\
    267/034125/034125 v08705/034125/034125 v09848/134025/304125 v10105/134025/304125;v03203/23401/\
    34012 v03449/23401/34012;v08350/034125/034125 v08921/034125/034125 v10446/134025/304125 v10766\
    /134025/304125;v03153/23401/34012 v03399/23401/34012;v08344/034125/034125 v08915/034125/03412\
    5 v10439/134025/304125 v10759/134025/304125;v08357/034125/034125 v08928/034125/034125 v10453/1\
    34025/304125 v10773/134025/304125;v03166/32410/43102 v03412/32410/43102;v08378/034125/034125 v\
    08956/034125/034125 v10460/134025/304125 v10780/134025/304125;v03182/23401/34012 v03428/23401/\
    34012;v08385/034125/034125 v08963/034125/034125 v10467/134025/304125 v10787/134025/304125;v025\
    87/04213/03241 v02883/14302/30421"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03176 v03422;v02745 v03006;v05602 v06536 v07691 v08001;v02690 v02964;v0\
    5567 v06494 v07665 v07994;v05630 v06571 v07696 v08008;v02761 v02985;v05672 v06641 v07700 v0801\
    5;v02587 v02883;v08246 v08733 v09876 v10124;v08279 v08775 v09883 v10131;v02566 v02862;v08301 v\
    08852 v09890 v10124;v02608 v02904;v08308 v08859 v09897 v10131;v03200 v03446;v08404 v08988 v105\
    02 v10811;v03166 v03412;v08378 v08956 v10495 v10806;v08424 v09014 v10509 v10818;v03150 v03396;\
    v08452 v09062 v10516 v10811;v03179 v03425;v08458 v09068 v10523 v10818;v02739 v03003"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v03147/32401/34102 v03393/32401/34102;v03176/32401/34102 v03422/32401/34102;v02745/143\
    02/30421 v03006/23401/34012;v05602/042135/032415 v06536/043125/034215 v07691/143025/304215 v08\
    001/143025/304215;v02690/04213/03241 v02964/23401/34012;v05567/042135/032415 v06494/043125/034\
    215 v07665/042135/032415 v07994/143025/304215;v05630/042135/032415 v06571/043125/034215 v07696\
    /143025/304215 v08008/143025/304215;v02761/14302/30421 v02985/23401/34012;v05672/042135/03241\
    5 v06641/043125/034215 v07700/143025/304215 v08015/143025/304215;v02587/40213/13240 v02883/413\
    02/31420;v08246/012345/012345 v08733/034125/034125 v09876/134025/304125 v10124/134025/304125;v\
    08279/034125/034125 v08775/034125/034125 v09883/134025/304125 v10131/134025/304125;v02566/4021\
    3/13240 v02862/41302/31420;v08301/012345/012345 v08852/034125/034125 v09890/134025/304125 v101\
    24/235014/340152;v02608/41302/31420 v02904/41302/31420;v08308/034125/034125 v08859/034125/0341\
    25 v09897/134025/304125 v10131/235014/340152;v03200/32401/34102 v03446/32401/34102;v08404/0341\
    25/034125 v08988/034125/034125 v10502/134025/304125 v10811/134025/304125;v03166/32401/34102 v0\
    3412/32401/34102;v08378/034215/043125 v08956/034215/043125 v10495/134025/304125 v10806/235014/\
    340152;v08424/034125/034125 v09014/034125/034125 v10509/134025/304125 v10818/134025/304125;v03\
    150/32401/34102 v03396/32401/34102;v08452/034125/034125 v09062/034125/034125 v10516/134025/304\
    125 v10811/235014/340152;v03179/32401/34102 v03425/32401/34102;v08458/034125/034125 v09068/034\
    125/034125 v10523/134025/304125 v10818/235014/340152;v02739/14302/30421 v03003/23401/34012"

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
    ";;;;;;;;;v03234 v03480;v02685 v02989;v05595 v06529 v07665 v07968;v02669 v02968;v05560 v06487 v\
    07661 v07962;v05623 v06564 v07665 v07968;v02706 v03010;v05658 v06627 v07672 v07975;v02676 v029\
    80;v08260 v08740 v09918 v10150;v08284 v08782 v09925 v10157;v02663 v02959;v08320 v08873 v09932 \
    v10164;v02697 v03001;v08325 v08880 v09939 v10171;v03249 v03495;v08411 v08995 v10551 v10844;v03\
    182 v03428;v08385 v08963 v10544 v10837;v08431 v09021 v10558 v10851;v03179 v03425;v08458 v0906\
    8 v10565 v10858;v03237 v03483;v08472 v09082 v10572 v10865;v02676 v02980"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v03234/23401/34012 v03480/23401/34012;v02685/14302/30421 v02989/14302/30421;v05595/04\
    2135/032415 v06529/043125/034215 v07665/143025/304215 v07968/143025/304215;v02669/14302/30421 \
    v02968/14302/30421;v05560/042135/032415 v06487/043125/034215 v07661/143025/304215 v07962/14302\
    5/304215;v05623/042135/032415 v06564/043125/034215 v07665/153024/304251 v07968/153024/304251;v\
    02706/14302/30421 v03010/14302/30421;v05658/042135/032415 v06627/043125/034215 v07672/143025/3\
    04215 v07975/143025/304215;v02676/41302/31420 v02980/41302/31420;v08260/012345/012345 v08740/0\
    34125/034125 v09918/134025/304125 v10150/134025/304125;v08284/034125/034125 v08782/034125/0341\
    25 v09925/134025/304125 v10157/134025/304125;v02663/41302/31420 v02959/41302/31420;v08320/0341\
    25/034125 v08873/034125/034125 v09932/134025/304125 v10164/134025/304125;v02697/41302/31420 v0\
    3001/41302/31420;v08325/034125/034125 v08880/034125/034125 v09939/134025/304125 v10171/134025/\
    304125;v03249/32401/34102 v03495/32401/34102;v08411/034125/034125 v08995/034125/034125 v10551/\
    134025/304125 v10844/134025/304125;v03182/23410/43012 v03428/23410/43012;v08385/034215/043125 \
    v08963/034215/043125 v10544/134025/304125 v10837/134025/304125;v08431/034125/034125 v09021/034\
    125/034125 v10558/134025/304125 v10851/134025/304125;v03179/32410/43102 v03425/32410/43102;v08\
    458/034215/043125 v09068/034215/043125 v10565/134025/304125 v10858/134025/304125;v03237/32401/\
    34102 v03483/32401/34102;v08472/034125/034125 v09082/034125/034125 v10572/134025/304125 v10865\
    /134025/304125;v02676/14302/30421 v02980/14302/30421"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v01387 v02164;v04103 v04601 v05622 v06556;v01329 v02085;v04085 v04577 v05559 v06479;\
    v04108 v04606 v05594 v06521;v01408 v02201;v04115 v04619 v05643 v06584;v02518 v02777;v05415 v06\
    262 v09540 v09711;v05427 v06269 v09547 v09718;v02528 v02705;v05448 v06290 v09573 v09723;v0255\
    0 v02760;v05434 v06283 v09566 v09730;v02737 v03069;v05587 v06514 v09672 v10253;v02606 v02896;v\
    05510 v06423 v09637 v10239;v05594 v06521 v09677 v10258;v02749 v03009;v05608 v06542 v09705 v102\
    74;v02689 v02993;v05601 v06535 v09698 v10269;v01384 v02161"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v01387/04123/02341 v02164/04312/03421;v04103/041235/023415 v04601/043125/034215 v056\
    22/052134/032451 v06556/053124/034251;v01329/04132/02431 v02085/04321/04321;v04085/041325/0243\
    15 v04577/043215/043215 v05559/052134/032451 v06479/053124/034251;v04108/041235/023415 v04606/\
    043125/034215 v05594/052134/032451 v06521/053124/034251;v01408/04132/02431 v02201/04321/04321;\
    v04115/041325/024315 v04619/043215/043215 v05643/052134/032451 v06584/053124/034251;v02518/301\
    24/12304 v02777/32401/34102;v05415/031425/024135 v06262/043215/043215 v09540/043125/034215 v09\
    711/134025/304125;v05427/031425/024135 v06269/043215/043215 v09547/043125/034215 v09718/134025\
    /304125;v02528/40213/13240 v02705/23410/43012;v05448/031425/024135 v06290/043215/043215 v09573\
    /043125/034215 v09723/235014/340152;v02550/12043/20143 v02760/23410/43012;v05434/031425/02413\
    5 v06283/043215/043215 v09566/043125/034215 v09730/134025/304125;v02737/04231/04231 v03069/143\
    20/40321;v05587/042315/042315 v06514/043215/043215 v09672/043125/034215 v10253/043125/034215;v\
    02606/04231/04231 v02896/14320/40321;v05510/042315/042315 v06423/043215/043215 v09637/053214/0\
    43251 v10239/053214/043251;v05594/042315/042315 v06521/043215/043215 v09677/053214/043251 v102\
    58/053214/043251;v02749/14320/40321 v03009/23410/43012;v05608/042315/042315 v06542/043215/0432\
    15 v09705/043125/034215 v10274/245103/430512;v02689/14320/40321 v02993/14320/40321;v05601/0423\
    15/042315 v06535/043215/043215 v09698/043125/034215 v10269/154203/403521;v01384/04123/02341 v0\
    2161/04312/03421"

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
    ";;;;;;;;;;;v15996 v16158 v16365 v16600 v16365 v16600 v18268 v18696 v16827 v21722 v18328 v2230\
    5 v18328 v22305 v25713 v25940;v04085 v04577 v05517 v06430;v15993 v16154 v16356 v16589 v16350 v\
    16582 v18256 v18682 v16823 v21717 v18317 v22292 v18310 v22284 v25699 v25924;v15997 v16159 v163\
    61 v16595 v16366 v16601 v18263 v18690 v16818 v21711 v18302 v22275 v18323 v22299 v25707 v25933;\
    v04115 v04619 v05629 v06570;v15998 v16161 v16369 v16605 v16367 v16603 v18269 v18698 v16828 v21\
    725 v18332 v22310 v18331 v22309 v25715 v25943;v05415 v06262 v07600 v07846;v16333 v16557 v1822\
    4 v18642 v17117 v17328 v20148 v20428 v24549 v25171 v27534 v28339 v24910 v25386 v29127 v29259;v\
    16335 v16558 v18225 v18643 v17119 v17330 v20143 v20423 v24545 v25158 v27513 v28315 v24904 v253\
    81 v29118 v29250;v05448 v06290 v07611 v07806;v16338 v16561 v18230 v18649 v17121 v17333 v20151 \
    v20430 v24553 v25174 v27536 v28342 v24913 v25387 v29105 v29237;v05434 v06283 v07586 v07773;v16\
    336 v16560 v18229 v18648 v17120 v17332 v20150 v20425 v24551 v25173 v27535 v28341 v24912 v2538\
    3 v29097 v29229;v05587 v06514 v07684 v08046;v16360 v16594 v18261 v18688 v17148 v17367 v20187 v\
    20455 v24584 v25217 v27589 v28405 v24965 v25422 v29193 v29337;v05510 v06423 v07643 v07903;v163\
    49 v16581 v18255 v18681 v17137 v17354 v20169 v20439 v24565 v25195 v27559 v28371 v24935 v25396 \
    v29144 v29277;v16361 v16595 v18262 v18689 v17150 v17369 v20182 v20450 v24573 v25204 v27568 v28\
    381 v24959 v25417 v29184 v29328;v05608 v06542 v07695 v08006;v16363 v16598 v18267 v18695 v1715\
    2 v17372 v20190 v20457 v24586 v25220 v27591 v28408 v24968 v25423 v29171 v29315;v05601 v06535 v\
    07670 v07973;v16362 v16597 v18266 v18694 v17151 v17371 v20189 v20452 v24585 v25219 v27590 v284\
    07 v24967 v25419 v29163 v29307;v04100 v04598 v05617 v06551"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v15996/0412536/0235146 v16158/0431526/0352146 v16365/0521634/0325614 v16600/0531624\
    /0352614 v16365/0523416/0523416 v16600/0532416/0532416 v18268/0632514/0532641 v18696/0632514/0\
    532641 v16827/0614253/0246351 v21722/0642135/0435261 v18328/0623541/0623541 v22305/0642531/063\
    5241 v18328/0624135/0425361 v22305/0643125/0453261 v25713/0652413/0536421 v25940/0652413/05364\
    21;v04085/041352/025314 v04577/043251/053214 v05517/052341/052341 v06430/053241/053241;v15993/\
    0413526/0253146 v16154/0432516/0532146 v16356/0521634/0325614 v16589/0531624/0352614 v16350/05\
    23416/0523416 v16582/0532416/0532416 v18256/0632514/0532641 v18682/0632514/0532641 v16823/0615\
    243/0246531 v21717/0643125/0453261 v18317/0623541/0623541 v22292/0642531/0635241 v18310/062413\
    5/0425361 v22284/0643125/0453261 v25699/0652413/0536421 v25924/0652413/0536421;v15997/0412635/\
    0235164 v16159/0431625/0352164 v16361/0521634/0325614 v16595/0531624/0352614 v16366/0523416/05\
    23416 v16601/0532416/0532416 v18263/0632514/0532641 v18690/0632514/0532641 v16818/0614352/0264\
    351 v21711/0642531/0635241 v18302/0623541/0623541 v22275/0642531/0635241 v18323/0624135/042536\
    1 v22299/0643125/0453261 v25707/0652413/0536421 v25933/0652413/0536421;v04115/041352/025314 v0\
    4619/043251/053214 v05629/052341/052341 v06570/053241/053241;v15998/0413526/0253146 v16161/043\
    2516/0532146 v16369/0521634/0325614 v16605/0531624/0352614 v16367/0523416/0523416 v16603/05324\
    16/0532416 v18269/0632514/0532641 v18698/0632514/0532641 v16828/0615243/0246531 v21725/0643125\
    /0453261 v18332/0623541/0623541 v22310/0642531/0635241 v18331/0624135/0425361 v22309/0643125/0\
    453261 v25715/0652413/0536421 v25943/0652413/0536421;v05415/031452/025134 v06262/043251/05321\
    4 v07600/042351/052314 v07846/143250/503214;v16333/0314526/0251346 v16557/0432516/0532146 v182\
    24/0431625/0352164 v18642/0431625/0352164 v17117/0423516/0523146 v17328/0432516/0532146 v20148\
    /0532614/0532614 v20428/0532614/0532614 v24549/0516324/0254613 v25171/0643215/0543261 v27534/0\
    643512/0563241 v28339/0643512/0563241 v24910/0634215/0542361 v25386/0643215/0543261 v29127/165\
    2403/5036421 v29259/1652403/5036421;v16335/0314625/0251364 v16558/0432615/0532164 v18225/04316\
    25/0352164 v18643/0431625/0352164 v17119/0423516/0523146 v17330/0432516/0532146 v20143/0532614\
    /0532614 v20423/0532614/0532614 v24545/0516423/0256413 v25158/0643512/0563241 v27513/0643512/0\
    563241 v28315/0643512/0563241 v24904/0634215/0542361 v25381/0643215/0543261 v29118/1652403/503\
    6421 v29250/1652403/5036421;v05448/031452/025134 v06290/043251/053214 v07611/143250/503214 v07\
    806/143250/503214;v16338/0314526/0251346 v16561/0432516/0532146 v18230/0431625/0352164 v18649/\
    0431625/0352164 v17121/0423516/0523146 v17333/0432516/0532146 v20151/0532614/0532614 v20430/15\
    42603/5036214 v24553/0516324/0254613 v25174/0643215/0543261 v27536/0643512/0563241 v28342/0643\
    512/0563241 v24913/0634215/0542361 v25387/1652304/5034621 v29105/1652403/5036421 v29237/165240\
    3/5036421;v05434/031452/025134 v06283/043251/053214 v07586/143250/503214 v07773/143250/503214;\
    v16336/0314526/0251346 v16560/0432516/0532146 v18229/0431625/0352164 v18648/0431625/0352164 v1\
    7120/0423516/0523146 v17332/0432516/0532146 v20150/0532614/0532614 v20425/1542603/5036214 v245\
    51/0516324/0254613 v25173/0643215/0543261 v27535/0643512/0563241 v28341/0643512/0563241 v24912\
    /0634215/0542361 v25383/1652304/5034621 v29097/1652403/5036421 v29229/1652403/5036421;v05587/0\
    42351/052314 v06514/043251/053214 v07684/042351/052314 v08046/143250/503214;v16360/0423516/052\
    3146 v16594/0432516/0532146 v18261/0431625/0352164 v18688/0431625/0352164 v17148/0423516/05231\
    46 v17367/0432516/0532146 v20187/0532614/0532614 v20455/0532614/0532614 v24584/0625314/052463\
    1 v25217/0643215/0543261 v27589/0643512/0563241 v28405/0643512/0563241 v24965/0634215/0542361 \
    v25422/0643215/0543261 v29193/1652403/5036421 v29337/1652403/5036421;v05510/042351/052314 v064\
    23/043251/053214 v07643/042351/052314 v07903/143250/503214;v16349/0423516/0523146 v16581/04325\
    16/0532146 v18255/0532614/0532614 v18681/0532614/0532614 v17137/0423516/0523146 v17354/0432516\
    /0532146 v20169/0532614/0532614 v20439/0532614/0532614 v24565/0625314/0524631 v25195/0643215/0\
    543261 v27559/0643512/0563241 v28371/0643512/0563241 v24935/0634215/0542361 v25396/0643215/054\
    3261 v29144/1652403/5036421 v29277/1652403/5036421;v16361/0423615/0523164 v16595/0432615/05321\
    64 v18262/0532614/0532614 v18689/0532614/0532614 v17150/0423516/0523146 v17369/0432516/053214\
    6 v20182/0532614/0532614 v20450/0532614/0532614 v24573/0625413/0526431 v25204/0643512/0563241 \
    v27568/0643512/0563241 v28381/0643512/0563241 v24959/0634215/0542361 v25417/0643215/0543261 v2\
    9184/1652403/5036421 v29328/1652403/5036421;v05608/042351/052314 v06542/043251/053214 v07695/1\
    43250/503214 v08006/143250/503214;v16363/0423516/0523146 v16598/0432516/0532146 v18267/0431625\
    /0352164 v18695/0431625/0352164 v17152/0423516/0523146 v17372/0432516/0532146 v20190/0532614/0\
    532614 v20457/1542603/5036214 v24586/0625314/0524631 v25220/0643215/0543261 v27591/0643512/056\
    3241 v28408/0643512/0563241 v24968/0634215/0542361 v25423/1652304/5034621 v29171/1652403/50364\
    21 v29315/1652403/5036421;v05601/042351/052314 v06535/043251/053214 v07670/143250/503214 v0797\
    3/143250/503214;v16362/0423516/0523146 v16597/0432516/0532146 v18266/0431625/0352164 v18694/04\
    31625/0352164 v17151/0423516/0523146 v17371/0432516/0532146 v20189/0532614/0532614 v20452/1542\
    603/5036214 v24585/0625314/0524631 v25219/0643215/0543261 v27590/0643512/0563241 v28407/064351\
    2/0563241 v24967/0634215/0542361 v25419/1652304/5034621 v29163/1652403/5036421 v29307/1652403/\
    5036421;v04100/041253/023514 v04598/043152/035214 v05617/052341/052341 v06551/053241/053241"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock052.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01308 v02064;v04078 v04570 v05503 v06416;v04085 v04577 v05510 v06423;v01371 v0214\
    8;v04097 v04595 v05538 v06458;v02538 v02701;v05420 v06220 v09519 v09643;v05427 v06227 v09526 v\
    09650;v02544 v02667;v05441 v06248 v09532 v09657;v02550 v02680;v05434 v06241 v09533 v09664;v026\
    61 v03048;v05552 v06472 v09630 v10232;v02585 v02875;v05503 v06416 v09623 v10225;v05559 v06479 \
    v09637 v10239;v02695 v02967;v05573 v06500 v09665 v10245;v02673 v02972;v05566 v06493 v09658 v10\
    246;v01325 v02081"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v01308/04123/02341 v02064/04312/03421;v04078/041235/023415 v04570/043125/0342\
      15 v05503/052134/032451 v06416/053124/034251;v04085/051234/023451 v04577/053124/034251 v\
      05510/052134/032451 v06423/053124/034251;v01371/04123/02341 v02148/04312/03421;v04097/04\
      1235/023415 v04595/043125/034215 v05538/052134/032451 v06458/053124/034251;v02538/03142/\
      02413 v02701/32401/34102;v05420/031425/024135 v06220/043215/043215 v09519/043125/034215 \
      v09643/134025/304125;v05427/042315/042315 v06227/043215/043215 v09526/043125/034215 v096\
      50/134025/304125;v02544/32401/34102 v02667/32401/34102;v05441/042315/042315 v06248/04321\
      5/043215 v09532/134025/304125 v09657/134025/304125;v02550/14320/40321 v02680/32401/34102\
      \x3bv05434/042315/042315 v06241/043215/043215 v09533/043125/034215 v09664/134025/304125;\
      v02661/04231/04231 v03048/14320/40321;v05552/042315/042315 v06472/043215/043215 v09630/0\
      43125/034215 v10232/043125/034215;v02585/04231/04231 v02875/14320/40321;v05503/042315/04\
      2315 v06416/043215/043215 v09623/053214/043251 v10225/053214/043251;v05559/042315/04231\
      5 v06479/043215/043215 v09637/043125/034215 v10239/043125/034215;v02695/04231/04231 v029\
      67/23410/43012;v05573/042315/042315 v06500/043215/043215 v09665/043125/034215 v10245/134\
      025/304125;v02673/14320/40321 v02972/14320/40321;v05566/042315/042315 v06493/043215/0432\
      15 v09658/043125/034215 v10246/043125/034215;v01325/04123/02341 v02081/04312/03421"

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
    ";;;;;;;;;;;;;v15992 v16153 v16348 v16580 v16348 v16580 v18253 v18679 v16822 v21716 v1830\
      8 v22282 v18308 v22282 v25696 v25921;v15993 v16154 v16349 v16581 v16356 v16589 v18255 v1\
      8681 v16817 v21709 v18299 v22272 v18316 v22291 v25698 v25923;v04097 v04595 v05566 v06493\
      \x3bv15995 v16157 v16353 v16586 v16357 v16591 v18259 v18686 v16825 v21721 v18314 v22289 \
      v18320 v22296 v25703 v25929;v05420 v06220 v07576 v07833;v16334 v16551 v18217 v18634 v171\
      12 v17322 v20137 v20416 v24550 v25165 v27521 v28324 v24897 v25374 v29112 v29244;v16335 v\
      16552 v18218 v18635 v17113 v17323 v20136 v20415 v24545 v25156 v27511 v28313 v24896 v2537\
      3 v29110 v29242;v05441 v06248 v07587 v07799;v16337 v16555 v18223 v18641 v17115 v17326 v2\
      0139 v20419 v24552 v25168 v27523 v28327 v24900 v25377 v29102 v29234;v05434 v06241 v0758\
      0 v07766;v16336 v16554 v18222 v18640 v17114 v17325 v20138 v20418 v24551 v25167 v27522 v2\
      8326 v24899 v25376 v29094 v29226;v05552 v06472 v07660 v08033;v16355 v16588 v18254 v1868\
      0 v17143 v17361 v20176 v20443 v24579 v25211 v27576 v28390 v24952 v25410 v29178 v29322;v0\
      5503 v06416 v07636 v07896;v16348 v16580 v18253 v18679 v17136 v17353 v20167 v20437 v2456\
      4 v25194 v27557 v28369 v24933 v25394 v29141 v29274;v16356 v16589 v18255 v18681 v17144 v1\
      7362 v20175 v20442 v24572 v25202 v27566 v28379 v24951 v25409 v29176 v29320;v05573 v0650\
      0 v07671 v07999;v16358 v16592 v18260 v18687 v17146 v17365 v20178 v20446 v24581 v25214 v2\
      7578 v28393 v24955 v25413 v29168 v29312;v05566 v06493 v07664 v07966;v16357 v16591 v1825\
      9 v18686 v17145 v17364 v20177 v20445 v24580 v25213 v27577 v28392 v24954 v25412 v29160 v2\
      9304;v04081 v04573 v05554 v06474"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v15992/0412536/0235146 v16153/0431526/0352146 v16348/0521634/0325614 v16580/05316\
    24/0352614 v16348/0523416/0523416 v16580/0532416/0532416 v18253/0632514/0532641 v18679/0632514\
    /0532641 v16822/0614253/0246351 v21716/0642135/0435261 v18308/0623541/0623541 v22282/0642531/0\
    635241 v18308/0624135/0425361 v22282/0643125/0453261 v25696/0652413/0536421 v25921/0652413/053\
    6421;v15993/0512634/0235614 v16154/0531624/0352614 v16349/0521634/0325614 v16581/0531624/03526\
    14 v16356/0623415/0523461 v16589/0632415/0532461 v18255/0631425/0352461 v18681/0631425/035246\
    1 v16817/0614352/0264351 v21709/0642531/0635241 v18299/0623541/0623541 v22272/0642531/0635241 \
    v18316/0624135/0425361 v22291/0643125/0453261 v25698/0651324/0354621 v25923/0651324/0354621;v0\
    4097/041253/023514 v04595/043152/035214 v05566/052341/052341 v06493/053241/053241;v15995/04125\
    36/0235146 v16157/0431526/0352146 v16353/0521634/0325614 v16586/0531624/0352614 v16357/0523416\
    /0523416 v16591/0532416/0532416 v18259/0631425/0352461 v18686/0631425/0352461 v16825/0614253/0\
    246351 v21721/0642135/0435261 v18314/0623541/0623541 v22289/0642531/0635241 v18320/0624135/042\
    5361 v22296/0643125/0453261 v25703/0651324/0354621 v25929/0651324/0354621;v05420/031452/02513\
    4 v06220/043251/053214 v07576/042351/052314 v07833/143250/503214;v16334/0314526/0251346 v16551\
    /0432516/0532146 v18217/0431625/0352164 v18634/0431625/0352164 v17112/0423516/0523146 v17322/0\
    432516/0532146 v20137/0532614/0532614 v20416/0532614/0532614 v24550/0516324/0254613 v25165/064\
    3215/0543261 v27521/0643512/0563241 v28324/0643512/0563241 v24897/0634215/0542361 v25374/06432\
    15/0543261 v29112/1652403/5036421 v29244/1652403/5036421;v16335/0423615/0523164 v16552/0432615\
    /0532164 v18218/0431625/0352164 v18635/0431625/0352164 v17113/0423516/0523146 v17323/0432516/0\
    532146 v20136/0532614/0532614 v20415/0532614/0532614 v24545/0625413/0526431 v25156/0643512/056\
    3241 v27511/0643512/0563241 v28313/0643512/0563241 v24896/0634215/0542361 v25373/0643215/05432\
    61 v29110/1652403/5036421 v29242/1652403/5036421;v05441/042351/052314 v06248/043251/053214 v07\
    587/042351/052314 v07799/143250/503214;v16337/0423516/0523146 v16555/0432516/0532146 v18223/04\
    31625/0352164 v18641/0431625/0352164 v17115/0423516/0523146 v17326/0432516/0532146 v20139/0532\
    614/0532614 v20419/0532614/0532614 v24552/0625314/0524631 v25168/0643215/0543261 v27523/064351\
    2/0563241 v28327/0643512/0563241 v24900/0634215/0542361 v25377/0643215/0543261 v29102/1652403/\
    5036421 v29234/1652403/5036421;v05434/042351/052314 v06241/043251/053214 v07580/143250/503214 \
    v07766/143250/503214;v16336/0423516/0523146 v16554/0432516/0532146 v18222/0431625/0352164 v186\
    40/0431625/0352164 v17114/0423516/0523146 v17325/0432516/0532146 v20138/0532614/0532614 v20418\
    /0532614/0532614 v24551/0625314/0524631 v25167/0643215/0543261 v27522/0643512/0563241 v28326/0\
    643512/0563241 v24899/0634215/0542361 v25376/0643215/0543261 v29094/1652403/5036421 v29226/165\
    2403/5036421;v05552/042351/052314 v06472/043251/053214 v07660/042351/052314 v08033/143250/5032\
    14;v16355/0423516/0523146 v16588/0432516/0532146 v18254/0431625/0352164 v18680/0431625/035216\
    4 v17143/0423516/0523146 v17361/0432516/0532146 v20176/0532614/0532614 v20443/0532614/0532614 \
    v24579/0625314/0524631 v25211/0643215/0543261 v27576/0643512/0563241 v28390/0643512/0563241 v2\
    4952/0634215/0542361 v25410/0643215/0543261 v29178/1652403/5036421 v29322/1652403/5036421;v055\
    03/042351/052314 v06416/043251/053214 v07636/042351/052314 v07896/143250/503214;v16348/0423516\
    /0523146 v16580/0432516/0532146 v18253/0532614/0532614 v18679/0532614/0532614 v17136/0423516/0\
    523146 v17353/0432516/0532146 v20167/0532614/0532614 v20437/0532614/0532614 v24564/0625314/052\
    4631 v25194/0643215/0543261 v27557/0643512/0563241 v28369/0643512/0563241 v24933/0634215/05423\
    61 v25394/0643215/0543261 v29141/1652403/5036421 v29274/1652403/5036421;v16356/0423615/052316\
    4 v16589/0432615/0532164 v18255/0431625/0352164 v18681/0431625/0352164 v17144/0423516/0523146 \
    v17362/0432516/0532146 v20175/0532614/0532614 v20442/0532614/0532614 v24572/0625413/0526431 v2\
    5202/0643512/0563241 v27566/0643512/0563241 v28379/0643512/0563241 v24951/0634215/0542361 v254\
    09/0643215/0543261 v29176/1652403/5036421 v29320/1652403/5036421;v05573/042351/052314 v06500/0\
    43251/053214 v07671/042351/052314 v07999/143250/503214;v16358/0423516/0523146 v16592/0432516/0\
    532146 v18260/0431625/0352164 v18687/0431625/0352164 v17146/0423516/0523146 v17365/0432516/053\
    2146 v20178/0532614/0532614 v20446/0532614/0532614 v24581/0625314/0524631 v25214/0643215/05432\
    61 v27578/0643512/0563241 v28393/0643512/0563241 v24955/0634215/0542361 v25413/0643215/054326\
    1 v29168/1652403/5036421 v29312/1652403/5036421;v05566/042351/052314 v06493/043251/053214 v076\
    64/143250/503214 v07966/143250/503214;v16357/0423516/0523146 v16591/0432516/0532146 v18259/043\
    1625/0352164 v18686/0431625/0352164 v17145/0423516/0523146 v17364/0432516/0532146 v20177/05326\
    14/0532614 v20445/0532614/0532614 v24580/0625314/0524631 v25213/0643215/0543261 v27577/0643512\
    /0563241 v28392/0643512/0563241 v24954/0634215/0542361 v25412/0643215/0543261 v29160/1652403/5\
    036421 v29304/1652403/5036421;v04081/041253/023514 v04573/043152/035214 v05554/052341/052341 v\
    06474/053241/053241"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v15997 v16159 v16361 v16595 v16361 v16595 v18262 v18689 v16816 v21710 v1830\
      1 v22274 v18301 v22274 v25706 v25932;v04115 v04619 v05601 v06535;v15998 v16161 v16369 v1\
      6605 v16362 v16597 v18266 v18694 v16819 v21714 v18327 v22304 v18305 v22279 v25711 v25938\
      \x3bv05427 v06269 v07606 v07852;v16335 v16558 v18226 v18644 v17118 v17329 v20149 v20429 \
      v24545 v25158 v27528 v28332 v24889 v25365 v29123 v29255;v16340 v16564 v18232 v18651 v171\
      19 v17330 v20143 v20423 v24544 v25157 v27512 v28314 v24888 v25364 v29117 v29249;v05465 v\
      06325 v07615 v07813;v16342 v16567 v18241 v18662 v17122 v17334 v20152 v20431 v24547 v2516\
      1 v27530 v28335 v24892 v25369 v29104 v29236;v05458 v06318 v07586 v07773;v16341 v16566 v1\
      8240 v18661 v17120 v17332 v20150 v20425 v24546 v25160 v27529 v28334 v24891 v25368 v2909\
      6 v29228;v05594 v06521 v07690 v08052;v16361 v16595 v18263 v18690 v17149 v17368 v20188 v2\
      0456 v24573 v25204 v27583 v28398 v24944 v25401 v29189 v29333;v05517 v06430 v07643 v07903\
      \x3bv16350 v16582 v18256 v18682 v17137 v17354 v20169 v20439 v24563 v25193 v27558 v28370 \
      v24932 v25393 v29143 v29276;v16366 v16601 v18263 v18690 v17150 v17369 v20182 v20450 v245\
      71 v25203 v27567 v28380 v24943 v25400 v29183 v29327;v05636 v06577 v07699 v08013;v16368 v\
      16604 v18270 v18699 v17153 v17373 v20191 v20458 v24575 v25207 v27585 v28401 v24947 v2540\
      5 v29170 v29314;v05629 v06570 v07670 v07973;v16367 v16603 v18269 v18698 v17151 v17371 v2\
      0189 v20452 v24574 v25206 v27584 v28400 v24946 v25404 v29162 v29306;v04105 v04603 v0558\
      9 v06516"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v15997/0612534/0235641 v16159/0631524/0352641 v16361/0621534/0325641 v16595/0631\
    524/0352641 v16361/0623415/0523461 v16595/0632415/0532461 v18262/0632514/0532641 v18689/063251\
    4/0532641 v16816/0614253/0246351 v21710/0642135/0435261 v18301/0623541/0623541 v22274/0642531/\
    0635241 v18301/0624135/0425361 v22274/0643125/0453261 v25706/0652413/0536421 v25932/0652413/05\
    36421;v04115/051342/025341 v04619/053241/053241 v05601/052341/052341 v06535/053241/053241;v159\
    98/0513426/0253416 v16161/0532416/0532416 v16369/0621534/0325641 v16605/0631524/0352641 v16362\
    /0523416/0523416 v16597/0532416/0532416 v18266/0631425/0352461 v18694/0631425/0352461 v16819/0\
    615243/0246531 v21714/0643125/0453261 v18327/0623541/0623541 v22304/0642531/0635241 v18305/062\
    4135/0425361 v22279/0643125/0453261 v25711/0651324/0354621 v25938/0651324/0354621;v05427/03145\
    2/025134 v06269/043251/053214 v07606/042351/052314 v07852/143250/503214;v16335/0314526/025134\
    6 v16558/0432516/0532146 v18226/0431625/0352164 v18644/0431625/0352164 v17118/0423516/0523146 \
    v17329/0432516/0532146 v20149/0532614/0532614 v20429/0532614/0532614 v24545/0516324/0254613 v2\
    5158/0643215/0543261 v27528/0643512/0563241 v28332/0643512/0563241 v24889/0634215/0542361 v253\
    65/0643215/0543261 v29123/1652403/5036421 v29255/1652403/5036421;v16340/0314526/0251346 v16564\
    /0432516/0532146 v18232/0431625/0352164 v18651/0431625/0352164 v17119/0523416/0523416 v17330/0\
    532416/0532416 v20143/0632514/0532641 v20423/0632514/0532641 v24544/0516324/0254613 v25157/064\
    3215/0543261 v27512/0643512/0563241 v28314/0643512/0563241 v24888/0634215/0542361 v25364/06432\
    15/0543261 v29117/1652403/5036421 v29249/1652403/5036421;v05465/042351/052314 v06325/043251/05\
    3214 v07615/143250/503214 v07813/143250/503214;v16342/0423516/0523146 v16567/0432516/0532146 v\
    18241/0431625/0352164 v18662/0431625/0352164 v17122/0523416/0523416 v17334/0532416/0532416 v20\
    152/0632514/0532641 v20431/1542603/5036214 v24547/0625314/0524631 v25161/0643215/0543261 v2753\
    0/0643512/0563241 v28335/0643512/0563241 v24892/0634215/0542361 v25369/0643215/0543261 v29104/\
    1652403/5036421 v29236/1652403/5036421;v05458/031452/025134 v06318/043251/053214 v07586/153240\
    /503241 v07773/153240/503241;v16341/0314526/0251346 v16566/0432516/0532146 v18240/0431625/0352\
    164 v18661/0431625/0352164 v17120/0523416/0523416 v17332/0532416/0532416 v20150/0632514/053264\
    1 v20425/1642503/5036241 v24546/0516324/0254613 v25160/0643215/0543261 v27529/0643512/0563241 \
    v28334/0643512/0563241 v24891/0634215/0542361 v25368/0643215/0543261 v29096/1652403/5036421 v2\
    9228/1652403/5036421;v05594/042351/052314 v06521/043251/053214 v07690/042351/052314 v08052/143\
    250/503214;v16361/0423516/0523146 v16595/0432516/0532146 v18263/0431625/0352164 v18690/0431625\
    /0352164 v17149/0423516/0523146 v17368/0432516/0532146 v20188/0532614/0532614 v20456/0532614/0\
    532614 v24573/0625314/0524631 v25204/0643215/0543261 v27583/0643512/0563241 v28398/0643512/056\
    3241 v24944/0634215/0542361 v25401/0643215/0543261 v29189/1652403/5036421 v29333/1652403/50364\
    21;v05517/042351/052314 v06430/043251/053214 v07643/052341/052341 v07903/153240/503241;v16350/\
    0423516/0523146 v16582/0432516/0532146 v18256/0532614/0532614 v18682/0532614/0532614 v17137/05\
    23416/0523416 v17354/0532416/0532416 v20169/0632514/0532641 v20439/0632514/0532641 v24563/0625\
    314/0524631 v25193/0643215/0543261 v27558/0643512/0563241 v28370/0643512/0563241 v24932/063421\
    5/0542361 v25393/0643215/0543261 v29143/1652403/5036421 v29276/1652403/5036421;v16366/0423516/\
    0523146 v16601/0432516/0532146 v18263/0532614/0532614 v18690/0532614/0532614 v17150/0523416/05\
    23416 v17369/0532416/0532416 v20182/0632514/0532641 v20450/0632514/0532641 v24571/0625314/0524\
    631 v25203/0643215/0543261 v27567/0643512/0563241 v28380/0643512/0563241 v24943/0634215/054236\
    1 v25400/0643215/0543261 v29183/1652403/5036421 v29327/1652403/5036421;v05636/042351/052314 v0\
    6577/043251/053214 v07699/143250/503214 v08013/143250/503214;v16368/0423516/0523146 v16604/043\
    2516/0532146 v18270/0532614/0532614 v18699/0532614/0532614 v17153/0523416/0523416 v17373/05324\
    16/0532416 v20191/0632514/0532641 v20458/1542603/5036214 v24575/0625314/0524631 v25207/0643215\
    /0543261 v27585/0643512/0563241 v28401/0643512/0563241 v24947/0634215/0542361 v25405/0643215/0\
    543261 v29170/1652403/5036421 v29314/1652403/5036421;v05629/042351/052314 v06570/043251/05321\
    4 v07670/153240/503241 v07973/153240/503241;v16367/0423516/0523146 v16603/0432516/0532146 v182\
    69/0532614/0532614 v18698/0532614/0532614 v17151/0523416/0523416 v17371/0532416/0532416 v20189\
    /0632514/0532641 v20452/1642503/5036241 v24574/0625314/0524631 v25206/0643215/0543261 v27584/0\
    643512/0563241 v28400/0643512/0563241 v24946/0634215/0542361 v25404/0643215/0543261 v29162/165\
    2403/5036421 v29306/1652403/5036421;v04105/051243/023541 v04603/053142/035241 v05589/052341/05\
    2341 v06516/053241/053241"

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
    ";;;;;;;;;;;;;;;v01445 v02275;v04126 v04641 v05664 v06633;v02544 v02756;v05441 v06297 v09552 v0\
    9683;v05465 v06332 v09558 v09690;v02541 v02684;v05489 v06395 v09565 v09697;v02533 v02743;v0547\
    7 v06381 v09572 v09704;v02771 v03083;v05615 v06549 v09684 v10263;v02618 v02917;v05538 v06458 v\
    09658 v10246;v05643 v06584 v09698 v10269;v02765 v02988;v05678 v06647 v09731 v10268;v02710 v030\
    14;v05664 v06633 v09724 v10275;v01404 v02197"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v01445/04123/02341 v02275/04312/03421;v04126/041235/023415 v04641/043125/03421\
    5 v05664/052134/032451 v06633/053124/034251;v02544/30124/12304 v02756/32401/34102;v05441/03142\
    5/024135 v06297/043215/043215 v09552/134025/304125 v09683/134025/304125;v05465/031425/024135 v\
    06332/043215/043215 v09558/134025/304125 v09690/134025/304125;v02541/40213/13240 v02684/23410/\
    43012;v05489/031425/024135 v06395/043215/043215 v09565/134025/304125 v09697/134025/304125;v025\
    33/21034/21034 v02743/32401/34102;v05477/031425/024135 v06381/043215/043215 v09572/134025/3041\
    25 v09704/134025/304125;v02771/04231/04231 v03083/23410/43012;v05615/042315/042315 v06549/0432\
    15/043215 v09684/043125/034215 v10263/134025/304125;v02618/14320/40321 v02917/14320/40321;v055\
    38/042315/042315 v06458/043215/043215 v09658/053214/043251 v10246/053214/043251;v05643/042315/\
    042315 v06584/043215/043215 v09698/053214/043251 v10269/134025/304125;v02765/14320/40321 v0298\
    8/23410/43012;v05678/042315/042315 v06647/043215/043215 v09731/043125/034215 v10268/245103/430\
    512;v02710/14320/40321 v03014/14320/40321;v05664/042315/042315 v06633/043215/043215 v09724/053\
    214/043251 v10275/154203/403521;v01404/04123/02341 v02197/04312/03421"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v16000 v16165 v16372 v16612 v16372 v16612 v18273 v18705 v16831 v21732 v18\
      341 v22324 v18341 v22324 v25723 v25955;v05441 v06297 v07622 v07859;v16337 v16562 v18227 \
      v18646 v17123 v17335 v20153 v20432 v24552 v25176 v27539 v28345 v24915 v25389 v29129 v292\
      61;v16342 v16568 v18233 v18653 v17127 v17340 v20146 v20426 v24547 v25163 v27518 v28321 v\
      24909 v25385 v29120 v29252;v05489 v06395 v07621 v07820;v16346 v16577 v18245 v18671 v1713\
      3 v17350 v20161 v20433 v24559 v25188 v27548 v28360 v24927 v25388 v29107 v29239;v05477 v0\
      6381 v07592 v07779;v16344 v16575 v18244 v18670 v17130 v17347 v20157 v20427 v24556 v2518\
      5 v27544 v28356 v24924 v25384 v29099 v29231;v05615 v06549 v07706 v08059;v16364 v16599 v1\
      8264 v18692 v17154 v17374 v20192 v20459 v24587 v25222 v27594 v28411 v24970 v25425 v2919\
      5 v29339;v05538 v06458 v07647 v07909;v16353 v16586 v18259 v18686 v17141 v17359 v20172 v2\
      0440 v24568 v25200 v27564 v28377 v24940 v25397 v29146 v29279;v16369 v16605 v18266 v1869\
      4 v17158 v17379 v20185 v20453 v24576 v25209 v27573 v28387 v24964 v25421 v29186 v29330;v0\
      5678 v06647 v07705 v08020;v16374 v16614 v18274 v18706 v17164 v17389 v20200 v20460 v2459\
      4 v25234 v27603 v28426 v24982 v25424 v29173 v29317;v05664 v06633 v07676 v07979;v16372 v1\
      6612 v18273 v18705 v17161 v17386 v20196 v20454 v24591 v25231 v27599 v28422 v24979 v2542\
      0 v29165 v29309;v04111 v04615 v05638 v06579"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v16000/0412536/0235146 v16165/0431526/0352146 v16372/0521634/0325614 v16612/05\
    31624/0352614 v16372/0523416/0523416 v16612/0532416/0532416 v18273/0632514/0532641 v18705/0632\
    514/0532641 v16831/0614253/0246351 v21732/0642135/0435261 v18341/0623541/0623541 v22324/064253\
    1/0635241 v18341/0624135/0425361 v22324/0643125/0453261 v25723/0652413/0536421 v25955/0652413/\
    0536421;v05441/031452/025134 v06297/043251/053214 v07622/042351/052314 v07859/143250/503214;v1\
    6337/0314526/0251346 v16562/0432516/0532146 v18227/0431625/0352164 v18646/0431625/0352164 v171\
    23/0423516/0523146 v17335/0432516/0532146 v20153/0532614/0532614 v20432/0532614/0532614 v24552\
    /0516324/0254613 v25176/0643215/0543261 v27539/0643512/0563241 v28345/0643512/0563241 v24915/0\
    634215/0542361 v25389/0643215/0543261 v29129/1652403/5036421 v29261/1652403/5036421;v16342/031\
    4625/0251364 v16568/0432615/0532164 v18233/0431625/0352164 v18653/0431625/0352164 v17127/04235\
    16/0523146 v17340/0432516/0532146 v20146/0532614/0532614 v20426/0532614/0532614 v24547/0516423\
    /0256413 v25163/0643512/0563241 v27518/0643512/0563241 v28321/0643512/0563241 v24909/0634215/0\
    542361 v25385/0643215/0543261 v29120/1652403/5036421 v29252/1652403/5036421;v05489/031452/0251\
    34 v06395/043251/053214 v07621/143250/503214 v07820/143250/503214;v16346/0314526/0251346 v1657\
    7/0432516/0532146 v18245/0431625/0352164 v18671/0431625/0352164 v17133/0423516/0523146 v17350/\
    0432516/0532146 v20161/0532614/0532614 v20433/1542603/5036214 v24559/0516324/0254613 v25188/06\
    43215/0543261 v27548/0643512/0563241 v28360/0643512/0563241 v24927/0634215/0542361 v25388/1652\
    304/5034621 v29107/1652403/5036421 v29239/1652403/5036421;v05477/031452/025134 v06381/043251/0\
    53214 v07592/143250/503214 v07779/143250/503214;v16344/0314526/0251346 v16575/0432516/0532146 \
    v18244/0431625/0352164 v18670/0431625/0352164 v17130/0423516/0523146 v17347/0432516/0532146 v2\
    0157/0532614/0532614 v20427/1542603/5036214 v24556/0516324/0254613 v25185/0643215/0543261 v275\
    44/0643512/0563241 v28356/0643512/0563241 v24924/0634215/0542361 v25384/1652304/5034621 v29099\
    /1652403/5036421 v29231/1652403/5036421;v05615/042351/052314 v06549/043251/053214 v07706/04235\
    1/052314 v08059/143250/503214;v16364/0423516/0523146 v16599/0432516/0532146 v18264/0431625/035\
    2164 v18692/0431625/0352164 v17154/0423516/0523146 v17374/0432516/0532146 v20192/0532614/05326\
    14 v20459/0532614/0532614 v24587/0625314/0524631 v25222/0643215/0543261 v27594/0643512/056324\
    1 v28411/0643512/0563241 v24970/0634215/0542361 v25425/0643215/0543261 v29195/1652403/5036421 \
    v29339/1652403/5036421;v05538/042351/052314 v06458/043251/053214 v07647/143250/503214 v07909/1\
    43250/503214;v16353/0423516/0523146 v16586/0432516/0532146 v18259/0532614/0532614 v18686/05326\
    14/0532614 v17141/0423516/0523146 v17359/0432516/0532146 v20172/0532614/0532614 v20440/0532614\
    /0532614 v24568/0625314/0524631 v25200/0643215/0543261 v27564/0643512/0563241 v28377/0643512/0\
    563241 v24940/0634215/0542361 v25397/1652304/5034621 v29146/1652403/5036421 v29279/1652403/503\
    6421;v16369/0423615/0523164 v16605/0432615/0532164 v18266/0532614/0532614 v18694/0532614/05326\
    14 v17158/0423516/0523146 v17379/0432516/0532146 v20185/0532614/0532614 v20453/0532614/053261\
    4 v24576/0625413/0526431 v25209/0643512/0563241 v27573/0643512/0563241 v28387/0643512/0563241 \
    v24964/0634215/0542361 v25421/0643215/0543261 v29186/1652403/5036421 v29330/1652403/5036421;v0\
    5678/042351/052314 v06647/043251/053214 v07705/143250/503214 v08020/143250/503214;v16374/04235\
    16/0523146 v16614/0432516/0532146 v18274/0431625/0352164 v18706/0431625/0352164 v17164/0423516\
    /0523146 v17389/0432516/0532146 v20200/0532614/0532614 v20460/1542603/5036214 v24594/0625314/0\
    524631 v25234/0643215/0543261 v27603/0643512/0563241 v28426/0643512/0563241 v24982/0634215/054\
    2361 v25424/1652304/5034621 v29173/1652403/5036421 v29317/1652403/5036421;v05664/042351/05231\
    4 v06633/043251/053214 v07676/143250/503214 v07979/143250/503214;v16372/0423516/0523146 v16612\
    /0432516/0532146 v18273/0532614/0532614 v18705/0532614/0532614 v17161/0423516/0523146 v17386/0\
    432516/0532146 v20196/0532614/0532614 v20454/1542603/5036214 v24591/0625314/0524631 v25231/064\
    3215/0543261 v27599/0643512/0563241 v28422/0643512/0563241 v24979/0634215/0542361 v25420/16523\
    04/5034621 v29165/1652403/5036421 v29309/1652403/5036421;v04111/041253/023514 v04615/043152/03\
    5214 v05638/052341/052341 v06579/053241/053241"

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
    ";;;;;;;;;;;;;;;;;v01374 v02151;v07014 v08543 v09760 v10034;v07034 v08549 v09787 v10041;v0\
      1311 v02067;v07021 v08562 v09766 v09999;v01390 v02183;v07028 v08569 v09776 v10020;v0271\
      9 v03057;v08233 v08718 v10378 v10709;v02740 v03005;v08238 v08669 v10364 v10646;v08245 v0\
      8725 v10385 v10716;v02588 v02884;v08252 v08739 v10390 v10674;v02677 v02981;v08266 v0874\
      6 v10397 v10695;v02525 v02778"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v01374/40123/12340 v02151/40312/13420;v07014/201453/120534 v08543/034125/0341\
    25 v09760/401352/125304 v10034/235014/340152;v07034/201453/120534 v08549/034125/034125 v09787/\
    401352/125304 v10041/235014/340152;v01311/40132/12430 v02067/40321/14320;v07021/201543/120543 \
    v08562/034215/043125 v09766/502341/152340 v09999/235014/340152;v01390/40132/12430 v02183/40321\
    /14320;v07028/201543/120543 v08569/034215/043125 v09776/401352/125304 v10020/235014/340152;v02\
    719/40231/14230 v03057/41320/41320;v08233/012435/012435 v08718/034215/043125 v10378/134025/304\
    125 v10709/235014/340152;v02740/40231/14230 v03005/32410/43102;v08238/012435/012435 v08669/034\
    215/043125 v10364/134025/304125 v10646/235014/340152;v08245/012435/012435 v08725/034215/04312\
    5 v10385/134025/304125 v10716/235014/340152;v02588/40231/14230 v02884/41320/41320;v08252/01243\
    5/012435 v08739/034215/043125 v10390/235014/340152 v10674/235014/340152;v02677/41320/41320 v02\
    981/41320/41320;v08266/012435/012435 v08746/034215/043125 v10397/134025/304125 v10695/235014/3\
    40152;v02525/03124/02314 v02778/23401/34012"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v17653 v17767 v19017 v19505 v19017 v19505 v21090 v21127 v23482 v32054 v3212\
    8 v32207 v32128 v32207 v33333 v33371;v17654 v17768 v19018 v19506 v19019 v19507 v21091 v21128 v\
    23485 v32052 v32133 v32202 v32136 v32205 v33331 v33369;v07021 v08562 v09749 v09894;v17655 v177\
    70 v19023 v19512 v19020 v19509 v21092 v21112 v23483 v32043 v32130 v32193 v32129 v32180 v33321 \
    v33359;v07028 v08569 v09772 v09971;v17656 v17771 v19024 v19513 v19021 v19510 v21093 v21124 v23\
    484 v32048 v32132 v32198 v32131 v32187 v33327 v33365;v08233 v08718 v09986 v10183;v17679 v1779\
    4 v19107 v19615 v19062 v19560 v21106 v21155 v32057 v32125 v32639 v32705 v32262 v32328 v33437 v\
    33515;v08238 v08669 v09832 v10089;v17680 v17787 v19099 v19606 v19054 v19551 v21101 v21136 v320\
    63 v32097 v32619 v32685 v32218 v32284 v33383 v33461;v17681 v17795 v19108 v19616 v19064 v19562 \
    v21107 v21156 v32062 v32123 v32634 v32700 v32260 v32326 v33432 v33510;v08252 v08739 v09881 v10\
    129;v17682 v17797 v19113 v19622 v19065 v19564 v21109 v21144 v32058 v32104 v32625 v32691 v3223\
    5 v32301 v33402 v33480;v08266 v08746 v09923 v10155;v17684 v17798 v19114 v19623 v19066 v19565 v\
    21110 v21149 v32060 v32110 v32630 v32696 v32242 v32308 v33410 v33488;v05412 v06258 v09536 v097\
    09"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v17653/0123546/0123546 v17767/0341526/0351246 v19017/0341625/0351264 v19505/\
    0341625/0351264 v19017/0342516/0531246 v19505/0342516/0531246 v21090/0342615/0531264 v21127/23\
    61504/5301642 v23482/2015364/1204635 v32054/2560314/3504612 v32128/3015462/1260435 v32207/2560\
    413/3506412 v32128/3016254/1240653 v32207/2561304/5304612 v33333/2561403/5306412 v33371/256140\
    3/5306412;v17654/0123645/0123564 v17768/0341625/0351264 v19018/0341625/0351264 v19506/0341625/\
    0351264 v19019/0342516/0531246 v19507/0342516/0531246 v21091/0342615/0531264 v21128/2361504/53\
    01642 v23485/2015463/1206435 v32052/2560413/3506412 v32133/3015462/1260435 v32202/2560413/3506\
    412 v32136/3016254/1240653 v32205/2561304/5304612 v33331/2561403/5306412 v33369/2561403/530641\
    2;v07021/201534/120453 v08562/034251/053124 v09749/401523/124503 v09894/235140/530142;v17655/0\
    124536/0125346 v17770/0342516/0531246 v19023/0341625/0351264 v19512/0341625/0351264 v19020/034\
    2516/0531246 v19509/0342516/0531246 v21092/1352604/5031624 v21112/2361504/5301642 v23483/20163\
    54/1204653 v32043/2561304/5304612 v32130/3015462/1260435 v32193/2560413/3506412 v32129/3016254\
    /1240653 v32180/2561304/5304612 v33321/2561403/5306412 v33359/2561403/5306412;v07028/201534/12\
    0453 v08569/034251/053124 v09772/401523/124503 v09971/235140/530142;v17656/0124536/0125346 v17\
    771/0342516/0531246 v19024/0341625/0351264 v19513/0341625/0351264 v19021/0342516/0531246 v1951\
    0/0342516/0531246 v21093/0342615/0531264 v21124/2361504/5301642 v23484/2016354/1204653 v32048/\
    2561304/5304612 v32132/3015462/1260435 v32198/2560413/3506412 v32131/3016254/1240653 v32187/25\
    61304/5304612 v33327/2561403/5306412 v33365/2561403/5306412;v08233/012453/012534 v08718/034251\
    /053124 v09986/134250/503124 v10183/134250/503124;v17679/0124536/0125346 v17794/0342516/053124\
    6 v19107/0341625/0351264 v19615/0341625/0351264 v19062/0342516/0531246 v19560/0342516/0531246 \
    v21106/0342615/0531264 v21155/1352604/5031624 v32057/2016354/1204653 v32125/2561304/5304612 v3\
    2639/2560413/3506412 v32705/2560413/3506412 v32262/2561304/5304612 v32328/2561304/5304612 v334\
    37/2561403/5306412 v33515/2561403/5306412;v08238/012453/012534 v08669/034251/053124 v09832/134\
    250/503124 v10089/134250/503124;v17680/0124536/0125346 v17787/0342516/0531246 v19099/0341625/0\
    351264 v19606/0341625/0351264 v19054/0342516/0531246 v19551/0342516/0531246 v21101/0342615/053\
    1264 v21136/1352604/5031624 v32063/2016354/1204653 v32097/2561304/5304612 v32619/2560413/35064\
    12 v32685/2560413/3506412 v32218/2561304/5304612 v32284/2561304/5304612 v33383/2561403/530641\
    2 v33461/2561403/5306412;v17681/0124635/0125364 v17795/0342615/0531264 v19108/0341625/0351264 \
    v19616/0341625/0351264 v19064/0342516/0531246 v19562/0342516/0531246 v21107/0342615/0531264 v2\
    1156/1352604/5031624 v32062/2016453/1206453 v32123/2561403/5306412 v32634/2560413/3506412 v327\
    00/2560413/3506412 v32260/2561304/5304612 v32326/2561304/5304612 v33432/2561403/5306412 v33510\
    /2561403/5306412;v08252/012453/012534 v08739/034251/053124 v09881/134250/503124 v10129/134250/\
    503124;v17682/0124536/0125346 v17797/0342516/0531246 v19113/0341625/0351264 v19622/0341625/035\
    1264 v19065/0342516/0531246 v19564/0342516/0531246 v21109/1352604/5031624 v21144/1352604/50316\
    24 v32058/2016354/1204653 v32104/2561304/5304612 v32625/2560413/3506412 v32691/2560413/350641\
    2 v32235/2561304/5304612 v32301/2561304/5304612 v33402/2561403/5306412 v33480/2561403/5306412;\
    v08266/012453/012534 v08746/034251/053124 v09923/134250/503124 v10155/134250/503124;v17684/012\
    4536/0125346 v17798/0342516/0531246 v19114/0341625/0351264 v19623/0341625/0351264 v19066/03425\
    16/0531246 v19565/0342516/0531246 v21110/0342615/0531264 v21149/1352604/5031624 v32060/2016354\
    /1204653 v32110/2561304/5304612 v32630/2560413/3506412 v32696/2560413/3506412 v32242/2561304/5\
    304612 v32308/2561304/5304612 v33410/2561403/5306412 v33488/2561403/5306412;v05412/031254/0231\
    54 v06258/043152/035214 v09536/043251/053214 v09709/134250/503124"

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
    ";;;;;;;;;;;;;;;;;;;v17658 v17773 v19026 v19515 v19026 v19515 v21096 v21130 v23498 v32051 v3215\
    2 v32201 v32152 v32201 v33330 v33368;v07068 v08588 v09755 v09901;v17659 v17775 v19036 v19527 v\
    19027 v19517 v21094 v21114 v23491 v32042 v32147 v32192 v32140 v32178 v33320 v33358;v07088 v085\
    95 v09779 v09978;v17660 v17776 v19037 v19528 v19028 v19518 v21098 v21126 v23495 v32047 v32150 \
    v32197 v32145 v32185 v33326 v33364;v08245 v08725 v09993 v10190;v17681 v17795 v19109 v19617 v19\
    063 v19561 v21108 v21157 v32062 v32123 v32637 v32703 v32257 v32323 v33435 v33513;v08245 v0867\
    6 v09839 v10096;v17681 v17788 v19101 v19608 v19055 v19552 v21103 v21138 v32062 v32096 v32618 v\
    32684 v32216 v32282 v33382 v33460;v17687 v17802 v19116 v19625 v19071 v19570 v21116 v21162 v320\
    79 v32122 v32633 v32699 v32256 v32322 v33431 v33509;v08283 v08781 v09888 v10136;v17688 v17804 \
    v19126 v19637 v19072 v19572 v21111 v21146 v32068 v32103 v32624 v32690 v32233 v32299 v33401 v33\
    479;v08290 v08788 v09930 v10162;v17689 v17805 v19127 v19638 v19073 v19573 v21118 v21151 v3207\
    3 v32109 v32629 v32695 v32240 v32306 v33409 v33487;v05424 v06265 v09543 v09716"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v17658/0123546/0123546 v17773/0341526/0351246 v19026/0341625/0351264 v\
      19515/0341625/0351264 v19026/0342516/0531246 v19515/0342516/0531246 v21096/0342615/05312\
      64 v21130/2361504/5301642 v23498/2015364/1204635 v32051/2560314/3504612 v32152/2560413/3\
      506412 v32201/2560413/3506412 v32152/2561304/5304612 v32201/2561304/5304612 v33330/25614\
      03/5306412 v33368/2561403/5306412;v07068/201534/120453 v08588/034251/053124 v09755/50241\
      3/142530 v09901/235140/530142;v17659/0124536/0125346 v17775/0342516/0531246 v19036/03416\
      25/0351264 v19527/0341625/0351264 v19027/0342516/0531246 v19517/0342516/0531246 v21094/1\
      352604/5031624 v21114/2361504/5301642 v23491/2016354/1204653 v32042/2561304/5304612 v321\
      47/3015462/1260435 v32192/2560413/3506412 v32140/2561304/5304612 v32178/2561304/5304612 \
      v33320/2561403/5306412 v33358/2561403/5306412;v07088/201534/120453 v08595/034251/053124 \
      v09779/134250/503124 v09978/235140/530142;v17660/0124536/0125346 v17776/0342516/0531246 \
      v19037/0341625/0351264 v19528/0341625/0351264 v19028/0342516/0531246 v19518/0342516/0531\
      246 v21098/1352604/5031624 v21126/2361504/5301642 v23495/2016354/1204653 v32047/2561304/\
      5304612 v32150/2560413/3506412 v32197/2560413/3506412 v32145/2561304/5304612 v32185/2561\
      304/5304612 v33326/2561403/5306412 v33364/2561403/5306412;v08245/012453/012534 v08725/03\
      4251/053124 v09993/134250/503124 v10190/134250/503124;v17681/0124536/0125346 v17795/0342\
      516/0531246 v19109/0341625/0351264 v19617/0341625/0351264 v19063/0342516/0531246 v19561/\
      0342516/0531246 v21108/0342615/0531264 v21157/1352604/5031624 v32062/2016354/1204653 v32\
      123/2561304/5304612 v32637/2560413/3506412 v32703/2560413/3506412 v32257/2561304/530461\
      2 v32323/2561304/5304612 v33435/2561403/5306412 v33513/2561403/5306412;v08245/034251/053\
      124 v08676/034251/053124 v09839/134250/503124 v10096/134250/503124;v17681/0342516/053124\
      6 v17788/0342516/0531246 v19101/0341625/0351264 v19608/0341625/0351264 v19055/0342516/05\
      31246 v19552/0342516/0531246 v21103/0342615/0531264 v21138/1352604/5031624 v32062/256130\
      4/5304612 v32096/2561304/5304612 v32618/2560413/3506412 v32684/2560413/3506412 v32216/25\
      61304/5304612 v32282/2561304/5304612 v33382/2561403/5306412 v33460/2561403/5306412;v1768\
      7/0124536/0125346 v17802/0342516/0531246 v19116/0341625/0351264 v19625/0341625/0351264 v\
      19071/0342516/0531246 v19570/0342516/0531246 v21116/0342615/0531264 v21162/1352604/50316\
      24 v32079/2016354/1204653 v32122/2561304/5304612 v32633/2560413/3506412 v32699/2560413/3\
      506412 v32256/2561304/5304612 v32322/2561304/5304612 v33431/2561403/5306412 v33509/25614\
      03/5306412;v08283/012453/012534 v08781/034251/053124 v09888/134250/503124 v10136/134250/\
      503124;v17688/0124536/0125346 v17804/0342516/0531246 v19126/0341625/0351264 v19637/03416\
      25/0351264 v19072/0342516/0531246 v19572/0342516/0531246 v21111/1352604/5031624 v21146/1\
      352604/5031624 v32068/2016354/1204653 v32103/2561304/5304612 v32624/2560413/3506412 v326\
      90/2560413/3506412 v32233/2561304/5304612 v32299/2561304/5304612 v33401/2561403/5306412 \
      v33479/2561403/5306412;v08290/034251/053124 v08788/034251/053124 v09930/134250/503124 v1\
      0162/134250/503124;v17689/0342516/0531246 v17805/0342516/0531246 v19127/0341625/0351264 \
      v19638/0341625/0351264 v19073/0342516/0531246 v19573/0342516/0531246 v21118/1352604/5031\
      624 v21151/1352604/5031624 v32073/2561304/5304612 v32109/2561304/5304612 v32629/2560413/\
      3506412 v32695/2560413/3506412 v32240/2561304/5304612 v32306/2561304/5304612 v33409/2561\
      403/5306412 v33487/2561403/5306412;v05424/031254/023154 v06265/043152/035214 v09543/0432\
      51/053214 v09716/134250/503124"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v01295 v02051;v07047 v08635 v09748 v09880;v01353 v02130;v07061 v08642 v097\
    56 v09887;v02643 v03036;v08259 v08753 v10298 v10520;v02677 v02963;v08266 v08704 v10291 v10499;\
    v08290 v08795 v10305 v10527;v02567 v02863;v08307 v08858 v10297 v10506;v02664 v02960;v08324 v08\
    879 v10304 v10513;v02536 v02704"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v01295/40123/12340 v02051/40312/13420;v07047/201453/120534 v08635/034\
      125/034125 v09748/502341/152340 v09880/235014/340152;v01353/40123/12340 v02130/40312/134\
      20;v07061/201453/120534 v08642/034125/034125 v09756/401352/125304 v09887/235014/340152;v\
      02643/40231/14230 v03036/41320/41320;v08259/012435/012435 v08753/034215/043125 v10298/13\
      4025/304125 v10520/235014/340152;v02677/40231/14230 v02963/32410/43102;v08266/034215/043\
      125 v08704/034215/043125 v10291/235014/340152 v10499/235014/340152;v08290/012435/012435 \
      v08795/034215/043125 v10305/134025/304125 v10527/235014/340152;v02567/40231/14230 v02863\
      /41320/41320;v08307/012435/012435 v08858/034215/043125 v10297/235014/340152 v10506/23501\
      4/340152;v02664/40231/14230 v02960/41320/41320;v08324/012435/012435 v08879/034215/04312\
      5 v10304/235014/340152 v10513/235014/340152;v02536/40231/14230 v02704/23401/34012"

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
    ";;;;;;;;;;;;;;;;;;;;;v17662 v17782 v19041 v19538 v19041 v19538 v21092 v21109 v23488 v32040 v32\
    138 v32176 v32138 v32176 v33317 v33355;v07061 v08642 v09782 v09957;v17664 v17783 v19042 v1953\
    9 v19045 v19542 v21094 v21111 v23490 v32041 v32139 v32177 v32143 v32183 v33318 v33356;v08259 v\
    08753 v10000 v10195;v17683 v17799 v19110 v19619 v19068 v19567 v21112 v21158 v32059 v32115 v326\
    04 v32670 v32248 v32314 v33423 v33501;v08266 v08704 v09846 v10103;v17684 v17792 v19102 v19610 \
    v19060 v19558 v21104 v21139 v32060 v32094 v32599 v32665 v32214 v32280 v33379 v33457;v17689 v17\
    806 v19117 v19627 v19081 v19582 v21119 v21159 v32073 v32114 v32602 v32668 v32247 v32313 v3342\
    1 v33499;v08307 v08858 v09895 v10128;v17692 v17815 v19131 v19648 v19086 v19593 v21112 v21144 v\
    32066 v32101 v32600 v32666 v32231 v32297 v33398 v33476;v08324 v08879 v09937 v10169;v17695 v178\
    18 v19132 v19649 v19090 v19597 v21119 v21152 v32071 v32107 v32601 v32667 v32238 v32304 v33406 \
    v33484;v05445 v06286 v09569 v09722"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v17662/0123546/0123546 v17782/0341526/0351246 v19041/0341625/0351264 v195\
    38/0341625/0351264 v19041/0342516/0531246 v19538/0342516/0531246 v21092/2361504/5301642 v21109\
    /2361504/5301642 v23488/2015364/1204635 v32040/2560314/3504612 v32138/3015462/1260435 v32176/2\
    560413/3506412 v32138/3016254/1240653 v32176/2561304/5304612 v33317/2561403/5306412 v33355/256\
    1403/5306412;v07061/201435/120435 v08642/034152/035124 v09782/502413/142530 v09957/235140/5301\
    42;v17664/0123546/0123546 v17783/0341526/0351246 v19042/0341625/0351264 v19539/0341625/035126\
    4 v19045/0342516/0531246 v19542/0342516/0531246 v21094/2360415/3501462 v21111/2360415/3501462 \
    v23490/2015364/1204635 v32041/2560314/3504612 v32139/3015462/1260435 v32177/2560413/3506412 v3\
    2143/2561304/5304612 v32183/2561304/5304612 v33318/2560314/3504612 v33356/2560314/3504612;v082\
    59/012453/012534 v08753/034251/053124 v10000/134250/503124 v10195/235140/530142;v17683/0124536\
    /0125346 v17799/0342516/0531246 v19110/0341625/0351264 v19619/0341625/0351264 v19068/0342516/0\
    531246 v19567/0342516/0531246 v21112/0342615/0531264 v21158/2361504/5301642 v32059/2016354/120\
    4653 v32115/2561304/5304612 v32604/2560413/3506412 v32670/2560413/3506412 v32248/2561304/53046\
    12 v32314/2561304/5304612 v33423/2561403/5306412 v33501/2561403/5306412;v08266/034251/053124 v\
    08704/034251/053124 v09846/134250/503124 v10103/134250/503124;v17684/0342516/0531246 v17792/03\
    42516/0531246 v19102/0341625/0351264 v19610/0341625/0351264 v19060/0342516/0531246 v19558/0342\
    516/0531246 v21104/1352604/5031624 v21139/1352604/5031624 v32060/2561304/5304612 v32094/256130\
    4/5304612 v32599/2560413/3506412 v32665/2560413/3506412 v32214/2561304/5304612 v32280/2561304/\
    5304612 v33379/2561403/5306412 v33457/2561403/5306412;v17689/0124635/0125364 v17806/0342615/05\
    31264 v19117/0341625/0351264 v19627/0341625/0351264 v19081/0342516/0531246 v19582/0342516/0531\
    246 v21119/0342615/0531264 v21159/2361504/5301642 v32073/2016453/1206453 v32114/2561403/530641\
    2 v32602/2560413/3506412 v32668/2560413/3506412 v32247/2561304/5304612 v32313/2561304/5304612 \
    v33421/2561403/5306412 v33499/2561403/5306412;v08307/012453/012534 v08858/034251/053124 v09895\
    /134250/503124 v10128/235140/530142;v17692/0124536/0125346 v17815/0342516/0531246 v19131/03416\
    25/0351264 v19648/0341625/0351264 v19086/0342516/0531246 v19593/0342516/0531246 v21112/1352604\
    /5031624 v21144/2361504/5301642 v32066/2016354/1204653 v32101/2561304/5304612 v32600/2560413/3\
    506412 v32666/2560413/3506412 v32231/2561304/5304612 v32297/2561304/5304612 v33398/2561403/530\
    6412 v33476/2561403/5306412;v08324/012453/012534 v08879/034251/053124 v09937/134250/503124 v10\
    169/134250/503124;v17695/0124536/0125346 v17818/0342516/0531246 v19132/0341625/0351264 v19649/\
    0341625/0351264 v19090/0342516/0531246 v19597/0342516/0531246 v21119/1352604/5031624 v21152/13\
    52604/5031624 v32071/2016354/1204653 v32107/2561304/5304612 v32601/2560413/3506412 v32667/2560\
    413/3506412 v32238/2561304/5304612 v32304/2561304/5304612 v33406/2561403/5306412 v33484/256140\
    3/5306412;v05445/031254/023154 v06286/043152/035214 v09569/043251/053214 v09722/235140/530142"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01432 v02262;v07081 v08655 v09790 v09964;v02753 v03078;v08273 v08760 v1\
    0331 v10611;v02753 v02984;v08273 v08711 v10324 v10590;v08295 v08802 v10338 v10618;v02609 v0290\
    5;v08312 v08865 v10345 v10597;v02698 v03002;v08331 v08886 v10352 v10604;v02549 v02759"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v01432/40123/12340 v02262/40312/13420;v07081/201453/120534 v08655/034125\
    /034125 v09790/134025/304125 v09964/235014/340152;v02753/40231/14230 v03078/41320/41320;v08273\
    /012435/012435 v08760/034215/043125 v10331/134025/304125 v10611/235014/340152;v02753/41320/413\
    20 v02984/32410/43102;v08273/034215/043125 v08711/034215/043125 v10324/134025/304125 v10590/23\
    5014/340152;v08295/012435/012435 v08802/034215/043125 v10338/134025/304125 v10618/235014/34015\
    2;v02609/40231/14230 v02905/41320/41320;v08312/012435/012435 v08865/034215/043125 v10345/13402\
    5/304125 v10597/235014/340152;v02698/41320/41320 v03002/41320/41320;v08331/034215/043125 v0888\
    6/034215/043125 v10352/134025/304125 v10604/235014/340152;v02549/12034/20134 v02759/23401/3401\
    2"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v17666 v17785 v19046 v19543 v19046 v19543 v21099 v21123 v23494 v32046 v\
    32144 v32184 v32144 v32184 v33324 v33362;v08273 v08760 v10007 v10202;v17685 v17800 v19111 v196\
    20 v19069 v19568 v21113 v21160 v32061 v32119 v32612 v32678 v32253 v32319 v33428 v33506;v08273 \
    v08711 v09853 v10110;v17685 v17793 v19103 v19611 v19061 v19559 v21105 v21141 v32061 v32095 v32\
    607 v32673 v32215 v32281 v33380 v33458;v17690 v17807 v19118 v19628 v19082 v19583 v21120 v2116\
    4 v32076 v32118 v32610 v32676 v32252 v32318 v33426 v33504;v08312 v08865 v09902 v10135;v17693 v\
    17816 v19135 v19652 v19087 v19594 v21114 v21146 v32067 v32102 v32608 v32674 v32232 v32298 v333\
    99 v33477;v08331 v08886 v09944 v10176;v17696 v17819 v19136 v19653 v19091 v19598 v21121 v21154 \
    v32072 v32108 v32609 v32675 v32239 v32305 v33407 v33485;v05431 v06279 v09562 v09728"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v17666/0123546/0123546 v17785/0341526/0351246 v19046/0341625/0351264 v1\
    9543/0341625/0351264 v19046/0342516/0531246 v19543/0342516/0531246 v21099/1352604/5031624 v211\
    23/2361504/5301642 v23494/2015364/1204635 v32046/2560314/3504612 v32144/2560413/3506412 v32184\
    /2560413/3506412 v32144/2561304/5304612 v32184/2561304/5304612 v33324/2561403/5306412 v33362/2\
    561403/5306412;v08273/012453/012534 v08760/034251/053124 v10007/134250/503124 v10202/134250/50\
    3124;v17685/0124536/0125346 v17800/0342516/0531246 v19111/0341625/0351264 v19620/0341625/03512\
    64 v19069/0342516/0531246 v19568/0342516/0531246 v21113/0342615/0531264 v21160/1352604/503162\
    4 v32061/2016354/1204653 v32119/2561304/5304612 v32612/2560413/3506412 v32678/2560413/3506412 \
    v32253/2561304/5304612 v32319/2561304/5304612 v33428/2561403/5306412 v33506/2561403/5306412;v0\
    8273/034251/053124 v08711/034251/053124 v09853/134250/503124 v10110/134250/503124;v17685/03425\
    16/0531246 v17793/0342516/0531246 v19103/0341625/0351264 v19611/0341625/0351264 v19061/0342516\
    /0531246 v19559/0342516/0531246 v21105/0342615/0531264 v21141/1352604/5031624 v32061/2561304/5\
    304612 v32095/2561304/5304612 v32607/2560413/3506412 v32673/2560413/3506412 v32215/2561304/530\
    4612 v32281/2561304/5304612 v33380/2561403/5306412 v33458/2561403/5306412;v17690/0124635/01253\
    64 v17807/0342615/0531264 v19118/0341625/0351264 v19628/0341625/0351264 v19082/0342516/053124\
    6 v19583/0342516/0531246 v21120/0342615/0531264 v21164/1352604/5031624 v32076/2016453/1206453 \
    v32118/2561403/5306412 v32610/2560413/3506412 v32676/2560413/3506412 v32252/2561304/5304612 v3\
    2318/2561304/5304612 v33426/2561403/5306412 v33504/2561403/5306412;v08312/012453/012534 v08865\
    /034251/053124 v09902/134250/503124 v10135/235140/530142;v17693/0124536/0125346 v17816/0342516\
    /0531246 v19135/0341625/0351264 v19652/0341625/0351264 v19087/0342516/0531246 v19594/0342516/0\
    531246 v21114/1352604/5031624 v21146/2361504/5301642 v32067/2016354/1204653 v32102/2561304/530\
    4612 v32608/2560413/3506412 v32674/2560413/3506412 v32232/2561304/5304612 v32298/2561304/53046\
    12 v33399/2561403/5306412 v33477/2561403/5306412;v08331/034251/053124 v08886/034251/053124 v09\
    944/134250/503124 v10176/134250/503124;v17696/0342516/0531246 v17819/0342516/0531246 v19136/03\
    41625/0351264 v19653/0341625/0351264 v19091/0342516/0531246 v19598/0342516/0531246 v21121/1352\
    604/5031624 v21154/1352604/5031624 v32072/2561304/5304612 v32108/2561304/5304612 v32609/256041\
    3/3506412 v32675/2560413/3506412 v32239/2561304/5304612 v32305/2561304/5304612 v33407/2561403/\
    5306412 v33485/2561403/5306412;v05431/031254/023154 v06279/043152/035214 v09562/043251/053214 \
    v09728/134250/503124"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock052.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v03267 v03513;v08397 v08975 v10661 v10896;v03206 v03452;v08356 v08927 \
    v10633 v10882;v08403 v08981 v10668 v10903;v03202 v03448;v08410 v08994 v10675 v10908;v03251 v03\
    497;v08417 v09001 v10682 v10915;v02733 v03066"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v03267/32401/34102 v03513/32401/34102;v08397/034125/034125 v08975/0341\
    25/034125 v10661/134025/304125 v10896/134025/304125;v03206/23410/43012 v03452/23410/43012;v083\
    56/034215/043125 v08927/034215/043125 v10633/134025/304125 v10882/134025/304125;v08403/034125/\
    034125 v08981/034125/034125 v10668/134025/304125 v10903/134025/304125;v03202/32410/43102 v0344\
    8/32410/43102;v08410/034215/043125 v08994/034215/043125 v10675/134025/304125 v10908/235014/340\
    152;v03251/32410/43102 v03497/32410/43102;v08417/034215/043125 v09001/034215/043125 v10682/134\
    025/304125 v10915/134025/304125;v02733/04213/03241 v03066/14302/30421"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17706 v17832 v19162 v19681 v19162 v19681 v21142 v21265 v32549 v3258\
    4 v32771 v32849 v32771 v32849 v33972 v34023;v08356 v08927 v10451 v10771;v17700 v17825 v19154 v\
    19672 v19145 v19662 v21133 v21260 v32531 v32566 v32751 v32829 v32717 v32795 v33942 v33993;v177\
    07 v17833 v19163 v19682 v19164 v19683 v21143 v21266 v32547 v32582 v32766 v32844 v32769 v32847 \
    v33970 v34021;v08410 v08994 v10507 v10816;v17708 v17835 v19168 v19688 v19165 v19685 v21144 v21\
    267 v32538 v32573 v32757 v32835 v32736 v32814 v33960 v34011;v08417 v09001 v10556 v10849;v1770\
    9 v17836 v19169 v19689 v19166 v19686 v21145 v21268 v32543 v32578 v32762 v32840 v32744 v32822 v\
    33966 v34017;v05583 v06510 v09668 v10249"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17706/0341526/0351246 v17832/0341526/0351246 v19162/0341625/0351264 \
    v19681/0341625/0351264 v19162/0342516/0531246 v19681/0342516/0531246 v21142/0342615/0531264 v2\
    1265/0342615/0531264 v32549/2560314/3504612 v32584/2560314/3504612 v32771/2560413/3506412 v328\
    49/2560413/3506412 v32771/2561304/5304612 v32849/2561304/5304612 v33972/2561403/5306412 v34023\
    /2561403/5306412;v08356/034251/053124 v08927/034251/053124 v10451/134250/503124 v10771/134250/\
    503124;v17700/0342516/0531246 v17825/0342516/0531246 v19154/0341625/0351264 v19672/0341625/035\
    1264 v19145/0342516/0531246 v19662/0342516/0531246 v21133/0342615/0531264 v21260/0342615/05312\
    64 v32531/2561304/5304612 v32566/2561304/5304612 v32751/2560413/3506412 v32829/2560413/350641\
    2 v32717/2561304/5304612 v32795/2561304/5304612 v33942/2561403/5306412 v33993/2561403/5306412;\
    v17707/0341625/0351264 v17833/0341625/0351264 v19163/0341625/0351264 v19682/0341625/0351264 v1\
    9164/0342516/0531246 v19683/0342516/0531246 v21143/0342615/0531264 v21266/0342615/0531264 v325\
    47/2560413/3506412 v32582/2560413/3506412 v32766/2560413/3506412 v32844/2560413/3506412 v32769\
    /2561304/5304612 v32847/2561304/5304612 v33970/2561403/5306412 v34021/2561403/5306412;v08410/0\
    34251/053124 v08994/034251/053124 v10507/134250/503124 v10816/134250/503124;v17708/0342516/053\
    1246 v17835/0342516/0531246 v19168/0341625/0351264 v19688/0341625/0351264 v19165/0342516/05312\
    46 v19685/0342516/0531246 v21144/0342615/0531264 v21267/1352604/5031624 v32538/2561304/530461\
    2 v32573/2561304/5304612 v32757/2560413/3506412 v32835/2560413/3506412 v32736/2561304/5304612 \
    v32814/2561304/5304612 v33960/2561403/5306412 v34011/2561403/5306412;v08417/034251/053124 v090\
    01/034251/053124 v10556/134250/503124 v10849/134250/503124;v17709/0342516/0531246 v17836/03425\
    16/0531246 v19169/0341625/0351264 v19689/0341625/0351264 v19166/0342516/0531246 v19686/0342516\
    /0531246 v21145/0342615/0531264 v21268/0342615/0531264 v32543/2561304/5304612 v32578/2561304/5\
    304612 v32762/2560413/3506412 v32840/2560413/3506412 v32744/2561304/5304612 v32822/2561304/530\
    4612 v33966/2561403/5306412 v34017/2561403/5306412;v05583/042153/032514 v06510/043152/035214 v\
    09668/043251/053214 v10249/043251/053214"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v03156 v03402;v08349 v08920 v10444 v10764;v08363 v08934 v10458 v1077\
    8;v03168 v03414;v08384 v08962 v10465 v10785;v03185 v03431;v08391 v08969 v10472 v10792;v02602 v\
    02893"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v03156/23401/34012 v03402/23401/34012;v08349/034125/034125 v08920/03\
    4125/034125 v10444/134025/304125 v10764/134025/304125;v08363/034125/034125 v08934/034125/03412\
    5 v10458/134025/304125 v10778/134025/304125;v03168/32410/43102 v03414/32410/43102;v08384/03412\
    5/034125 v08962/034125/034125 v10465/134025/304125 v10785/134025/304125;v03185/23401/34012 v03\
    431/23401/34012;v08391/034125/034125 v08969/034125/034125 v10472/134025/304125 v10792/134025/3\
    04125;v02602/04213/03241 v02893/14302/30421"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v17699 v17824 v19144 v19661 v19144 v19661 v21132 v21259 v32527 v325\
    62 v32712 v32790 v32712 v32790 v33936 v33987;v17701 v17826 v19146 v19663 v19156 v19674 v21135 \
    v21262 v32530 v32565 v32715 v32793 v32750 v32828 v33941 v33992;v08384 v08962 v10500 v10809;v17\
    704 v17830 v19151 v19669 v19157 v19676 v21139 v21263 v32528 v32563 v32713 v32791 v32731 v3280\
    9 v33938 v33989;v08391 v08969 v10549 v10842;v17705 v17831 v19152 v19670 v19158 v19677 v21140 v\
    21264 v32529 v32564 v32714 v32792 v32739 v32817 v33939 v33990;v05506 v06419 v09632 v10234"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v17699/0341526/0351246 v17824/0341526/0351246 v19144/0341625/0\
      351264 v19661/0341625/0351264 v19144/0342516/0531246 v19661/0342516/0531246 v21132/03426\
      15/0531264 v21259/0342615/0531264 v32527/2560314/3504612 v32562/2560314/3504612 v32712/2\
      560413/3506412 v32790/2560413/3506412 v32712/2561304/5304612 v32790/2561304/5304612 v339\
      36/2561403/5306412 v33987/2561403/5306412;v17701/0341625/0351264 v17826/0341625/0351264 \
      v19146/0341625/0351264 v19663/0341625/0351264 v19156/0342516/0531246 v19674/0342516/0531\
      246 v21135/0341526/0351246 v21262/0341526/0351246 v32530/2560413/3506412 v32565/2560413/\
      3506412 v32715/2560413/3506412 v32793/2560413/3506412 v32750/2561304/5304612 v32828/2561\
      304/5304612 v33941/2560314/3504612 v33992/2560314/3504612;v08384/034152/035124 v08962/03\
      4152/035124 v10500/134250/503124 v10809/235140/530142;v17704/0341526/0351246 v17830/0341\
      526/0351246 v19151/0341625/0351264 v19669/0341625/0351264 v19157/0342516/0531246 v19676/\
      0342516/0531246 v21139/0341526/0351246 v21263/0341526/0351246 v32528/2560314/3504612 v32\
      563/2560314/3504612 v32713/2560413/3506412 v32791/2560413/3506412 v32731/2561304/530461\
      2 v32809/2561304/5304612 v33938/2560314/3504612 v33989/2560314/3504612;v08391/034152/035\
      124 v08969/034152/035124 v10549/134250/503124 v10842/134250/503124;v17705/0341526/035124\
      6 v17831/0341526/0351246 v19152/0341625/0351264 v19670/0341625/0351264 v19158/0342516/05\
      31246 v19677/0342516/0531246 v21140/0341526/0351246 v21264/0341526/0351246 v32529/256031\
      4/3504612 v32564/2560314/3504612 v32714/2560413/3506412 v32792/2560413/3506412 v32739/25\
      61304/5304612 v32817/2561304/5304612 v33939/2560314/3504612 v33990/2560314/3504612;v0550\
      6/042153/032514 v06419/043152/035214 v09632/053142/035241 v10234/053142/035241"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v17711 v17838 v19171 v19691 v19171 v19691 v21148 v21271 v32546 v32\
    581 v32765 v32843 v32765 v32843 v33969 v34020;v08430 v09020 v10514 v10823;v17712 v17840 v1918\
    1 v19703 v19172 v19693 v21152 v21269 v32537 v32572 v32756 v32834 v32734 v32812 v33959 v34010;v\
    08437 v09027 v10563 v10856;v17713 v17841 v19182 v19704 v19173 v19694 v21153 v21273 v32542 v325\
    77 v32761 v32839 v32742 v32820 v33965 v34016;v05590 v06517 v09674 v10255"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v17711/0341526/0351246 v17838/0341526/0351246 v19171/0341625/03512\
    64 v19691/0341625/0351264 v19171/0342516/0531246 v19691/0342516/0531246 v21148/0342615/053126\
    4 v21271/0342615/0531264 v32546/2560314/3504612 v32581/2560314/3504612 v32765/2560413/3506412 \
    v32843/2560413/3506412 v32765/2561304/5304612 v32843/2561304/5304612 v33969/2561403/5306412 v3\
    4020/2561403/5306412;v08430/034251/053124 v09020/034251/053124 v10514/134250/503124 v10823/134\
    250/503124;v17712/0342516/0531246 v17840/0342516/0531246 v19181/0341625/0351264 v19703/0341625\
    /0351264 v19172/0342516/0531246 v19693/0342516/0531246 v21152/0341526/0351246 v21269/1352604/5\
    031624 v32537/2561304/5304612 v32572/2561304/5304612 v32756/2560413/3506412 v32834/2560413/350\
    6412 v32734/2561304/5304612 v32812/2561304/5304612 v33959/2561403/5306412 v34010/2561403/53064\
    12;v08437/034251/053124 v09027/034251/053124 v10563/134250/503124 v10856/134250/503124;v17713/\
    0342516/0531246 v17841/0342516/0531246 v19182/0341625/0351264 v19704/0341625/0351264 v19173/03\
    42516/0531246 v19694/0342516/0531246 v21153/0341526/0351246 v21273/1352604/5031624 v32542/2561\
    304/5304612 v32577/2561304/5304612 v32761/2560413/3506412 v32839/2560413/3506412 v32742/256130\
    4/5304612 v32820/2561304/5304612 v33965/2561403/5306412 v34016/2561403/5306412;v05590/042153/0\
    32514 v06517/043152/035214 v09674/053142/035241 v10255/053142/035241"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03152 v03398;v08457 v09067 v10521 v10815;v03181 v03427;v08464 v0\
    9074 v10528 v10822;v02746 v03008"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03152/32401/34102 v03398/32401/34102;v08457/034125/034125 v\
      09067/034125/034125 v10521/134025/304125 v10815/235014/340152;v03181/32401/34102 v03427/\
      32401/34102;v08464/034125/034125 v09074/034125/034125 v10528/134025/304125 v10822/235014\
      /340152;v02746/14302/30421 v03008/23401/34012"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17716 v17847 v19186 v19714 v19186 v19714 v21158 v21267 v32535 v\
    32570 v32732 v32810 v32732 v32810 v33956 v34007;v08464 v09074 v10570 v10863;v17717 v17848 v191\
    87 v19715 v19190 v19718 v21159 v21269 v32536 v32571 v32733 v32811 v32740 v32818 v33957 v34008;\
    v05604 v06538 v09701 v10273"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17716/0341526/0351246 v17847/0341526/0351246 v19186/0341625/035\
    1264 v19714/0341625/0351264 v19186/0342516/0531246 v19714/0342516/0531246 v21158/0342615/05312\
    64 v21267/2361504/5301642 v32535/2560314/3504612 v32570/2560314/3504612 v32732/2560413/350641\
    2 v32810/2560413/3506412 v32732/2561304/5304612 v32810/2561304/5304612 v33956/2561403/5306412 \
    v34007/2561403/5306412;v08464/034152/035124 v09074/034152/035124 v10570/134250/503124 v10863/1\
    34250/503124;v17717/0341526/0351246 v17848/0341526/0351246 v19187/0341625/0351264 v19715/03416\
    25/0351264 v19190/0342516/0531246 v19718/0342516/0531246 v21159/0341526/0351246 v21269/2360415\
    /3501462 v32536/2560314/3504612 v32571/2560314/3504612 v32733/2560413/3506412 v32811/2560413/3\
    506412 v32740/2561304/5304612 v32818/2561304/5304612 v33957/2560314/3504612 v34008/2560314/350\
    4612;v05604/042153/032514 v06538/043152/035214 v09701/043251/053214 v10273/245031/350412"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03239 v03485;v08477 v09087 v10577 v10870;v02686 v02990"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03239/32401/34102 v03485/32401/34102;v08477/034125/034125 v090\
    87/034125/034125 v10577/134025/304125 v10870/134025/304125;v02686/14302/30421 v02990/14302/304\
    21"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block052.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17719 v17850 v19191 v19719 v19191 v19719 v21163 v21274 v3254\
    1 v32576 v32741 v32819 v32741 v32819 v33963 v34014;v05597 v06531 v09694 v10265"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17719/0341526/0351246 v17850/0341526/0351246 v19191/0341625/0\
    351264 v19719/0341625/0351264 v19191/0342516/0531246 v19719/0342516/0531246 v21163/0342615/053\
    1264 v21274/1352604/5031624 v32541/2560314/3504612 v32576/2560314/3504612 v32741/2560413/35064\
    12 v32819/2560413/3506412 v32741/2561304/5304612 v32819/2561304/5304612 v33963/2561403/530641\
    2 v34014/2561403/5306412;v05597/042153/032514 v06531/043152/035214 v09694/043251/053214 v10265\
    /154032/305421"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01374 v02151"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01374/04123/02341 v02151/04312/03421"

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

end EN.Certificate.ReplayGluingRows.Block052.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block052 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block052



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block052.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block052.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block052.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block052.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block052.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block052.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block052.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block052.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block052
end
end
