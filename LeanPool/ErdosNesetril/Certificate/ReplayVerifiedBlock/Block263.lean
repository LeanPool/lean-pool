/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block232.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block263.Rows008From000.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block183.Rows024From000.Targets
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block140.Rows000From000.Targets
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block241Matrix

/-! Check gluing witnesses and assemble the verified table for block 263. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock263.B0001 -/
section
/- ENReplay.Batches.GluingBlock263.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v08344 v08915;v09520 v09645;v09527 v09659;v09513 v09638;v09527 v09652;v10359 v1064\
    2;v10288 v10495;v10319 v10586;v10366 v10649;v10319 v10544;v09631 v10233;v09652 v10240;v09624 v\
    10226;v09619 v10221;v09659 v10240;v10628 v10877;v10495 v10806;v10544 v10837;v10635 v10884;v104\
    39 v10759;v10586 v10837"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v08344/340512/245013 v08915/340512/245013;v09520/530412/245130 v09645/541302/42531\
    0;v09527/530412/245130 v09659/541302/425310;v09513/530412/245130 v09638/541302/425310;v09527/5\
    41302/425310 v09652/541302/425310;v10359/341520/524013 v10642/352410/542031;v10288/341520/5240\
    13 v10495/352410/542031;v10319/341520/524013 v10586/352410/542031;v10366/341520/524013 v10649/\
    352410/542031;v10319/352410/542031 v10544/352410/542031;v09631/530412/245130 v10233/530412/245\
    130;v09652/530412/245130 v10240/530412/245130;v09624/530412/245130 v10226/530412/245130;v09619\
    /530412/245130 v10221/530412/245130;v09659/530412/245130 v10240/541302/425310;v10628/341520/52\
    4013 v10877/341520/524013;v10495/341520/524013 v10806/341520/524013;v10544/341520/524013 v1083\
    7/341520/524013;v10635/341520/524013 v10884/341520/524013;v10439/341520/524013 v10759/341520/5\
    24013;v10586/341520/524013 v10837/352410/542031"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Slice0 : ∀ j : Fin (indexSliceWidth 21 (0 : Fin ((21 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 33) 12 (indexFromSlice (0 : Fin ((21 + 15) / 16)) j)) := by
  decide +kernel

theorem Row012From000Slice1 : ∀ j : Fin (indexSliceWidth 21 (1 : Fin ((21 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 33) 12 (indexFromSlice (1 : Fin ((21 + 15) / 16)) j)) := by
  decide +kernel

theorem Row012From000Tail : ∀ j : Fin 21, Row012From000Claim (indexAfter (n := 33) 12 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row012From000Slice0
  · exact Row012From000Slice1

theorem Row012From000Check : ∀ j : Fin 33, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 33) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v07091 v08570;v07084 v08589;v07031 v08544;v07064 v08582;v09792 v10044;v09785 v099\
    39;v09774 v09974;v09785 v10037;v09754 v09897;v08274 v08761;v08284 v08782;v08239 v08719;v08239 \
    v08670;v08279 v08775;v10009 v10204;v09960 v10171;v09925 v10157;v09988 v10185;v09834 v10091;v09\
    883 v10131"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v07091/312045/312045 v08570/540312/245310;v07084/312054/312054 v08589/540321/2543\
    10;v07031/312045/312045 v08544/540312/245310;v07064/312054/312054 v08582/540321/254310;v09792/\
    541320/524310 v10044/452310/542301;v09785/452310/542301 v09939/452310/542301;v09774/541320/524\
    310 v09974/452310/542301;v09785/214053/310524 v10037/452310/542301;v09754/541320/524310 v09897\
    /452310/542301;v08274/520143/231540 v08761/540321/254310;v08284/540321/254310 v08782/540321/25\
    4310;v08239/520143/231540 v08719/540321/254310;v08239/540321/254310 v08670/540321/254310;v0827\
    9/520143/231540 v08775/540321/254310;v10009/541320/524310 v10204/541320/524310;v09960/541320/5\
    24310 v10171/452310/542301;v09925/541320/524310 v10157/541320/524310;v09988/541320/524310 v101\
    85/541320/524310;v09834/541320/524310 v10091/541320/524310;v09883/541320/524310 v10131/541320/\
    524310"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1 = true

theorem Row013From000Slice0 : ∀ j : Fin (indexSliceWidth 20 (0 : Fin ((20 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 33) 13 (indexFromSlice (0 : Fin ((20 + 15) / 16)) j)) := by
  decide +kernel

theorem Row013From000Slice1 : ∀ j : Fin (indexSliceWidth 20 (1 : Fin ((20 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 33) 13 (indexFromSlice (1 : Fin ((20 + 15) / 16)) j)) := by
  decide +kernel

theorem Row013From000Tail : ∀ j : Fin 20, Row013From000Claim (indexAfter (n := 33) 13 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row013From000Slice0
  · exact Row013From000Slice1

theorem Row013From000Check : ∀ j : Fin 33, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 33) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v07078 v08650;v07024 v08563;v07057 v08636;v09796 v10023;v09774 v09925;v09785 v09\
    960;v09774 v10016;v09754 v09883;v08291 v08796;v08325 v08880;v08267 v08754;v08267 v08705;v0830\
    8 v08859;v10023 v10211;v09974 v10157;v09939 v10171;v10002 v10197;v09848 v10105;v09897 v10131"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v07078/312045/312045 v08650/540312/245310;v07024/312045/312045 v08563/540312/245\
    310;v07057/312054/312054 v08636/540321/254310;v09796/541320/524310 v10023/452310/542301;v09774\
    /452310/542301 v09925/452310/542301;v09785/541320/524310 v09960/452310/542301;v09774/214053/31\
    0524 v10016/452310/542301;v09754/452310/542301 v09883/452310/542301;v08291/520143/231540 v0879\
    6/540321/254310;v08325/540321/254310 v08880/540321/254310;v08267/520143/231540 v08754/540321/2\
    54310;v08267/540321/254310 v08705/540321/254310;v08308/520143/231540 v08859/540321/254310;v100\
    23/541320/524310 v10211/541320/524310;v09974/541320/524310 v10157/452310/542301;v09939/541320/\
    524310 v10171/541320/524310;v10002/541320/524310 v10197/541320/524310;v09848/541320/524310 v10\
    105/541320/524310;v09897/541320/524310 v10131/452310/542301"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1 = true

theorem Row014From000Slice0 : ∀ j : Fin (indexSliceWidth 19 (0 : Fin ((19 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 33) 14 (indexFromSlice (0 : Fin ((19 + 15) / 16)) j)) := by
  decide +kernel

theorem Row014From000Slice1 : ∀ j : Fin (indexSliceWidth 19 (1 : Fin ((19 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 33) 14 (indexFromSlice (1 : Fin ((19 + 15) / 16)) j)) := by
  decide +kernel

theorem Row014From000Tail : ∀ j : Fin 19, Row014From000Claim (indexAfter (n := 33) 14 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row014From000Slice0
  · exact Row014From000Slice1

theorem Row014From000Check : ∀ j : Fin 33, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 33) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v07011 v08538;v07017 v08556;v09785 v10037;v09781 v09932;v09770 v09967;v09758 v1\
    0030;v09747 v09890;v08239 v08719;v08260 v08740;v08227 v08712;v08234 v08663;v08246 v08733;v0998\
    8 v10185;v09953 v10164;v09918 v10150;v09981 v10178;v09827 v10084;v09876 v10124"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v07011/312045/312045 v08538/540312/245310;v07017/312054/312054 v08556/540321/25\
    4310;v09785/214053/310524 v10037/452310/542301;v09781/452310/542301 v09932/452310/542301;v0977\
    0/541320/524310 v09967/452310/542301;v09758/214053/310524 v10030/452310/542301;v09747/214053/3\
    10524 v09890/452310/542301;v08239/520143/231540 v08719/540321/254310;v08260/520143/231540 v087\
    40/540321/254310;v08227/520143/231540 v08712/540321/254310;v08234/520143/231540 v08663/540321/\
    254310;v08246/520143/231540 v08733/540321/254310;v09988/541320/524310 v10185/541320/524310;v09\
    953/541320/524310 v10164/452310/542301;v09918/541320/524310 v10150/541320/524310;v09981/541320\
    /524310 v10178/541320/524310;v09827/541320/524310 v10084/541320/524310;v09876/541320/524310 v1\
    0124/541320/524310"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1 = true

theorem Row015From000Slice0 : ∀ j : Fin (indexSliceWidth 18 (0 : Fin ((18 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 33) 15 (indexFromSlice (0 : Fin ((18 + 15) / 16)) j)) := by
  decide +kernel

theorem Row015From000Slice1 : ∀ j : Fin (indexSliceWidth 18 (1 : Fin ((18 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 33) 15 (indexFromSlice (1 : Fin ((18 + 15) / 16)) j)) := by
  decide +kernel

theorem Row015From000Tail : ∀ j : Fin 18, Row015From000Claim (indexAfter (n := 33) 15 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row015From000Slice0
  · exact Row015From000Slice1

theorem Row015From000Check : ∀ j : Fin 33, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 33) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v07044 v08630;v09774 v10002;v09770 v09918;v09781 v09953;v09765 v09995;v09747 v\
    09876;v08284 v08789;v08320 v08873;v08253 v08747;v08260 v08698;v08301 v08852;v10016 v10197;v099\
    67 v10150;v09932 v10164;v09995 v10192;v09841 v10098;v09890 v10124"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v07044/312045/312045 v08630/540312/245310;v09774/125043/301542 v10002/452310/5\
    42301;v09770/452310/542301 v09918/452310/542301;v09781/541320/524310 v09953/452310/542301;v097\
    65/214053/310524 v09995/452310/542301;v09747/125043/301542 v09876/452310/542301;v08284/520143/\
    231540 v08789/540321/254310;v08320/520143/231540 v08873/540321/254310;v08253/520143/231540 v08\
    747/540321/254310;v08260/540321/254310 v08698/540321/254310;v08301/520143/231540 v08852/540321\
    /254310;v10016/541320/524310 v10197/452310/542301;v09967/541320/524310 v10150/452310/542301;v0\
    9932/541320/524310 v10164/541320/524310;v09995/541320/524310 v10192/541320/524310;v09841/54132\
    0/524310 v10098/541320/524310;v09890/541320/524310 v10124/452310/542301"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1 = true

theorem Row016From000Slice0 : ∀ j : Fin (indexSliceWidth 17 (0 : Fin ((17 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 33) 16 (indexFromSlice (0 : Fin ((17 + 15) / 16)) j)) := by
  decide +kernel

theorem Row016From000Slice1 : ∀ j : Fin (indexSliceWidth 17 (1 : Fin ((17 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 33) 16 (indexFromSlice (1 : Fin ((17 + 15) / 16)) j)) := by
  decide +kernel

theorem Row016From000Tail : ∀ j : Fin 17, Row016From000Claim (indexAfter (n := 33) 16 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row016From000Slice0
  · exact Row016From000Slice1

theorem Row016From000Check : ∀ j : Fin 33, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 33) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v10956 v11065;v10939 v11033;v10967 v11058;v10962 v11071;v10949 v11040;v10399 \
    v10719;v10406 v10698;v10380 v10712;v10366 v10649;v10392 v10677;v11243 v11468;v11156 v11381;v11\
    189 v11414;v11250 v11475;v11108 v11333;v11163 v11388"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v10956/025134/031452 v11065/352401/452031;v10939/025143/031542 v11033/352410/\
    542031;v10967/025143/031542 v11058/352410/542031;v10962/025134/031452 v11071/352401/452031;v10\
    949/125043/301542 v11040/452310/542301;v10399/541302/425310 v10719/452301/452301;v10406/541302\
    /425310 v10698/452301/452301;v10380/541302/425310 v10712/452301/452301;v10366/541302/425310 v1\
    0649/452301/452301;v10392/452301/452301 v10677/452301/452301;v11243/352410/542031 v11468/35241\
    0/542031;v11156/352410/542031 v11381/352410/542031;v11189/352410/542031 v11414/352410/542031;v\
    11250/352410/542031 v11475/352410/542031;v11108/352410/542031 v11333/352410/542031;v11163/4523\
    10/542301 v11388/452310/542301"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1 = true

theorem Row017From000Tail : ∀ j : Fin 16, Row017From000Claim (indexAfter (n := 33) 17 j) := by
  decide +kernel

theorem Row017From000Check : ∀ j : Fin 33, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 33) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v10933 v11015;v10949 v11026;v10949 v11040;v10946 v11021;v10347 v10572;v1033\
    3 v10558;v10340 v10565;v10319 v10544;v10326 v10551;v11216 v11441;v11135 v11360;v11176 v11401;v\
    11223 v11448;v11095 v11320;v11142 v11367"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v10933/025134/031452 v11015/352401/452031;v10949/352401/452031 v11026/352401\
    /452031;v10949/025134/031452 v11040/352401/452031;v10946/025134/031452 v11021/352401/452031;v1\
    0347/452301/452301 v10572/452301/452301;v10333/452301/452301 v10558/452301/452301;v10340/45230\
    1/452301 v10565/452301/452301;v10319/452301/452301 v10544/452301/452301;v10326/452301/452301 v\
    10551/452301/452301;v11216/352410/542031 v11441/352410/542031;v11135/352410/542031 v11360/3524\
    10/542031;v11176/352410/542031 v11401/352410/542031;v11223/352410/542031 v11448/352410/542031;\
    v11095/352410/542031 v11320/352410/542031;v11142/452310/542301 v11367/452310/542301"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1 = true

theorem Row018From000Tail : ∀ j : Fin 15, Row018From000Claim (indexAfter (n := 33) 18 j) := by
  decide +kernel

theorem Row018From000Check : ∀ j : Fin 33, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 33) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v10962 v11053;v10967 v11058;v10949 v11026;v10333 v10614;v10347 v10600;v1032\
    6 v10607;v10319 v10586;v10340 v10593;v11236 v11461;v11149 v11374;v11183 v11408;v11236 v11461;v\
    11102 v11327;v11149 v11374"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v10962/352401/452031 v11053/352401/452031;v10967/125034/301452 v11058/\
      452301/452301;v10949/452310/542301 v11026/452310/542301;v10333/541302/425310 v10614/4523\
      01/452301;v10347/541302/425310 v10600/452301/452301;v10326/541302/425310 v10607/452301/4\
      52301;v10319/541302/425310 v10586/452301/452301;v10340/541302/425310 v10593/452301/45230\
      1;v11236/352410/542031 v11461/352410/542031;v11149/352410/542031 v11374/352410/542031;v1\
      1183/352410/542031 v11408/352410/542031;v11236/452310/542301 v11461/452310/542301;v11102\
      /352410/542031 v11327/352410/542031;v11149/452310/542301 v11374/452310/542301"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1 = true

theorem Row019From000Tail : ∀ j : Fin 14, Row019From000Claim (indexAfter (n := 33) 19 j) := by
  decide +kernel

theorem Row019From000Check : ∀ j : Fin 33, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 33) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v10956 v11065;v10939 v11033;v10380 v10712;v10392 v10691;v10373 v10705;v103\
    59 v10642;v10387 v10670;v11250 v11475;v11163 v11388;v11189 v11414;v11243 v11468;v11108 v11333;\
    v11156 v11381"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v10956/125034/301452 v11065/452301/452301;v10939/125043/301542 v11033/4523\
    10/542301;v10380/541302/425310 v10712/452301/452301;v10392/541302/425310 v10691/452301/452301;\
    v10373/541302/425310 v10705/452301/452301;v10359/541302/425310 v10642/452301/452301;v10387/541\
    302/425310 v10670/452301/452301;v11250/352410/542031 v11475/352410/542031;v11163/352410/54203\
    1 v11388/352410/542031;v11189/452310/542301 v11414/452310/542301;v11243/452310/542301 v11468/4\
    52310/542301;v11108/452310/542301 v11333/452310/542301;v11156/452310/542301 v11381/452310/5423\
    01"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1 = true

theorem Row020From000Tail : ∀ j : Fin 13, Row020From000Claim (indexAfter (n := 33) 20 j) := by
  decide +kernel

theorem Row020From000Check : ∀ j : Fin 33, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 33) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v10933 v11015;v10300 v10523;v10300 v10509;v10293 v10516;v10288 v10495;v10\
    293 v10502;v11223 v11448;v11142 v11367;v11176 v11401;v11216 v11441;v11095 v11320;v11135 v11360"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v10933/125034/301452 v11015/452301/452301;v10300/541302/425310 v1052\
      3/452301/452301;v10300/452301/452301 v10509/452301/452301;v10293/541302/425310 v10516/45\
      2301/452301;v10288/541302/425310 v10495/452301/452301;v10293/452301/452301 v10502/452301\
      /452301;v11223/452310/542301 v11448/452310/542301;v11142/352410/542031 v11367/352410/542\
      031;v11176/452310/542301 v11401/452310/542301;v11216/452310/542301 v11441/452310/542301;\
      v11095/452310/542301 v11320/452310/542301;v11135/452310/542301 v11360/452310/542301"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1 = true

theorem Row021From000Tail : ∀ j : Fin 12, Row021From000Claim (indexAfter (n := 33) 21 j) := by
  decide +kernel

theorem Row021From000Check : ∀ j : Fin 33, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 33) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v08418 v09002;v08431 v09021;v08398 v08976;v08357 v08928;v08424 v09014;v1\
    0684 v10917;v10600 v10865;v10558 v10851;v10663 v10898;v10453 v10773;v10509 v10818"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v08418/540312/245310 v09002/540312/245310;v08431/540321/254310 v09021/54\
    0321/254310;v08398/540312/245310 v08976/540312/245310;v08357/540321/254310 v08928/540321/25431\
    0;v08424/540321/254310 v09014/540321/254310;v10684/541320/524310 v10917/541320/524310;v10600/5\
    41320/524310 v10865/452310/542301;v10558/541320/524310 v10851/541320/524310;v10663/541320/5243\
    10 v10898/541320/524310;v10453/541320/524310 v10773/541320/524310;v10509/541320/524310 v10818/\
    541320/524310"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1 = true

theorem Row022From000Tail : ∀ j : Fin 11, Row022From000Claim (indexAfter (n := 33) 22 j) := by
  decide +kernel

theorem Row022From000Check : ∀ j : Fin 33, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 33) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v08472 v09082;v08411 v08995;v08385 v08963;v08458 v09068;v10698 v10924;v\
    10614 v10851;v10572 v10865;v10677 v10910;v10467 v10787;v10523 v10818"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v08472/540312/245310 v09082/540312/245310;v08411/540312/245310 v08995/5\
    40312/245310;v08385/540321/254310 v08963/540321/254310;v08458/540321/254310 v09068/540321/2543\
    10;v10698/541320/524310 v10924/541320/524310;v10614/541320/524310 v10851/452310/542301;v10572/\
    541320/524310 v10865/541320/524310;v10677/541320/524310 v10910/541320/524310;v10467/541320/524\
    310 v10787/541320/524310;v10523/541320/524310 v10818/452310/542301"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1 = true

theorem Row023From000Tail : ∀ j : Fin 10, Row023From000Claim (indexAfter (n := 33) 23 j) := by
  decide +kernel

theorem Row023From000Check : ∀ j : Fin 33, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 33) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock263.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08392 v08970;v08350 v08921;v08404 v08988;v10663 v10898;v10593 v10858;\
    v10551 v10844;v10656 v10891;v10446 v10766;v10502 v10811"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08392/540312/245310 v08970/540312/245310;v08350/540321/254310 v08921/\
    540321/254310;v08404/540321/254310 v08988/540321/254310;v10663/541320/524310 v10898/541320/524\
    310;v10593/541320/524310 v10858/452310/542301;v10551/541320/524310 v10844/541320/524310;v10656\
    /541320/524310 v10891/541320/524310;v10446/541320/524310 v10766/541320/524310;v10502/541320/52\
    4310 v10811/541320/524310"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1 = true

theorem Row024From000Tail : ∀ j : Fin 9, Row024From000Claim (indexAfter (n := 33) 24 j) := by
  decide +kernel

theorem Row024From000Check : ∀ j : Fin 33, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 33) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08344 v08915;v08378 v08956;v10635 v10884;v10586 v10837;v10544 v\
      10837;v10628 v10877;v10439 v10759;v10495 v10806"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08344/540312/245310 v08915/540312/245310;v08378/540312/245310 v08956\
    /540312/245310;v10635/541320/524310 v10884/541320/524310;v10586/541320/524310 v10837/452310/54\
    2301;v10544/541320/524310 v10837/541320/524310;v10628/541320/524310 v10877/541320/524310;v1043\
    9/541320/524310 v10759/541320/524310;v10495/541320/524310 v10806/541320/524310"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1 = true

theorem Row025From000Tail : ∀ j : Fin 8, Row025From000Claim (indexAfter (n := 33) 25 j) := by
  decide +kernel

theorem Row025From000Check : ∀ j : Fin 33, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 33) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08452 v09062;v10691 v10910;v10607 v10844;v10565 v10858;v10670 v1090\
    5;v10460 v10780;v10516 v10811"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08452/540312/245310 v09062/540312/245310;v10691/541320/524310 v1091\
    0/452310/542301;v10607/541320/524310 v10844/452310/542301;v10565/541320/524310 v10858/541320/5\
    24310;v10670/541320/524310 v10905/541320/524310;v10460/541320/524310 v10780/541320/524310;v105\
    16/541320/524310 v10811/452310/542301"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1 = true

theorem Row026From000Tail : ∀ j : Fin 7, Row026From000Claim (indexAfter (n := 33) 26 j) := by
  decide +kernel

theorem Row026From000Check : ∀ j : Fin 33, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 33) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11588 v11743;v11601 v11756;v11518 v116\
    73;v11570 v11725"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/352401/452031 v11750/352401/452031;v11563/352410/542031 v117\
    18/352410/542031;v11588/352410/542031 v11743/352410/542031;v11601/352401/452031 v11756/352401/\
    452031;v11518/352410/542031 v11673/352410/542031;v11570/452310/542301 v11725/452310/542301"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1 = true

theorem Row027From000Tail : ∀ j : Fin 6, Row027From000Claim (indexAfter (n := 33) 27 j) := by
  decide +kernel

theorem Row027From000Check : ∀ j : Fin 33, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 33) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11556 v11711;v11570 v11725;v11505 v11660;v11551 v11\
    706"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/352401/452031 v11700/352401/452031;v11556/352401/452031 v11\
    711/352401/452031;v11570/352401/452031 v11725/352401/452031;v11505/352410/542031 v11660/352410\
    /542031;v11551/352401/452031 v11706/352401/452031"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1 = true

theorem Row028From000Tail : ∀ j : Fin 5, Row028From000Claim (indexAfter (n := 33) 28 j) := by
  decide +kernel

theorem Row028From000Check : ∀ j : Fin 33, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 33) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738;v11588 v11743;v11512 v11667;v11556 v11711"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/352401/452031 v11738/352401/452031;v11588/452301/452301 v1\
    1743/452301/452301;v11512/352410/542031 v11667/352410/542031;v11556/452310/542301 v11711/45231\
    0/542301"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1 = true

theorem Row029From000Tail : ∀ j : Fin 4, Row029From000Claim (indexAfter (n := 33) 29 j) := by
  decide +kernel

theorem Row029From000Check : ∀ j : Fin 33, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 33) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11518 v11673;v11563 v11718"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/452301/452301 v11750/452301/452301;v11518/452310/542301 v\
    11673/452310/542301;v11563/452310/542301 v11718/452310/542301"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1 = true

theorem Row030From000Tail : ∀ j : Fin 3, Row030From000Claim (indexAfter (n := 33) 30 j) := by
  decide +kernel

theorem Row030From000Check : ∀ j : Fin 33, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 33) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655;v11505 v11660"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/352401/452031 v11655/352401/452031;v11505/452301/452301 \
    v11660/452301/452301"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1 = true

theorem Row031From000Tail : ∀ j : Fin 2, Row031From000Claim (indexAfter (n := 33) 31 j) := by
  decide +kernel

theorem Row031From000Check : ∀ j : Fin 33, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 33) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/452301/452301 v11700/452301/452301"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1 = true

theorem Row032From000Tail : ∀ j : Fin 1, Row032From000Claim (indexAfter (n := 33) 32 j) := by
  decide +kernel

theorem Row032From000Check : ∀ j : Fin 33, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 33) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows032From000
end
end
end
end

/- ENReplay.Batches.GluingBlock263.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v07011 v08538;v07017 v08556;v07024 v08563;v07031 v08544;v05409 v06256;v05435 v06291;v05421 v06\
    263;v05416 v06214;v08227 v08712;v08246 v08733;v08260 v08740;v08239 v08719;v08234 v08663;v0949\
    2 v09600;v09501 v09586;v09496 v09607;v09504 v09560;v09758 v10030;v09747 v09890;v09770 v09967;v\
    09785 v10037;v09781 v09932;v09534 v09706;v09548 v09678;v09541 v09713;v09513 v09638;v09553 v096\
    92;v09981 v10178;v09876 v10124;v09918 v10150;v09988 v10185;v09827 v10084;v09953 v10164"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v07011/012345/012345 v08538/340512/245013;v07017/012354/012354 v08556/340521/254013;v07024/012\
    354/012354 v08563/340521/254013;v07031/012345/012345 v08544/340512/245013;v05409/310524/21405\
    3 v06256/430512/245103;v05435/310524/214053 v06291/430512/245103;v05421/310524/214053 v06263/4\
    30512/245103;v05416/420513/241503 v06214/430512/245103;v08227/120543/201543 v08712/340521/2540\
    13;v08246/120543/201543 v08733/340521/254013;v08260/120543/201543 v08740/340521/254013;v08239/\
    120543/201543 v08719/340521/254013;v08234/120543/201543 v08663/340521/254013;v09492/014253/013\
    524 v09600/352410/542031;v09501/103254/103254 v09586/352410/542031;v09496/530412/245130 v09607\
    /452301/452301;v09504/125034/301452 v09560/352410/542031;v09758/014253/013524 v10030/352410/54\
    2031;v09747/014253/013524 v09890/352410/542031;v09770/341520/524013 v09967/352410/542031;v0978\
    5/014253/013524 v10037/352410/542031;v09781/352410/542031 v09932/352410/542031;v09534/430521/2\
    54103 v09706/341520/524013;v09548/430521/254103 v09678/341520/524013;v09541/430521/254103 v097\
    13/341520/524013;v09513/430521/254103 v09638/341520/524013;v09553/430521/254103 v09692/352410/\
    542031;v09981/341520/524013 v10178/341520/524013;v09876/341520/524013 v10124/341520/524013;v09\
    918/341520/524013 v10150/341520/524013;v09988/341520/524013 v10185/341520/524013;v09827/341520\
    /524013 v10084/341520/524013;v09953/341520/524013 v10164/352410/542031"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true

theorem Row000From000Slice0 : ∀ j : Fin (indexSliceWidth 33 (0 : Fin ((33 + 15) / 16))),
    Row000From000Claim (indexFromSlice (0 : Fin ((33 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Slice1 : ∀ j : Fin (indexSliceWidth 33 (1 : Fin ((33 + 15) / 16))),
    Row000From000Claim (indexFromSlice (1 : Fin ((33 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Slice2 : ∀ j : Fin (indexSliceWidth 33 (2 : Fin ((33 + 15) / 16))),
    Row000From000Claim (indexFromSlice (2 : Fin ((33 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Tail : ∀ j : Fin 33, Row000From000Claim j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row000From000Slice0
  · exact Row000From000Slice1
  · exact Row000From000Slice2

theorem Row000From000Check : ∀ j : Fin 33, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 33) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v07044 v08630;v07057 v08636;v07064 v08582;v05442 v06284;v05485 v06389;v05459 v06319;v05435 v0\
    6242;v08253 v08747;v08301 v08852;v08320 v08873;v08284 v08789;v08260 v08698;v09496 v09567;v0950\
    4 v09553;v09504 v09560;v09501 v09548;v09765 v09995;v09747 v09876;v09781 v09953;v09774 v10002;v\
    09770 v09918;v09567 v09720;v09560 v09692;v09593 v09725;v09527 v09652;v09586 v09678;v09995 v101\
    92;v09890 v10124;v09932 v10164;v10016 v10197;v09841 v10098;v09967 v10150"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v07044/012345/012345 v08630/340512/245013;v07057/012345/012345 v08636/340512/245013;v07064/01\
    2345/012345 v08582/340512/245013;v05442/310524/214053 v06284/430512/245103;v05485/420513/24150\
    3 v06389/430512/245103;v05459/420513/241503 v06319/430512/245103;v05435/420513/241503 v06242/4\
    30512/245103;v08253/120543/201543 v08747/340521/254013;v08301/120543/201543 v08852/340521/2540\
    13;v08320/120543/201543 v08873/340521/254013;v08284/120543/201543 v08789/340521/254013;v08260/\
    340521/254013 v08698/340521/254013;v09496/014253/013524 v09567/452301/452301;v09504/103254/103\
    254 v09553/452301/452301;v09504/025143/031542 v09560/452301/452301;v09501/025143/031542 v09548\
    /452301/452301;v09765/014253/013524 v09995/352410/542031;v09747/025143/031542 v09876/352410/54\
    2031;v09781/341520/524013 v09953/352410/542031;v09774/025143/031542 v10002/352410/542031;v0977\
    0/352410/542031 v09918/352410/542031;v09567/430521/254103 v09720/341520/524013;v09560/341520/5\
    24013 v09692/341520/524013;v09593/430521/254103 v09725/352410/542031;v09527/341520/524013 v096\
    52/341520/524013;v09586/341520/524013 v09678/352410/542031;v09995/341520/524013 v10192/341520/\
    524013;v09890/341520/524013 v10124/352410/542031;v09932/341520/524013 v10164/341520/524013;v10\
    016/341520/524013 v10197/352410/542031;v09841/341520/524013 v10098/341520/524013;v09967/341520\
    /524013 v10150/352410/542031"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Slice0 : ∀ j : Fin (indexSliceWidth 32 (0 : Fin ((32 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 33) 1 (indexFromSlice (0 : Fin ((32 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Slice1 : ∀ j : Fin (indexSliceWidth 32 (1 : Fin ((32 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 33) 1 (indexFromSlice (1 : Fin ((32 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Tail : ∀ j : Fin 32, Row001From000Claim (indexAfter (n := 33) 1 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row001From000Slice0
  · exact Row001From000Slice1

theorem Row001From000Check : ∀ j : Fin 33, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 33) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v07078 v08650;v07084 v08589;v05428 v06277;v05471 v06375;v05454 v06312;v05428 v06235;v08267 v\
    08754;v08308 v08859;v08325 v08880;v08291 v08796;v08267 v08705;v09504 v09593;v09496 v09581;v095\
    01 v09586;v09504 v09553;v09774 v10016;v09754 v09883;v09785 v09960;v09796 v10023;v09774 v09925;\
    v09560 v09725;v09567 v09699;v09586 v09739;v09527 v09659;v09593 v09685;v10002 v10197;v09897 v10\
    131;v09939 v10171;v10023 v10211;v09848 v10105;v09974 v10157"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v07078/012345/012345 v08650/340512/245013;v07084/012345/012345 v08589/340512/245013;v05428/3\
    10524/214053 v06277/430512/245103;v05471/310524/214053 v06375/430512/245103;v05454/420513/2415\
    03 v06312/430512/245103;v05428/420513/241503 v06235/430512/245103;v08267/120543/201543 v08754/\
    340521/254013;v08308/120543/201543 v08859/340521/254013;v08325/340521/254013 v08880/340521/254\
    013;v08291/120543/201543 v08796/340521/254013;v08267/340521/254013 v08705/340521/254013;v09504\
    /014253/013524 v09593/452301/452301;v09496/203145/130245 v09581/452301/452301;v09501/203145/13\
    0245 v09586/452301/452301;v09504/203145/130245 v09553/352410/542031;v09774/014253/013524 v1001\
    6/352410/542031;v09754/352410/542031 v09883/352410/542031;v09785/341520/524013 v09960/352410/5\
    42031;v09796/341520/524013 v10023/352410/542031;v09774/352410/542031 v09925/352410/542031;v095\
    60/430521/254103 v09725/341520/524013;v09567/341520/524013 v09699/341520/524013;v09586/430521/\
    254103 v09739/341520/524013;v09527/430521/254103 v09659/341520/524013;v09593/341520/524013 v09\
    685/352410/542031;v10002/341520/524013 v10197/341520/524013;v09897/341520/524013 v10131/352410\
    /542031;v09939/341520/524013 v10171/341520/524013;v10023/341520/524013 v10211/341520/524013;v0\
    9848/341520/524013 v10105/341520/524013;v09974/341520/524013 v10157/352410/542031"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Slice0 : ∀ j : Fin (indexSliceWidth 31 (0 : Fin ((31 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 33) 2 (indexFromSlice (0 : Fin ((31 + 15) / 16)) j)) := by
  decide +kernel

theorem Row002From000Slice1 : ∀ j : Fin (indexSliceWidth 31 (1 : Fin ((31 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 33) 2 (indexFromSlice (1 : Fin ((31 + 15) / 16)) j)) := by
  decide +kernel

theorem Row002From000Tail : ∀ j : Fin 31, Row002From000Claim (indexAfter (n := 33) 2 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row002From000Slice0
  · exact Row002From000Slice1

theorem Row002From000Check : ∀ j : Fin 33, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 33) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v07091 v08570;v05421 v06263;v05459 v06326;v05449 v06298;v05421 v06221;v08239 v08719;v0\
      8279 v08775;v08284 v08782;v08274 v08761;v08239 v08670;v09496 v09607;v09504 v09593;v0949\
      2 v09600;v09496 v09567;v09785 v10037;v09754 v09897;v09774 v09974;v09792 v10044;v09785 v0\
      9939;v09541 v09713;v09553 v09685;v09574 v09732;v09520 v09645;v09581 v09699;v09988 v10185\
      \x3bv09883 v10131;v09925 v10157;v10009 v10204;v09834 v10091;v09960 v10171"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v07091/012345/012345 v08570/340512/245013;v05421/310524/214053 v06263/430512/245103;v05459/\
    310524/214053 v06326/430512/245103;v05449/420513/241503 v06298/430512/245103;v05421/420513/241\
    503 v06221/430512/245103;v08239/120543/201543 v08719/340521/254013;v08279/120543/201543 v08775\
    /340521/254013;v08284/340521/254013 v08782/340521/254013;v08274/120543/201543 v08761/340521/25\
    4013;v08239/340521/254013 v08670/340521/254013;v09496/530412/245130 v09607/452301/452301;v0950\
    4/214035/310425 v09593/352410/542031;v09492/214035/310425 v09600/452301/452301;v09496/214035/3\
    10425 v09567/352410/542031;v09785/014253/013524 v10037/352410/542031;v09754/341520/524013 v098\
    97/352410/542031;v09774/341520/524013 v09974/352410/542031;v09792/341520/524013 v10044/352410/\
    542031;v09785/352410/542031 v09939/352410/542031;v09541/430521/254103 v09713/341520/524013;v09\
    553/341520/524013 v09685/341520/524013;v09574/430521/254103 v09732/341520/524013;v09520/430521\
    /254103 v09645/341520/524013;v09581/430521/254103 v09699/352410/542031;v09988/341520/524013 v1\
    0185/341520/524013;v09883/341520/524013 v10131/341520/524013;v09925/341520/524013 v10157/34152\
    0/524013;v10009/341520/524013 v10204/341520/524013;v09834/341520/524013 v10091/341520/524013;v\
    09960/341520/524013 v10171/352410/542031"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Slice0 : ∀ j : Fin (indexSliceWidth 30 (0 : Fin ((30 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 33) 3 (indexFromSlice (0 : Fin ((30 + 15) / 16)) j)) := by
  decide +kernel

theorem Row003From000Slice1 : ∀ j : Fin (indexSliceWidth 30 (1 : Fin ((30 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 33) 3 (indexFromSlice (1 : Fin ((30 + 15) / 16)) j)) := by
  decide +kernel

theorem Row003From000Tail : ∀ j : Fin 30, Row003From000Claim (indexAfter (n := 33) 3 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row003From000Slice0
  · exact Row003From000Slice1

theorem Row003From000Check : ∀ j : Fin 33, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 33) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v04098 v04596;v04109 v04613;v04104 v04602;v04079 v04571;v05581 v06508;v05602 v06536;v0559\
    5 v06529;v05588 v06515;v05504 v06417;v05449 v06298;v05454 v06312;v05421 v06263;v05459 v06319;v\
    07594 v07841;v07607 v07801;v07581 v07768;v07601 v07848;v07612 v07808;v05616 v06550;v05623 v065\
    64;v05588 v06515;v05511 v06424;v05630 v06571;v07678 v08041;v07691 v08001;v07665 v07968;v07685 \
    v08048;v07637 v07898;v07696 v08008"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v04098/410523/214503 v04596/430512/245103;v04109/410532/215403 v04613/430521/254103;v04104\
    /410523/214503 v04602/430512/245103;v04079/410532/215403 v04571/430521/254103;v05581/420531/25\
    1403 v06508/430521/254103;v05602/420531/251403 v06536/430521/254103;v05595/420531/251403 v0652\
    9/430521/254103;v05588/420531/251403 v06515/430521/254103;v05504/420531/251403 v06417/430521/2\
    54103;v05449/510342/215340 v06298/530421/254130;v05454/510342/215340 v06312/530421/254130;v054\
    21/510342/215340 v06263/530421/254130;v05459/520431/251430 v06319/530421/254130;v07594/420531/\
    251403 v07841/431520/524103;v07607/420531/251403 v07801/431520/524103;v07581/431520/524103 v07\
    768/431520/524103;v07601/420531/251403 v07848/431520/524103;v07612/420531/251403 v07808/531420\
    /524130;v05616/520431/251430 v06550/530421/254130;v05623/520431/251430 v06564/530421/254130;v0\
    5588/520431/251430 v06515/530421/254130;v05511/520431/251430 v06424/530421/254130;v05630/52043\
    1/251430 v06571/530421/254130;v07678/420531/251403 v08041/431520/524103;v07691/420531/251403 v\
    08001/431520/524103;v07665/431520/524103 v07968/431520/524103;v07685/420531/251403 v08048/4315\
    20/524103;v07637/420531/251403 v07898/431520/524103;v07696/420531/251403 v08008/531420/524130"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Slice0 : ∀ j : Fin (indexSliceWidth 29 (0 : Fin ((29 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 33) 4 (indexFromSlice (0 : Fin ((29 + 15) / 16)) j)) := by
  decide +kernel

theorem Row004From000Slice1 : ∀ j : Fin (indexSliceWidth 29 (1 : Fin ((29 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 33) 4 (indexFromSlice (1 : Fin ((29 + 15) / 16)) j)) := by
  decide +kernel

theorem Row004From000Tail : ∀ j : Fin 29, Row004From000Claim (indexAfter (n := 33) 4 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row004From000Slice0
  · exact Row004From000Slice1

theorem Row004From000Check : ∀ j : Fin 33, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 33) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v04122 v04637;v04109 v04613;v04092 v04590;v05609 v06543;v05672 v06641;v05658 v06627;v0563\
    7 v06578;v05532 v06452;v05459 v06326;v05471 v06375;v05435 v06291;v05485 v06389;v07616 v07854;v\
    07616 v07815;v07588 v07775;v07616 v07854;v07616 v07815;v05637 v06578;v05658 v06627;v05609 v065\
    43;v05532 v06452;v05672 v06641;v07700 v08054;v07700 v08015;v07672 v07975;v07700 v08054;v07644 \
    v07905;v07700 v08015"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v04122/410523/214503 v04637/430512/245103;v04109/510423/214530 v04613/530412/245130;v0409\
    2/410532/215403 v04590/430521/254103;v05609/420531/251403 v06543/430521/254103;v05672/420531/2\
    51403 v06641/430521/254103;v05658/420531/251403 v06627/430521/254103;v05637/420531/251403 v065\
    78/430521/254103;v05532/420531/251403 v06452/430521/254103;v05459/510342/215340 v06326/530421/\
    254130;v05471/510342/215340 v06375/530421/254130;v05435/510342/215340 v06291/530421/254130;v05\
    485/510342/215340 v06389/530421/254130;v07616/420531/251403 v07854/431520/524103;v07616/431520\
    /524103 v07815/431520/524103;v07588/431520/524103 v07775/431520/524103;v07616/520431/251430 v0\
    7854/531420/524130;v07616/531420/524130 v07815/531420/524130;v05637/520431/251430 v06578/53042\
    1/254130;v05658/520431/251430 v06627/530421/254130;v05609/520431/251430 v06543/530421/254130;v\
    05532/520431/251430 v06452/530421/254130;v05672/520431/251430 v06641/530421/254130;v07700/4205\
    31/251403 v08054/431520/524103;v07700/431520/524103 v08015/431520/524103;v07672/431520/524103 \
    v07975/431520/524103;v07700/520431/251430 v08054/531420/524130;v07644/420531/251403 v07905/431\
    520/524103;v07700/531420/524130 v08015/531420/524130"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Slice0 : ∀ j : Fin (indexSliceWidth 28 (0 : Fin ((28 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 33) 5 (indexFromSlice (0 : Fin ((28 + 15) / 16)) j)) := by
  decide +kernel

theorem Row005From000Slice1 : ∀ j : Fin (indexSliceWidth 28 (1 : Fin ((28 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 33) 5 (indexFromSlice (1 : Fin ((28 + 15) / 16)) j)) := by
  decide +kernel

theorem Row005From000Tail : ∀ j : Fin 28, Row005From000Claim (indexAfter (n := 33) 5 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row005From000Slice0
  · exact Row005From000Slice1

theorem Row005From000Check : ∀ j : Fin 33, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 33) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v04098 v04596;v04079 v04571;v05588 v06515;v05630 v06571;v05623 v06564;v05616 v06550;v055\
    11 v06424;v05421 v06263;v05428 v06277;v05409 v06256;v05442 v06284;v07601 v07848;v07612 v07808;\
    v07581 v07768;v07594 v07841;v07607 v07801;v05588 v06515;v05595 v06529;v05581 v06508;v05504 v06\
    417;v05602 v06536;v07685 v08048;v07696 v08008;v07665 v07968;v07678 v08041;v07637 v07898;v0769\
    1 v08001"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v04098/510423/214530 v04596/530412/245130;v04079/510432/215430 v04571/530421/254130;v055\
    88/420531/251403 v06515/430521/254103;v05630/420531/251403 v06571/430521/254103;v05623/420531/\
    251403 v06564/430521/254103;v05616/420531/251403 v06550/430521/254103;v05511/420531/251403 v06\
    424/430521/254103;v05421/510342/215340 v06263/530421/254130;v05428/510342/215340 v06277/530421\
    /254130;v05409/510342/215340 v06256/530421/254130;v05442/510342/215340 v06284/530421/254130;v0\
    7601/420531/251403 v07848/431520/524103;v07612/520431/251430 v07808/431520/524103;v07581/53142\
    0/524130 v07768/531420/524130;v07594/520431/251430 v07841/531420/524130;v07607/520431/251430 v\
    07801/531420/524130;v05588/520431/251430 v06515/530421/254130;v05595/520431/251430 v06529/5304\
    21/254130;v05581/520431/251430 v06508/530421/254130;v05504/520431/251430 v06417/530421/254130;\
    v05602/520431/251430 v06536/530421/254130;v07685/420531/251403 v08048/431520/524103;v07696/520\
    431/251430 v08008/431520/524103;v07665/531420/524130 v07968/531420/524130;v07678/520431/25143\
    0 v08041/531420/524130;v07637/520431/251430 v07898/531420/524130;v07691/520431/251430 v08001/5\
    31420/524130"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Slice0 : ∀ j : Fin (indexSliceWidth 27 (0 : Fin ((27 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 33) 6 (indexFromSlice (0 : Fin ((27 + 15) / 16)) j)) := by
  decide +kernel

theorem Row006From000Slice1 : ∀ j : Fin (indexSliceWidth 27 (1 : Fin ((27 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 33) 6 (indexFromSlice (1 : Fin ((27 + 15) / 16)) j)) := by
  decide +kernel

theorem Row006From000Tail : ∀ j : Fin 27, Row006From000Claim (indexAfter (n := 33) 6 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row006From000Slice0
  · exact Row006From000Slice1

theorem Row006From000Check : ∀ j : Fin 33, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 33) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v04074 v04566;v05546 v06466;v05567 v06494;v05560 v06487;v05553 v06473;v05497 v0641\
      0;v05421 v06221;v05428 v06235;v05416 v06214;v05435 v06242;v07570 v07828;v07581 v07794;v0\
      7577 v07762;v07570 v07828;v07581 v07794;v05553 v06473;v05560 v06487;v05546 v06466;v0549\
      7 v06410;v05567 v06494;v07654 v08028;v07665 v07994;v07661 v07962;v07654 v08028;v07631 v0\
      7892;v07665 v07994"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v04074/410523/214503 v04566/430512/245103;v05546/420531/251403 v06466/430521/25410\
      3;v05567/420531/251403 v06494/430521/254103;v05560/420531/251403 v06487/430521/254103;v0\
      5553/420531/251403 v06473/430521/254103;v05497/420531/251403 v06410/430521/254103;v05421\
      /520431/251430 v06221/530421/254130;v05428/520431/251430 v06235/530421/254130;v05416/510\
      342/215340 v06214/530421/254130;v05435/520431/251430 v06242/530421/254130;v07570/420531/\
      251403 v07828/431520/524103;v07581/420531/251403 v07794/431520/524103;v07577/420531/2514\
      03 v07762/431520/524103;v07570/520431/251430 v07828/531420/524130;v07581/520431/251430 v\
      07794/531420/524130;v05553/520431/251430 v06473/530421/254130;v05560/520431/251430 v0648\
      7/530421/254130;v05546/520431/251430 v06466/530421/254130;v05497/520431/251430 v06410/53\
      0421/254130;v05567/520431/251430 v06494/530421/254130;v07654/420531/251403 v08028/431520\
      /524103;v07665/420531/251403 v07994/431520/524103;v07661/420531/251403 v07962/431520/524\
      103;v07654/520431/251430 v08028/531420/524130;v07631/420531/251403 v07892/431520/524103;\
      v07665/520431/251430 v07994/531420/524130"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Slice0 : ∀ j : Fin (indexSliceWidth 26 (0 : Fin ((26 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 33) 7 (indexFromSlice (0 : Fin ((26 + 15) / 16)) j)) := by
  decide +kernel

theorem Row007From000Slice1 : ∀ j : Fin (indexSliceWidth 26 (1 : Fin ((26 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 33) 7 (indexFromSlice (1 : Fin ((26 + 15) / 16)) j)) := by
  decide +kernel

theorem Row007From000Tail : ∀ j : Fin 26, Row007From000Claim (indexAfter (n := 33) 7 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row007From000Slice0
  · exact Row007From000Slice1

theorem Row007From000Check : ∀ j : Fin 33, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 33) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v08392 v08970;v08404 v08988;v08411 v08995;v08398 v08976;v08350 v08921;v09574 v09732;v0\
    9586 v09739;v09541 v09713;v09593 v09725;v10373 v10705;v10293 v10516;v10326 v10607;v10380 v1071\
    2;v10340 v10565;v09666 v10247;v09678 v10259;v09673 v10254;v09624 v10226;v09685 v10264;v10656 v\
    10891;v10502 v10811;v10551 v10844;v10663 v10898;v10446 v10766;v10593 v10858"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v08392/340512/245013 v08970/340512/245013;v08404/340521/254013 v08988/340521/254013;v0\
    8411/340521/254013 v08995/340521/254013;v08398/340512/245013 v08976/340512/245013;v08350/34052\
    1/254013 v08921/340521/254013;v09574/530412/245130 v09732/541302/425310;v09586/530412/245130 v\
    09739/541302/425310;v09541/530412/245130 v09713/541302/425310;v09593/530412/245130 v09725/4523\
    01/452301;v10373/341520/524013 v10705/352410/542031;v10293/341520/524013 v10516/352410/542031;\
    v10326/341520/524013 v10607/352410/542031;v10380/341520/524013 v10712/352410/542031;v10340/352\
    410/542031 v10565/352410/542031;v09666/430521/254103 v10247/430521/254103;v09678/430521/25410\
    3 v10259/430521/254103;v09673/530412/245130 v10254/530412/245130;v09624/430521/254103 v10226/4\
    30521/254103;v09685/430521/254103 v10264/430521/254103;v10656/341520/524013 v10891/341520/5240\
    13;v10502/341520/524013 v10811/341520/524013;v10551/341520/524013 v10844/341520/524013;v10663/\
    341520/524013 v10898/341520/524013;v10446/341520/524013 v10766/341520/524013;v10593/341520/524\
    013 v10858/352410/542031"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Slice0 : ∀ j : Fin (indexSliceWidth 25 (0 : Fin ((25 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 33) 8 (indexFromSlice (0 : Fin ((25 + 15) / 16)) j)) := by
  decide +kernel

theorem Row008From000Slice1 : ∀ j : Fin (indexSliceWidth 25 (1 : Fin ((25 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 33) 8 (indexFromSlice (1 : Fin ((25 + 15) / 16)) j)) := by
  decide +kernel

theorem Row008From000Tail : ∀ j : Fin 25, Row008From000Claim (indexAfter (n := 33) 8 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row008From000Slice0
  · exact Row008From000Slice1

theorem Row008From000Check : ∀ j : Fin 33, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 33) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v08452 v09062;v08458 v09068;v08424 v09014;v08378 v08956;v09581 v09699;v09593 v09685;v\
    09553 v09692;v09586 v09678;v10387 v10670;v10293 v10502;v10340 v10593;v10392 v10677;v10326 v105\
    51;v09699 v10271;v09725 v10264;v09685 v10264;v09659 v10240;v09739 v10259;v10670 v10905;v10516 \
    v10811;v10565 v10858;v10691 v10910;v10460 v10780;v10607 v10844"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v08452/340512/245013 v09062/340512/245013;v08458/340512/245013 v09068/340512/245\
      013;v08424/340512/245013 v09014/340512/245013;v08378/340521/254013 v08956/340521/254013;\
      v09581/530412/245130 v09699/452301/452301;v09593/541302/425310 v09685/452301/452301;v095\
      53/530412/245130 v09692/452301/452301;v09586/541302/425310 v09678/452301/452301;v10387/3\
      41520/524013 v10670/352410/542031;v10293/352410/542031 v10502/352410/542031;v10340/34152\
      0/524013 v10593/352410/542031;v10392/352410/542031 v10677/352410/542031;v10326/352410/54\
      2031 v10551/352410/542031;v09699/430521/254103 v10271/430521/254103;v09725/430521/25410\
      3 v10264/452301/452301;v09685/530412/245130 v10264/530412/245130;v09659/430521/254103 v1\
      0240/341520/524013;v09739/530412/245130 v10259/352410/542031;v10670/341520/524013 v10905\
      /341520/524013;v10516/341520/524013 v10811/352410/542031;v10565/341520/524013 v10858/341\
      520/524013;v10691/341520/524013 v10910/352410/542031;v10460/341520/524013 v10780/341520/\
      524013;v10607/341520/524013 v10844/352410/542031"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Slice0 : ∀ j : Fin (indexSliceWidth 24 (0 : Fin ((24 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 33) 9 (indexFromSlice (0 : Fin ((24 + 15) / 16)) j)) := by
  decide +kernel

theorem Row009From000Slice1 : ∀ j : Fin (indexSliceWidth 24 (1 : Fin ((24 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 33) 9 (indexFromSlice (1 : Fin ((24 + 15) / 16)) j)) := by
  decide +kernel

theorem Row009From000Tail : ∀ j : Fin 24, Row009From000Claim (indexAfter (n := 33) 9 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row009From000Slice0
  · exact Row009From000Slice1

theorem Row009From000Check : ∀ j : Fin 33, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 33) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block263.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v08472 v09082;v08431 v09021;v08385 v08963;v09553 v09685;v09567 v09699;v09548 v09678;\
    v09560 v09692;v10392 v10691;v10300 v10509;v10347 v10600;v10406 v10698;v10333 v10558;v09692 v10\
    264;v09720 v10271;v09678 v10259;v09652 v10240;v09725 v10264;v10677 v10910;v10523 v10818;v1057\
    2 v10865;v10698 v10924;v10467 v10787;v10614 v10851"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v08472/340512/245013 v09082/340512/245013;v08431/340512/245013 v09021/340512/245013;\
    v08385/340521/254013 v08963/340521/254013;v09553/541302/425310 v09685/541302/425310;v09567/541\
    302/425310 v09699/541302/425310;v09548/530412/245130 v09678/541302/425310;v09560/541302/42531\
    0 v09692/541302/425310;v10392/341520/524013 v10691/352410/542031;v10300/352410/542031 v10509/3\
    52410/542031;v10347/341520/524013 v10600/352410/542031;v10406/341520/524013 v10698/352410/5420\
    31;v10333/352410/542031 v10558/352410/542031;v09692/430521/254103 v10264/541302/425310;v09720/\
    530412/245130 v10271/541302/425310;v09678/530412/245130 v10259/530412/245130;v09652/430521/254\
    103 v10240/430521/254103;v09725/530412/245130 v10264/352410/542031;v10677/341520/524013 v10910\
    /341520/524013;v10523/341520/524013 v10818/352410/542031;v10572/341520/524013 v10865/341520/52\
    4013;v10698/341520/524013 v10924/341520/524013;v10467/341520/524013 v10787/341520/524013;v1061\
    4/341520/524013 v10851/352410/542031"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1 = true

theorem Row010From000Slice0 : ∀ j : Fin (indexSliceWidth 23 (0 : Fin ((23 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 33) 10 (indexFromSlice (0 : Fin ((23 + 15) / 16)) j)) := by
  decide +kernel

theorem Row010From000Slice1 : ∀ j : Fin (indexSliceWidth 23 (1 : Fin ((23 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 33) 10 (indexFromSlice (1 : Fin ((23 + 15) / 16)) j)) := by
  decide +kernel

theorem Row010From000Tail : ∀ j : Fin 23, Row010From000Claim (indexAfter (n := 33) 10 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row010From000Slice0
  · exact Row010From000Slice1

theorem Row010From000Check : ∀ j : Fin 33, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 33) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v08418 v09002;v08357 v08928;v09541 v09713;v09560 v09725;v09534 v09706;v09567 v\
      09720;v10380 v10712;v10300 v10523;v10333 v10614;v10399 v10719;v10347 v10572;v09673 v1025\
      4;v09692 v10264;v09666 v10247;v09631 v10233;v09699 v10271;v10663 v10898;v10509 v10818;v1\
      0558 v10851;v10684 v10917;v10453 v10773;v10600 v10865"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v08418/340512/245013 v09002/340512/245013;v08357/340521/254013 v08928/340521/2\
      54013;v09541/530412/245130 v09713/541302/425310;v09560/530412/245130 v09725/541302/42531\
      0;v09534/530412/245130 v09706/541302/425310;v09567/530412/245130 v09720/541302/425310;v1\
      0380/341520/524013 v10712/352410/542031;v10300/341520/524013 v10523/352410/542031;v10333\
      /341520/524013 v10614/352410/542031;v10399/341520/524013 v10719/352410/542031;v10347/352\
      410/542031 v10572/352410/542031;v09673/530412/245130 v10254/530412/245130;v09692/530412/\
      245130 v10264/341520/524013;v09666/530412/245130 v10247/530412/245130;v09631/430521/2541\
      03 v10233/430521/254103;v09699/530412/245130 v10271/530412/245130;v10663/341520/524013 v\
      10898/341520/524013;v10509/341520/524013 v10818/341520/524013;v10558/341520/524013 v1085\
      1/341520/524013;v10684/341520/524013 v10917/341520/524013;v10453/341520/524013 v10773/34\
      1520/524013;v10600/341520/524013 v10865/352410/542031"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1 = true

theorem Row011From000Slice0 : ∀ j : Fin (indexSliceWidth 22 (0 : Fin ((22 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 33) 11 (indexFromSlice (0 : Fin ((22 + 15) / 16)) j)) := by
  decide +kernel

theorem Row011From000Slice1 : ∀ j : Fin (indexSliceWidth 22 (1 : Fin ((22 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 33) 11 (indexFromSlice (1 : Fin ((22 + 15) / 16)) j)) := by
  decide +kernel

theorem Row011From000Tail : ∀ j : Fin 22, Row011From000Claim (indexAfter (n := 33) 11 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row011From000Slice0
  · exact Row011From000Slice1

theorem Row011From000Check : ∀ j : Fin 33, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 33) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block263.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block263 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block263



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block263.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block263.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block263.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block263.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block263.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block263.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block263.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block263.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block263
end
end
