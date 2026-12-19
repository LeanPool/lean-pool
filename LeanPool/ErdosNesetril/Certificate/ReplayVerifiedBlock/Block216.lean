/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block192.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block140.Rows000From000.Targets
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
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block198Matrix

/-! Check gluing witnesses and assemble the verified table for block 216. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock216.B0001 -/
section
/- ENReplay.Batches.GluingBlock216.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v08472 v09082;v09553 v09685;v09548 v09678;v09567 v09699;v09560 v09692;v10392 v1069\
    1;v10300 v10509;v10406 v10698;v10347 v10600;v10333 v10558;v09692 v10264;v09678 v10259;v09652 v\
    10240;v09720 v10271;v09725 v10264;v10677 v10910;v10523 v10818;v10698 v10924;v10467 v10787;v105\
    72 v10865;v10614 v10851"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v08472/304512/145023 v09082/304512/145023;v09553/514302/415320 v09685/514302/41532\
    0;v09548/503412/145230 v09678/514302/415320;v09567/514302/415320 v09699/514302/415320;v09560/5\
    14302/415320 v09692/514302/415320;v10392/314520/514023 v10691/325410/541032;v10300/325410/5410\
    32 v10509/325410/541032;v10406/314520/514023 v10698/325410/541032;v10347/314520/514023 v10600/\
    325410/541032;v10333/325410/541032 v10558/325410/541032;v09692/403521/154203 v10264/514302/415\
    320;v09678/503412/145230 v10259/503412/145230;v09652/403521/154203 v10240/403521/154203;v09720\
    /503412/145230 v10271/514302/415320;v09725/503412/145230 v10264/325410/541032;v10677/314520/51\
    4023 v10910/314520/514023;v10523/314520/514023 v10818/325410/541032;v10698/314520/514023 v1092\
    4/314520/514023;v10467/314520/514023 v10787/314520/514023;v10572/314520/514023 v10865/314520/5\
    14023;v10614/314520/514023 v10851/325410/541032"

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
    ";;;;;;;;;;;;;v07091 v08570;v07031 v08544;v07084 v08589;v07064 v08582;v09792 v10044;v09785 v099\
    39;v09785 v10037;v09774 v09974;v09754 v09897;v08274 v08761;v08239 v08719;v08239 v08670;v08284 \
    v08782;v08279 v08775;v10009 v10204;v09960 v10171;v09988 v10185;v09834 v10091;v09925 v10157;v09\
    883 v10131"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v07091/321045/321045 v08570/504312/145320;v07031/321045/321045 v08544/504312/1453\
    20;v07084/321054/321054 v08589/504321/154320;v07064/321054/321054 v08582/504321/154320;v09792/\
    514320/514320 v10044/425310/541302;v09785/425310/541302 v09939/425310/541302;v09785/241053/320\
    514 v10037/425310/541302;v09774/514320/514320 v09974/425310/541302;v09754/514320/514320 v09897\
    /425310/541302;v08274/502143/132540 v08761/504321/154320;v08239/502143/132540 v08719/504321/15\
    4320;v08239/504321/154320 v08670/504321/154320;v08284/504321/154320 v08782/504321/154320;v0827\
    9/502143/132540 v08775/504321/154320;v10009/514320/514320 v10204/514320/514320;v09960/514320/5\
    14320 v10171/425310/541302;v09988/514320/514320 v10185/514320/514320;v09834/514320/514320 v100\
    91/514320/514320;v09925/514320/514320 v10157/514320/514320;v09883/514320/514320 v10131/514320/\
    514320"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v07011 v08538;v07024 v08563;v07017 v08556;v09785 v10037;v09781 v09932;v09758 v10\
    030;v09770 v09967;v09747 v09890;v08239 v08719;v08227 v08712;v08234 v08663;v08260 v08740;v0824\
    6 v08733;v09988 v10185;v09953 v10164;v09981 v10178;v09827 v10084;v09918 v10150;v09876 v10124"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v07011/321045/321045 v08538/504312/145320;v07024/321054/321054 v08563/504321/154\
    320;v07017/321054/321054 v08556/504321/154320;v09785/241053/320514 v10037/425310/541302;v09781\
    /425310/541302 v09932/425310/541302;v09758/241053/320514 v10030/425310/541302;v09770/514320/51\
    4320 v09967/425310/541302;v09747/241053/320514 v09890/425310/541302;v08239/502143/132540 v0871\
    9/504321/154320;v08227/502143/132540 v08712/504321/154320;v08234/502143/132540 v08663/504321/1\
    54320;v08260/502143/132540 v08740/504321/154320;v08246/502143/132540 v08733/504321/154320;v099\
    88/514320/514320 v10185/514320/514320;v09953/514320/514320 v10164/425310/541302;v09981/514320/\
    514320 v10178/514320/514320;v09827/514320/514320 v10084/514320/514320;v09918/514320/514320 v10\
    150/514320/514320;v09876/514320/514320 v10124/514320/514320"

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
    ";;;;;;;;;;;;;;;v07078 v08650;v07057 v08636;v09796 v10023;v09774 v09925;v09774 v10016;v09785 v0\
    9960;v09754 v09883;v08291 v08796;v08267 v08754;v08267 v08705;v08325 v08880;v08308 v08859;v1002\
    3 v10211;v09974 v10157;v10002 v10197;v09848 v10105;v09939 v10171;v09897 v10131"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v07078/321045/321045 v08650/504312/145320;v07057/321054/321054 v08636/504321/15\
    4320;v09796/514320/514320 v10023/425310/541302;v09774/425310/541302 v09925/425310/541302;v0977\
    4/241053/320514 v10016/425310/541302;v09785/514320/514320 v09960/425310/541302;v09754/425310/5\
    41302 v09883/425310/541302;v08291/502143/132540 v08796/504321/154320;v08267/502143/132540 v087\
    54/504321/154320;v08267/504321/154320 v08705/504321/154320;v08325/504321/154320 v08880/504321/\
    154320;v08308/502143/132540 v08859/504321/154320;v10023/514320/514320 v10211/514320/514320;v09\
    974/514320/514320 v10157/425310/541302;v10002/514320/514320 v10197/514320/514320;v09848/514320\
    /514320 v10105/514320/514320;v09939/514320/514320 v10171/514320/514320;v09897/514320/514320 v1\
    0131/425310/541302"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v07044 v08630;v09774 v10002;v09770 v09918;v09765 v09995;v09781 v09953;v09747 v\
    09876;v08284 v08789;v08253 v08747;v08260 v08698;v08320 v08873;v08301 v08852;v10016 v10197;v099\
    67 v10150;v09995 v10192;v09841 v10098;v09932 v10164;v09890 v10124"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v07044/321045/321045 v08630/504312/145320;v09774/152043/302541 v10002/425310/5\
    41302;v09770/425310/541302 v09918/425310/541302;v09765/241053/320514 v09995/425310/541302;v097\
    81/514320/514320 v09953/425310/541302;v09747/152043/302541 v09876/425310/541302;v08284/502143/\
    132540 v08789/504321/154320;v08253/502143/132540 v08747/504321/154320;v08260/504321/154320 v08\
    698/504321/154320;v08320/502143/132540 v08873/504321/154320;v08301/502143/132540 v08852/504321\
    /154320;v10016/514320/514320 v10197/425310/541302;v09967/514320/514320 v10150/425310/541302;v0\
    9995/514320/514320 v10192/514320/514320;v09841/514320/514320 v10098/514320/514320;v09932/51432\
    0/514320 v10164/514320/514320;v09890/514320/514320 v10124/425310/541302"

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
    ";;;;;;;;;;;;;;;;;v10956 v11065;v10939 v11033;v10962 v11071;v10967 v11058;v10949 v11040;v10399 \
    v10719;v10380 v10712;v10366 v10649;v10406 v10698;v10392 v10677;v11243 v11468;v11156 v11381;v11\
    250 v11475;v11108 v11333;v11189 v11414;v11163 v11388"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v10956/052134/032451 v11065/325401/451032;v10939/052143/032541 v11033/325410/\
    541032;v10962/052134/032451 v11071/325401/451032;v10967/052143/032541 v11058/325410/541032;v10\
    949/152043/302541 v11040/425310/541302;v10399/514302/415320 v10719/425301/451302;v10380/514302\
    /415320 v10712/425301/451302;v10366/514302/415320 v10649/425301/451302;v10406/514302/415320 v1\
    0698/425301/451302;v10392/425301/451302 v10677/425301/451302;v11243/325410/541032 v11468/32541\
    0/541032;v11156/325410/541032 v11381/325410/541032;v11250/325410/541032 v11475/325410/541032;v\
    11108/325410/541032 v11333/325410/541032;v11189/325410/541032 v11414/325410/541032;v11163/4253\
    10/541302 v11388/425310/541302"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v10933 v11015;v10949 v11040;v10949 v11026;v10946 v11021;v10347 v10572;v1034\
    0 v10565;v10319 v10544;v10333 v10558;v10326 v10551;v11216 v11441;v11135 v11360;v11223 v11448;v\
    11095 v11320;v11176 v11401;v11142 v11367"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v10933/052134/032451 v11015/325401/451032;v10949/052134/032451 v11040/325401\
    /451032;v10949/325401/451032 v11026/325401/451032;v10946/052134/032451 v11021/325401/451032;v1\
    0347/425301/451302 v10572/425301/451302;v10340/425301/451302 v10565/425301/451302;v10319/42530\
    1/451302 v10544/425301/451302;v10333/425301/451302 v10558/425301/451302;v10326/425301/451302 v\
    10551/425301/451302;v11216/325410/541032 v11441/325410/541032;v11135/325410/541032 v11360/3254\
    10/541032;v11223/325410/541032 v11448/325410/541032;v11095/325410/541032 v11320/325410/541032;\
    v11176/325410/541032 v11401/325410/541032;v11142/425310/541302 v11367/425310/541302"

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
    ";;;;;;;;;;;;;;;;;;;v10956 v11065;v10967 v11058;v10939 v11033;v10380 v10712;v10373 v10705;v1035\
    9 v10642;v10392 v10691;v10387 v10670;v11250 v11475;v11163 v11388;v11243 v11468;v11108 v11333;v\
    11189 v11414;v11156 v11381"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v10956/152034/302451 v11065/425301/451302;v10967/152043/302541 v11058/\
      425310/541302;v10939/152043/302541 v11033/425310/541302;v10380/514302/415320 v10712/4253\
      01/451302;v10373/514302/415320 v10705/425301/451302;v10359/514302/415320 v10642/425301/4\
      51302;v10392/514302/415320 v10691/425301/451302;v10387/514302/415320 v10670/425301/45130\
      2;v11250/325410/541032 v11475/325410/541032;v11163/325410/541032 v11388/325410/541032;v1\
      1243/425310/541302 v11468/425310/541302;v11108/425310/541302 v11333/425310/541302;v11189\
      /425310/541302 v11414/425310/541302;v11156/425310/541302 v11381/425310/541302"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v10962 v11053;v10949 v11026;v10333 v10614;v10326 v10607;v10319 v10586;v103\
    47 v10600;v10340 v10593;v11236 v11461;v11149 v11374;v11236 v11461;v11102 v11327;v11183 v11408;\
    v11149 v11374"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v10962/325401/451032 v11053/325401/451032;v10949/425310/541302 v11026/4253\
    10/541302;v10333/514302/415320 v10614/425301/451302;v10326/514302/415320 v10607/425301/451302;\
    v10319/514302/415320 v10586/425301/451302;v10347/514302/415320 v10600/425301/451302;v10340/514\
    302/415320 v10593/425301/451302;v11236/325410/541032 v11461/325410/541032;v11149/325410/54103\
    2 v11374/325410/541032;v11236/425310/541302 v11461/425310/541302;v11102/325410/541032 v11327/3\
    25410/541032;v11183/325410/541032 v11408/325410/541032;v11149/425310/541302 v11374/425310/5413\
    02"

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
    ";;;;;;;;;;;;;;;;;;;;;v10933 v11015;v10300 v10523;v10293 v10516;v10288 v10495;v10300 v10509;v10\
    293 v10502;v11223 v11448;v11142 v11367;v11216 v11441;v11095 v11320;v11176 v11401;v11135 v11360"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v10933/152034/302451 v11015/425301/451302;v10300/514302/415320 v1052\
      3/425301/451302;v10293/514302/415320 v10516/425301/451302;v10288/514302/415320 v10495/42\
      5301/451302;v10300/425301/451302 v10509/425301/451302;v10293/425301/451302 v10502/425301\
      /451302;v11223/425310/541302 v11448/425310/541302;v11142/325410/541032 v11367/325410/541\
      032;v11216/425310/541302 v11441/425310/541302;v11095/425310/541302 v11320/425310/541302;\
      v11176/425310/541302 v11401/425310/541302;v11135/425310/541302 v11360/425310/541302"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v08418 v09002;v08398 v08976;v08357 v08928;v08431 v09021;v08424 v09014;v1\
    0684 v10917;v10600 v10865;v10663 v10898;v10453 v10773;v10558 v10851;v10509 v10818"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v08418/504312/145320 v09002/504312/145320;v08398/504312/145320 v08976/50\
    4312/145320;v08357/504321/154320 v08928/504321/154320;v08431/504321/154320 v09021/504321/15432\
    0;v08424/504321/154320 v09014/504321/154320;v10684/514320/514320 v10917/514320/514320;v10600/5\
    14320/514320 v10865/425310/541302;v10663/514320/514320 v10898/514320/514320;v10453/514320/5143\
    20 v10773/514320/514320;v10558/514320/514320 v10851/514320/514320;v10509/514320/514320 v10818/\
    514320/514320"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v08392 v08970;v08350 v08921;v08411 v08995;v08404 v08988;v10663 v10898;v\
    10593 v10858;v10656 v10891;v10446 v10766;v10551 v10844;v10502 v10811"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v08392/504312/145320 v08970/504312/145320;v08350/504321/154320 v08921/5\
    04321/154320;v08411/504321/154320 v08995/504321/154320;v08404/504321/154320 v08988/504321/1543\
    20;v10663/514320/514320 v10898/514320/514320;v10593/514320/514320 v10858/425310/541302;v10656/\
    514320/514320 v10891/514320/514320;v10446/514320/514320 v10766/514320/514320;v10551/514320/514\
    320 v10844/514320/514320;v10502/514320/514320 v10811/514320/514320"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock216.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08344 v08915;v08385 v08963;v08378 v08956;v10635 v10884;v10586 v10837;\
    v10628 v10877;v10439 v10759;v10544 v10837;v10495 v10806"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08344/504312/145320 v08915/504312/145320;v08385/504312/145320 v08963/\
    504312/145320;v08378/504312/145320 v08956/504312/145320;v10635/514320/514320 v10884/514320/514\
    320;v10586/514320/514320 v10837/425310/541302;v10628/514320/514320 v10877/514320/514320;v10439\
    /514320/514320 v10759/514320/514320;v10544/514320/514320 v10837/514320/514320;v10495/514320/51\
    4320 v10806/514320/514320"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08472 v09082;v08458 v09068;v10698 v10924;v10614 v10851;v10677 v\
      10910;v10467 v10787;v10572 v10865;v10523 v10818"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08472/504312/145320 v09082/504312/145320;v08458/504321/154320 v09068\
    /504321/154320;v10698/514320/514320 v10924/514320/514320;v10614/514320/514320 v10851/425310/54\
    1302;v10677/514320/514320 v10910/514320/514320;v10467/514320/514320 v10787/514320/514320;v1057\
    2/514320/514320 v10865/514320/514320;v10523/514320/514320 v10818/425310/541302"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08452 v09062;v10691 v10910;v10607 v10844;v10670 v10905;v10460 v1078\
    0;v10565 v10858;v10516 v10811"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08452/504312/145320 v09062/504312/145320;v10691/514320/514320 v1091\
    0/425310/541302;v10607/514320/514320 v10844/425310/541302;v10670/514320/514320 v10905/514320/5\
    14320;v10460/514320/514320 v10780/514320/514320;v10565/514320/514320 v10858/514320/514320;v105\
    16/514320/514320 v10811/425310/541302"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11601 v11756;v11518 v11673;v11588 v117\
    43;v11570 v11725"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/325401/451032 v11750/325401/451032;v11563/325410/541032 v117\
    18/325410/541032;v11601/325401/451032 v11756/325401/451032;v11518/325410/541032 v11673/325410/\
    541032;v11588/325410/541032 v11743/325410/541032;v11570/425310/541302 v11725/425310/541302"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11570 v11725;v11505 v11660;v11556 v11711;v11551 v11\
    706"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/325401/451032 v11700/325401/451032;v11570/325401/451032 v11\
    725/325401/451032;v11505/325410/541032 v11660/325410/541032;v11556/325401/451032 v11711/325401\
    /451032;v11551/325401/451032 v11706/325401/451032"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11518 v11673;v11588 v11743;v11563 v11718"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/425301/451302 v11750/425301/451302;v11518/425310/541302 v1\
    1673/425310/541302;v11588/425310/541302 v11743/425310/541302;v11563/425310/541302 v11718/42531\
    0/541302"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655;v11512 v11667;v11505 v11660"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/325401/451032 v11655/325401/451032;v11512/325401/451032 v\
    11667/325401/451032;v11505/425301/451302 v11660/425301/451302"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738;v11556 v11711"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/325401/451032 v11738/325401/451032;v11556/425310/541302 \
    v11711/425310/541302"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/425301/451302 v11700/425301/451302"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows032From000
end
end
end
end

/- ENReplay.Batches.GluingBlock216.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v07011 v08538;v07017 v08556;v07031 v08544;v07024 v08563;v05409 v06256;v05421 v06263;v05416 v06\
    214;v05435 v06291;v08227 v08712;v08246 v08733;v08239 v08719;v08234 v08663;v08260 v08740;v0949\
    2 v09600;v09496 v09607;v09501 v09586;v09504 v09560;v09758 v10030;v09747 v09890;v09785 v10037;v\
    09770 v09967;v09781 v09932;v09534 v09706;v09541 v09713;v09513 v09638;v09548 v09678;v09553 v096\
    92;v09981 v10178;v09876 v10124;v09988 v10185;v09827 v10084;v09918 v10150;v09953 v10164"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v07011/021345/021345 v08538/304512/145023;v07017/021354/021354 v08556/304521/154023;v07031/021\
    345/021345 v08544/304512/145023;v07024/021354/021354 v08563/304521/154023;v05409/301524/12405\
    3 v06256/403512/145203;v05421/301524/124053 v06263/403512/145203;v05416/402513/142503 v06214/4\
    03512/145203;v05435/301524/124053 v06291/403512/145203;v08227/102543/102543 v08712/304521/1540\
    23;v08246/102543/102543 v08733/304521/154023;v08239/102543/102543 v08719/304521/154023;v08234/\
    102543/102543 v08663/304521/154023;v08260/102543/102543 v08740/304521/154023;v09492/041253/023\
    514 v09600/325410/541032;v09496/503412/145230 v09607/425301/451302;v09501/130254/203154 v09586\
    /325410/541032;v09504/152034/302451 v09560/325410/541032;v09758/041253/023514 v10030/325410/54\
    1032;v09747/041253/023514 v09890/325410/541032;v09785/041253/023514 v10037/325410/541032;v0977\
    0/314520/514023 v09967/325410/541032;v09781/325410/541032 v09932/325410/541032;v09534/403521/1\
    54203 v09706/314520/514023;v09541/403521/154203 v09713/314520/514023;v09513/403521/154203 v096\
    38/314520/514023;v09548/403521/154203 v09678/314520/514023;v09553/403521/154203 v09692/325410/\
    541032;v09981/314520/514023 v10178/314520/514023;v09876/314520/514023 v10124/314520/514023;v09\
    988/314520/514023 v10185/314520/514023;v09827/314520/514023 v10084/314520/514023;v09918/314520\
    /514023 v10150/314520/514023;v09953/314520/514023 v10164/325410/541032"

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
    ";v07044 v08630;v07064 v08582;v07057 v08636;v05442 v06284;v05459 v06319;v05435 v06242;v05485 v0\
    6389;v08253 v08747;v08301 v08852;v08284 v08789;v08260 v08698;v08320 v08873;v09496 v09567;v0950\
    4 v09560;v09504 v09553;v09501 v09548;v09765 v09995;v09747 v09876;v09774 v10002;v09781 v09953;v\
    09770 v09918;v09567 v09720;v09593 v09725;v09527 v09652;v09560 v09692;v09586 v09678;v09995 v101\
    92;v09890 v10124;v10016 v10197;v09841 v10098;v09932 v10164;v09967 v10150"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v07044/021345/021345 v08630/304512/145023;v07064/021345/021345 v08582/304512/145023;v07057/02\
    1345/021345 v08636/304512/145023;v05442/301524/124053 v06284/403512/145203;v05459/402513/14250\
    3 v06319/403512/145203;v05435/402513/142503 v06242/403512/145203;v05485/402513/142503 v06389/4\
    03512/145203;v08253/102543/102543 v08747/304521/154023;v08301/102543/102543 v08852/304521/1540\
    23;v08284/102543/102543 v08789/304521/154023;v08260/304521/154023 v08698/304521/154023;v08320/\
    102543/102543 v08873/304521/154023;v09496/041253/023514 v09567/425301/451302;v09504/052143/032\
    541 v09560/425301/451302;v09504/130254/203154 v09553/425301/451302;v09501/052143/032541 v09548\
    /425301/451302;v09765/041253/023514 v09995/325410/541032;v09747/052143/032541 v09876/325410/54\
    1032;v09774/052143/032541 v10002/325410/541032;v09781/314520/514023 v09953/325410/541032;v0977\
    0/325410/541032 v09918/325410/541032;v09567/403521/154203 v09720/314520/514023;v09593/403521/1\
    54203 v09725/325410/541032;v09527/314520/514023 v09652/314520/514023;v09560/314520/514023 v096\
    92/314520/514023;v09586/314520/514023 v09678/325410/541032;v09995/314520/514023 v10192/314520/\
    514023;v09890/314520/514023 v10124/325410/541032;v10016/314520/514023 v10197/325410/541032;v09\
    841/314520/514023 v10098/314520/514023;v09932/314520/514023 v10164/314520/514023;v09967/314520\
    /514023 v10150/325410/541032"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v07091 v08570;v07084 v08589;v05421 v06263;v05449 v06298;v05421 v06221;v05459 v06326;v08239 v\
    08719;v08279 v08775;v08274 v08761;v08239 v08670;v08284 v08782;v09496 v09607;v09492 v09600;v095\
    04 v09593;v09496 v09567;v09785 v10037;v09754 v09897;v09792 v10044;v09774 v09974;v09785 v09939;\
    v09541 v09713;v09574 v09732;v09520 v09645;v09553 v09685;v09581 v09699;v09988 v10185;v09883 v10\
    131;v10009 v10204;v09834 v10091;v09925 v10157;v09960 v10171"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v07091/021345/021345 v08570/304512/145023;v07084/021354/021354 v08589/304521/154023;v05421/3\
    01524/124053 v06263/403512/145203;v05449/402513/142503 v06298/403512/145203;v05421/402513/1425\
    03 v06221/403512/145203;v05459/301524/124053 v06326/403512/145203;v08239/102543/102543 v08719/\
    304521/154023;v08279/102543/102543 v08775/304521/154023;v08274/102543/102543 v08761/304521/154\
    023;v08239/304521/154023 v08670/304521/154023;v08284/304521/154023 v08782/304521/154023;v09496\
    /503412/145230 v09607/425301/451302;v09492/241035/320415 v09600/425301/451302;v09504/241035/32\
    0415 v09593/325410/541032;v09496/241035/320415 v09567/325410/541032;v09785/041253/023514 v1003\
    7/325410/541032;v09754/314520/514023 v09897/325410/541032;v09792/314520/514023 v10044/325410/5\
    41032;v09774/314520/514023 v09974/325410/541032;v09785/325410/541032 v09939/325410/541032;v095\
    41/403521/154203 v09713/314520/514023;v09574/403521/154203 v09732/314520/514023;v09520/403521/\
    154203 v09645/314520/514023;v09553/314520/514023 v09685/314520/514023;v09581/403521/154203 v09\
    699/325410/541032;v09988/314520/514023 v10185/314520/514023;v09883/314520/514023 v10131/314520\
    /514023;v10009/314520/514023 v10204/314520/514023;v09834/314520/514023 v10091/314520/514023;v0\
    9925/314520/514023 v10157/314520/514023;v09960/314520/514023 v10171/325410/541032"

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
    ";;;v07078 v08650;v05428 v06277;v05454 v06312;v05428 v06235;v05471 v06375;v08267 v08754;v0\
      8308 v08859;v08291 v08796;v08267 v08705;v08325 v08880;v09504 v09593;v09501 v09586;v0949\
      6 v09581;v09504 v09553;v09774 v10016;v09754 v09883;v09796 v10023;v09785 v09960;v09774 v0\
      9925;v09560 v09725;v09586 v09739;v09527 v09659;v09567 v09699;v09593 v09685;v10002 v10197\
      \x3bv09897 v10131;v10023 v10211;v09848 v10105;v09939 v10171;v09974 v10157"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v07078/021345/021345 v08650/304512/145023;v05428/301524/124053 v06277/403512/145203;v05454/\
    402513/142503 v06312/403512/145203;v05428/402513/142503 v06235/403512/145203;v05471/301524/124\
    053 v06375/403512/145203;v08267/102543/102543 v08754/304521/154023;v08308/102543/102543 v08859\
    /304521/154023;v08291/102543/102543 v08796/304521/154023;v08267/304521/154023 v08705/304521/15\
    4023;v08325/304521/154023 v08880/304521/154023;v09504/041253/023514 v09593/425301/451302;v0950\
    1/230145/230145 v09586/425301/451302;v09496/230145/230145 v09581/425301/451302;v09504/230145/2\
    30145 v09553/325410/541032;v09774/041253/023514 v10016/325410/541032;v09754/325410/541032 v098\
    83/325410/541032;v09796/314520/514023 v10023/325410/541032;v09785/314520/514023 v09960/325410/\
    541032;v09774/325410/541032 v09925/325410/541032;v09560/403521/154203 v09725/314520/514023;v09\
    586/403521/154203 v09739/314520/514023;v09527/403521/154203 v09659/314520/514023;v09567/314520\
    /514023 v09699/314520/514023;v09593/314520/514023 v09685/325410/541032;v10002/314520/514023 v1\
    0197/314520/514023;v09897/314520/514023 v10131/325410/541032;v10023/314520/514023 v10211/31452\
    0/514023;v09848/314520/514023 v10105/314520/514023;v09939/314520/514023 v10171/314520/514023;v\
    09974/314520/514023 v10157/325410/541032"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v04098 v04596;v04104 v04602;v04079 v04571;v04109 v04613;v05581 v06508;v05602 v06536;v0558\
    8 v06515;v05504 v06417;v05595 v06529;v05449 v06298;v05421 v06263;v05454 v06312;v05459 v06319;v\
    07594 v07841;v07607 v07801;v07601 v07848;v07581 v07768;v07612 v07808;v05616 v06550;v05588 v065\
    15;v05511 v06424;v05623 v06564;v05630 v06571;v07678 v08041;v07691 v08001;v07685 v08048;v07637 \
    v07898;v07665 v07968;v07696 v08008"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v04098/401523/124503 v04596/403512/145203;v04104/401523/124503 v04602/403512/145203;v04079\
    /401532/125403 v04571/403521/154203;v04109/401532/125403 v04613/403521/154203;v05581/402531/15\
    2403 v06508/403521/154203;v05602/402531/152403 v06536/403521/154203;v05588/402531/152403 v0651\
    5/403521/154203;v05504/402531/152403 v06417/403521/154203;v05595/402531/152403 v06529/403521/1\
    54203;v05449/501342/125340 v06298/503421/154230;v05421/501342/125340 v06263/503421/154230;v054\
    54/501342/125340 v06312/503421/154230;v05459/502431/152430 v06319/503421/154230;v07594/402531/\
    152403 v07841/413520/514203;v07607/402531/152403 v07801/413520/514203;v07601/402531/152403 v07\
    848/413520/514203;v07581/413520/514203 v07768/413520/514203;v07612/402531/152403 v07808/513420\
    /514230;v05616/502431/152430 v06550/503421/154230;v05588/502431/152430 v06515/503421/154230;v0\
    5511/502431/152430 v06424/503421/154230;v05623/502431/152430 v06564/503421/154230;v05630/50243\
    1/152430 v06571/503421/154230;v07678/402531/152403 v08041/413520/514203;v07691/402531/152403 v\
    08001/413520/514203;v07685/402531/152403 v08048/413520/514203;v07637/402531/152403 v07898/4135\
    20/514203;v07665/413520/514203 v07968/413520/514203;v07696/402531/152403 v08008/513420/514230"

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
    ";;;;;v04098 v04596;v04079 v04571;v04109 v04613;v05588 v06515;v05630 v06571;v05616 v06550;v0551\
    1 v06424;v05623 v06564;v05421 v06263;v05409 v06256;v05428 v06277;v05442 v06284;v07601 v07848;v\
    07612 v07808;v07594 v07841;v07581 v07768;v07607 v07801;v05588 v06515;v05581 v06508;v05504 v064\
    17;v05595 v06529;v05602 v06536;v07685 v08048;v07696 v08008;v07678 v08041;v07637 v07898;v07665 \
    v07968;v07691 v08001"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v04098/501423/124530 v04596/503412/145230;v04079/501432/125430 v04571/503421/154230;v0410\
    9/501432/125430 v04613/503421/154230;v05588/402531/152403 v06515/403521/154203;v05630/402531/1\
    52403 v06571/403521/154203;v05616/402531/152403 v06550/403521/154203;v05511/402531/152403 v064\
    24/403521/154203;v05623/402531/152403 v06564/403521/154203;v05421/501342/125340 v06263/503421/\
    154230;v05409/501342/125340 v06256/503421/154230;v05428/501342/125340 v06277/503421/154230;v05\
    442/501342/125340 v06284/503421/154230;v07601/402531/152403 v07848/413520/514203;v07612/502431\
    /152430 v07808/413520/514203;v07594/502431/152430 v07841/513420/514230;v07581/513420/514230 v0\
    7768/513420/514230;v07607/502431/152430 v07801/513420/514230;v05588/502431/152430 v06515/50342\
    1/154230;v05581/502431/152430 v06508/503421/154230;v05504/502431/152430 v06417/503421/154230;v\
    05595/502431/152430 v06529/503421/154230;v05602/502431/152430 v06536/503421/154230;v07685/4025\
    31/152403 v08048/413520/514203;v07696/502431/152430 v08008/413520/514203;v07678/502431/152430 \
    v08041/513420/514230;v07637/502431/152430 v07898/513420/514230;v07665/513420/514230 v07968/513\
    420/514230;v07691/502431/152430 v08001/513420/514230"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v04074 v04566;v04092 v04590;v05546 v06466;v05567 v06494;v05553 v06473;v05497 v06410;v055\
    60 v06487;v05421 v06221;v05416 v06214;v05428 v06235;v05435 v06242;v07570 v07828;v07581 v07794;\
    v07570 v07828;v07577 v07762;v07581 v07794;v05553 v06473;v05546 v06466;v05497 v06410;v05560 v06\
    487;v05567 v06494;v07654 v08028;v07665 v07994;v07654 v08028;v07631 v07892;v07661 v07962;v0766\
    5 v07994"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v04074/401523/124503 v04566/403512/145203;v04092/401523/124503 v04590/403512/145203;v055\
    46/402531/152403 v06466/403521/154203;v05567/402531/152403 v06494/403521/154203;v05553/402531/\
    152403 v06473/403521/154203;v05497/402531/152403 v06410/403521/154203;v05560/402531/152403 v06\
    487/403521/154203;v05421/502431/152430 v06221/503421/154230;v05416/501342/125340 v06214/503421\
    /154230;v05428/502431/152430 v06235/503421/154230;v05435/502431/152430 v06242/503421/154230;v0\
    7570/402531/152403 v07828/413520/514203;v07581/402531/152403 v07794/413520/514203;v07570/50243\
    1/152430 v07828/513420/514230;v07577/402531/152403 v07762/413520/514203;v07581/502431/152430 v\
    07794/513420/514230;v05553/502431/152430 v06473/503421/154230;v05546/502431/152430 v06466/5034\
    21/154230;v05497/502431/152430 v06410/503421/154230;v05560/502431/152430 v06487/503421/154230;\
    v05567/502431/152430 v06494/503421/154230;v07654/402531/152403 v08028/413520/514203;v07665/402\
    531/152403 v07994/413520/514203;v07654/502431/152430 v08028/513420/514230;v07631/402531/15240\
    3 v07892/413520/514203;v07661/402531/152403 v07962/413520/514203;v07665/502431/152430 v07994/5\
    13420/514230"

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
    ";;;;;;;v04122 v04637;v05609 v06543;v05672 v06641;v05637 v06578;v05532 v06452;v05658 v0662\
      7;v05459 v06326;v05435 v06291;v05471 v06375;v05485 v06389;v07616 v07854;v07616 v07815;v0\
      7616 v07854;v07588 v07775;v07616 v07815;v05637 v06578;v05609 v06543;v05532 v06452;v0565\
      8 v06627;v05672 v06641;v07700 v08054;v07700 v08015;v07700 v08054;v07644 v07905;v07672 v0\
      7975;v07700 v08015"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v04122/401523/124503 v04637/403512/145203;v05609/402531/152403 v06543/403521/15420\
      3;v05672/402531/152403 v06641/403521/154203;v05637/402531/152403 v06578/403521/154203;v0\
      5532/402531/152403 v06452/403521/154203;v05658/402531/152403 v06627/403521/154203;v05459\
      /501342/125340 v06326/503421/154230;v05435/501342/125340 v06291/503421/154230;v05471/501\
      342/125340 v06375/503421/154230;v05485/501342/125340 v06389/503421/154230;v07616/402531/\
      152403 v07854/413520/514203;v07616/413520/514203 v07815/413520/514203;v07616/502431/1524\
      30 v07854/513420/514230;v07588/413520/514203 v07775/413520/514203;v07616/513420/514230 v\
      07815/513420/514230;v05637/502431/152430 v06578/503421/154230;v05609/502431/152430 v0654\
      3/503421/154230;v05532/502431/152430 v06452/503421/154230;v05658/502431/152430 v06627/50\
      3421/154230;v05672/502431/152430 v06641/503421/154230;v07700/402531/152403 v08054/413520\
      /514203;v07700/413520/514203 v08015/413520/514203;v07700/502431/152430 v08054/513420/514\
      230;v07644/402531/152403 v07905/413520/514203;v07672/413520/514203 v07975/413520/514203;\
      v07700/513420/514230 v08015/513420/514230"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v08392 v08970;v08404 v08988;v08398 v08976;v08350 v08921;v08411 v08995;v09574 v09732;v0\
    9541 v09713;v09586 v09739;v09593 v09725;v10373 v10705;v10293 v10516;v10380 v10712;v10326 v1060\
    7;v10340 v10565;v09666 v10247;v09673 v10254;v09624 v10226;v09678 v10259;v09685 v10264;v10656 v\
    10891;v10502 v10811;v10663 v10898;v10446 v10766;v10551 v10844;v10593 v10858"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v08392/304512/145023 v08970/304512/145023;v08404/304521/154023 v08988/304521/154023;v0\
    8398/304512/145023 v08976/304512/145023;v08350/304521/154023 v08921/304521/154023;v08411/30452\
    1/154023 v08995/304521/154023;v09574/503412/145230 v09732/514302/415320;v09541/503412/145230 v\
    09713/514302/415320;v09586/503412/145230 v09739/514302/415320;v09593/503412/145230 v09725/4253\
    01/451302;v10373/314520/514023 v10705/325410/541032;v10293/314520/514023 v10516/325410/541032;\
    v10380/314520/514023 v10712/325410/541032;v10326/314520/514023 v10607/325410/541032;v10340/325\
    410/541032 v10565/325410/541032;v09666/403521/154203 v10247/403521/154203;v09673/503412/14523\
    0 v10254/503412/145230;v09624/403521/154203 v10226/403521/154203;v09678/403521/154203 v10259/4\
    03521/154203;v09685/403521/154203 v10264/403521/154203;v10656/314520/514023 v10891/314520/5140\
    23;v10502/314520/514023 v10811/314520/514023;v10663/314520/514023 v10898/314520/514023;v10446/\
    314520/514023 v10766/314520/514023;v10551/314520/514023 v10844/314520/514023;v10593/314520/514\
    023 v10858/325410/541032"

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
    ";;;;;;;;;v08452 v09062;v08424 v09014;v08378 v08956;v08458 v09068;v09581 v09699;v09553 v09692;v\
    09593 v09685;v09586 v09678;v10387 v10670;v10293 v10502;v10392 v10677;v10340 v10593;v10326 v105\
    51;v09699 v10271;v09685 v10264;v09659 v10240;v09725 v10264;v09739 v10259;v10670 v10905;v10516 \
    v10811;v10691 v10910;v10460 v10780;v10565 v10858;v10607 v10844"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v08452/304512/145023 v09062/304512/145023;v08424/304512/145023 v09014/304512/145\
      023;v08378/304521/154023 v08956/304521/154023;v08458/304512/145023 v09068/304512/145023;\
      v09581/503412/145230 v09699/425301/451302;v09553/503412/145230 v09692/425301/451302;v095\
      93/514302/415320 v09685/425301/451302;v09586/514302/415320 v09678/425301/451302;v10387/3\
      14520/514023 v10670/325410/541032;v10293/325410/541032 v10502/325410/541032;v10392/32541\
      0/541032 v10677/325410/541032;v10340/314520/514023 v10593/325410/541032;v10326/325410/54\
      1032 v10551/325410/541032;v09699/403521/154203 v10271/403521/154203;v09685/503412/14523\
      0 v10264/503412/145230;v09659/403521/154203 v10240/314520/514023;v09725/403521/154203 v1\
      0264/425301/451302;v09739/503412/145230 v10259/325410/541032;v10670/314520/514023 v10905\
      /314520/514023;v10516/314520/514023 v10811/325410/541032;v10691/314520/514023 v10910/325\
      410/541032;v10460/314520/514023 v10780/314520/514023;v10565/314520/514023 v10858/314520/\
      514023;v10607/314520/514023 v10844/325410/541032"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block216.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v08418 v09002;v08357 v08928;v08431 v09021;v09541 v09713;v09534 v09706;v09560 v09725;\
    v09567 v09720;v10380 v10712;v10300 v10523;v10399 v10719;v10333 v10614;v10347 v10572;v09673 v10\
    254;v09666 v10247;v09631 v10233;v09692 v10264;v09699 v10271;v10663 v10898;v10509 v10818;v1068\
    4 v10917;v10453 v10773;v10558 v10851;v10600 v10865"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v08418/304512/145023 v09002/304512/145023;v08357/304521/154023 v08928/304521/154023;\
    v08431/304521/154023 v09021/304521/154023;v09541/503412/145230 v09713/514302/415320;v09534/503\
    412/145230 v09706/514302/415320;v09560/503412/145230 v09725/514302/415320;v09567/503412/14523\
    0 v09720/514302/415320;v10380/314520/514023 v10712/325410/541032;v10300/314520/514023 v10523/3\
    25410/541032;v10399/314520/514023 v10719/325410/541032;v10333/314520/514023 v10614/325410/5410\
    32;v10347/325410/541032 v10572/325410/541032;v09673/503412/145230 v10254/503412/145230;v09666/\
    503412/145230 v10247/503412/145230;v09631/403521/154203 v10233/403521/154203;v09692/503412/145\
    230 v10264/314520/514023;v09699/503412/145230 v10271/503412/145230;v10663/314520/514023 v10898\
    /314520/514023;v10509/314520/514023 v10818/314520/514023;v10684/314520/514023 v10917/314520/51\
    4023;v10453/314520/514023 v10773/314520/514023;v10558/314520/514023 v10851/314520/514023;v1060\
    0/314520/514023 v10865/325410/541032"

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
    ";;;;;;;;;;;v08344 v08915;v08385 v08963;v09520 v09645;v09513 v09638;v09527 v09659;v09527 v\
      09652;v10359 v10642;v10288 v10495;v10366 v10649;v10319 v10586;v10319 v10544;v09631 v1023\
      3;v09624 v10226;v09619 v10221;v09652 v10240;v09659 v10240;v10628 v10877;v10495 v10806;v1\
      0635 v10884;v10439 v10759;v10544 v10837;v10586 v10837"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v08344/304512/145023 v08915/304512/145023;v08385/304512/145023 v08963/304512/1\
      45023;v09520/503412/145230 v09645/514302/415320;v09513/503412/145230 v09638/514302/41532\
      0;v09527/503412/145230 v09659/514302/415320;v09527/514302/415320 v09652/514302/415320;v1\
      0359/314520/514023 v10642/325410/541032;v10288/314520/514023 v10495/325410/541032;v10366\
      /314520/514023 v10649/325410/541032;v10319/314520/514023 v10586/325410/541032;v10319/325\
      410/541032 v10544/325410/541032;v09631/503412/145230 v10233/503412/145230;v09624/503412/\
      145230 v10226/503412/145230;v09619/503412/145230 v10221/503412/145230;v09652/503412/1452\
      30 v10240/503412/145230;v09659/503412/145230 v10240/514302/415320;v10628/314520/514023 v\
      10877/314520/514023;v10495/314520/514023 v10806/314520/514023;v10635/314520/514023 v1088\
      4/314520/514023;v10439/314520/514023 v10759/314520/514023;v10544/314520/514023 v10837/31\
      4520/514023;v10586/314520/514023 v10837/325410/541032"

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

end EN.Certificate.ReplayGluingRows.Block216.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block216 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block216



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block216.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block216.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block216.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block216.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block216.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block216.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block216.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block216.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block216
end
end
