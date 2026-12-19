/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block140.Flags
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
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block140.Rows024From000.Targets
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block095Matrix

/-! Check gluing witnesses and assemble the verified table for block 140. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock140.B0001 -/
section
/- ENReplay.Batches.GluingBlock140.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v08472 v09082;v09553 v09685;v09548 v09678;v09560 v09692;v09567 v09699;v09692 v1026\
    4;v09678 v10259;v09652 v10240;v09725 v10264;v09720 v10271;v10392 v10691;v10406 v10698;v10300 v\
    10509;v10333 v10558;v10347 v10600;v10677 v10910;v10698 v10924;v10467 v10787;v10523 v10818;v106\
    14 v10851;v10572 v10865"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v08472/035412/045132 v09082/035412/045132;v09553/153402/405231 v09685/153402/40523\
    1;v09548/054312/045321 v09678/153402/405231;v09560/153402/405231 v09692/153402/405231;v09567/1\
    53402/405231 v09699/153402/405231;v09692/045321/054312 v10264/153402/405231;v09678/054312/0453\
    21 v10259/054312/045321;v09652/045321/054312 v10240/045321/054312;v09725/054312/045321 v10264/\
    234510/540123;v09720/054312/045321 v10271/153402/405231;v10392/135420/504132 v10691/234510/540\
    123;v10406/135420/504132 v10698/234510/540123;v10300/234510/540123 v10509/234510/540123;v10333\
    /234510/540123 v10558/234510/540123;v10347/135420/504132 v10600/234510/540123;v10677/135420/50\
    4132 v10910/135420/504132;v10698/135420/504132 v10924/135420/504132;v10467/135420/504132 v1078\
    7/135420/504132;v10523/135420/504132 v10818/234510/540123;v10614/135420/504132 v10851/234510/5\
    40123;v10572/135420/504132 v10865/135420/504132"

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
    ";;;;;;;;;;;;;v07091 v08570;v07031 v08544;v07064 v08582;v07084 v08589;v08274 v08761;v08239 v087\
    19;v08239 v08670;v08279 v08775;v08284 v08782;v09792 v10044;v09785 v10037;v09785 v09939;v09754 \
    v09897;v09774 v09974;v10009 v10204;v09988 v10185;v09834 v10091;v09960 v10171;v09883 v10131;v09\
    925 v10157"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v07091/230145/230145 v08570/053412/045231;v07031/230145/230145 v08544/053412/0452\
    31;v07064/230154/230154 v08582/053421/054231;v07084/230154/230154 v08589/053421/054231;v08274/\
    051243/023541 v08761/053421/054231;v08239/051243/023541 v08719/053421/054231;v08239/053421/054\
    231 v08670/053421/054231;v08279/051243/023541 v08775/053421/054231;v08284/053421/054231 v08782\
    /053421/054231;v09792/153420/504231 v10044/243510/540213;v09785/420153/231504 v10037/243510/54\
    0213;v09785/243510/540213 v09939/243510/540213;v09754/153420/504231 v09897/243510/540213;v0977\
    4/153420/504231 v09974/243510/540213;v10009/153420/504231 v10204/153420/504231;v09988/153420/5\
    04231 v10185/153420/504231;v09834/153420/504231 v10091/153420/504231;v09960/153420/504231 v101\
    71/243510/540213;v09883/153420/504231 v10131/153420/504231;v09925/153420/504231 v10157/153420/\
    504231"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v07011 v08538;v07017 v08556;v07024 v08563;v08239 v08719;v08227 v08712;v08234 v08\
    663;v08246 v08733;v08260 v08740;v09785 v10037;v09758 v10030;v09781 v09932;v09747 v09890;v0977\
    0 v09967;v09988 v10185;v09981 v10178;v09827 v10084;v09953 v10164;v09876 v10124;v09918 v10150"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v07011/230145/230145 v08538/053412/045231;v07017/230154/230154 v08556/053421/054\
    231;v07024/230154/230154 v08563/053421/054231;v08239/051243/023541 v08719/053421/054231;v08227\
    /051243/023541 v08712/053421/054231;v08234/051243/023541 v08663/053421/054231;v08246/051243/02\
    3541 v08733/053421/054231;v08260/051243/023541 v08740/053421/054231;v09785/420153/231504 v1003\
    7/243510/540213;v09758/420153/231504 v10030/243510/540213;v09781/243510/540213 v09932/243510/5\
    40213;v09747/420153/231504 v09890/243510/540213;v09770/153420/504231 v09967/243510/540213;v099\
    88/153420/504231 v10185/153420/504231;v09981/153420/504231 v10178/153420/504231;v09827/153420/\
    504231 v10084/153420/504231;v09953/153420/504231 v10164/243510/540213;v09876/153420/504231 v10\
    124/153420/504231;v09918/153420/504231 v10150/153420/504231"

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
    ";;;;;;;;;;;;;;;v07044 v08630;v07057 v08636;v08284 v08789;v08253 v08747;v08260 v08698;v08301 v0\
    8852;v08320 v08873;v09774 v10002;v09765 v09995;v09770 v09918;v09747 v09876;v09781 v09953;v1001\
    6 v10197;v09995 v10192;v09841 v10098;v09967 v10150;v09890 v10124;v09932 v10164"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v07044/230145/230145 v08630/053412/045231;v07057/230145/230145 v08636/053412/04\
    5231;v08284/051243/023541 v08789/053421/054231;v08253/051243/023541 v08747/053421/054231;v0826\
    0/053421/054231 v08698/053421/054231;v08301/051243/023541 v08852/053421/054231;v08320/051243/0\
    23541 v08873/053421/054231;v09774/510243/213540 v10002/243510/540213;v09765/420153/231504 v099\
    95/243510/540213;v09770/243510/540213 v09918/243510/540213;v09747/510243/213540 v09876/243510/\
    540213;v09781/153420/504231 v09953/243510/540213;v10016/153420/504231 v10197/243510/540213;v09\
    995/153420/504231 v10192/153420/504231;v09841/153420/504231 v10098/153420/504231;v09967/153420\
    /504231 v10150/243510/540213;v09890/153420/504231 v10124/243510/540213;v09932/153420/504231 v1\
    0164/153420/504231"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v07078 v08650;v08291 v08796;v08267 v08754;v08267 v08705;v08308 v08859;v08325 v\
    08880;v09796 v10023;v09774 v10016;v09774 v09925;v09754 v09883;v09785 v09960;v10023 v10211;v100\
    02 v10197;v09848 v10105;v09974 v10157;v09897 v10131;v09939 v10171"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v07078/230145/230145 v08650/053412/045231;v08291/051243/023541 v08796/053421/0\
    54231;v08267/051243/023541 v08754/053421/054231;v08267/053421/054231 v08705/053421/054231;v083\
    08/051243/023541 v08859/053421/054231;v08325/053421/054231 v08880/053421/054231;v09796/153420/\
    504231 v10023/243510/540213;v09774/420153/231504 v10016/243510/540213;v09774/243510/540213 v09\
    925/243510/540213;v09754/243510/540213 v09883/243510/540213;v09785/153420/504231 v09960/243510\
    /540213;v10023/153420/504231 v10211/153420/504231;v10002/153420/504231 v10197/153420/504231;v0\
    9848/153420/504231 v10105/153420/504231;v09974/153420/504231 v10157/243510/540213;v09897/15342\
    0/504231 v10131/243510/540213;v09939/153420/504231 v10171/153420/504231"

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
    ";;;;;;;;;;;;;;;;;v08418 v09002;v08398 v08976;v08357 v08928;v08424 v09014;v08431 v09021;v10399 \
    v10719;v10380 v10712;v10347 v10572;v10300 v10523;v10333 v10614;v10684 v10917;v10663 v10898;v10\
    453 v10773;v10600 v10865;v10509 v10818;v10558 v10851"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v08418/053412/045231 v09002/053412/045231;v08398/053412/045231 v08976/053412/\
    045231;v08357/053421/054231 v08928/053421/054231;v08424/053421/054231 v09014/053421/054231;v08\
    431/053421/054231 v09021/053421/054231;v10399/153420/504231 v10719/243510/540213;v10380/153420\
    /504231 v10712/243510/540213;v10347/243510/540213 v10572/243510/540213;v10300/153420/504231 v1\
    0523/243510/540213;v10333/153420/504231 v10614/243510/540213;v10684/153420/504231 v10917/15342\
    0/504231;v10663/153420/504231 v10898/153420/504231;v10453/153420/504231 v10773/153420/504231;v\
    10600/153420/504231 v10865/243510/540213;v10509/153420/504231 v10818/153420/504231;v10558/1534\
    20/504231 v10851/153420/504231"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v08392 v08970;v08350 v08921;v08404 v08988;v08411 v08995;v10380 v10712;v1037\
    3 v10705;v10340 v10565;v10293 v10516;v10326 v10607;v10663 v10898;v10656 v10891;v10446 v10766;v\
    10593 v10858;v10502 v10811;v10551 v10844"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v08392/053412/045231 v08970/053412/045231;v08350/053421/054231 v08921/053421\
    /054231;v08404/053421/054231 v08988/053421/054231;v08411/053421/054231 v08995/053421/054231;v1\
    0380/153420/504231 v10712/243510/540213;v10373/153420/504231 v10705/243510/540213;v10340/24351\
    0/540213 v10565/243510/540213;v10293/153420/504231 v10516/243510/540213;v10326/153420/504231 v\
    10607/243510/540213;v10663/153420/504231 v10898/153420/504231;v10656/153420/504231 v10891/1534\
    20/504231;v10446/153420/504231 v10766/153420/504231;v10593/153420/504231 v10858/243510/540213;\
    v10502/153420/504231 v10811/153420/504231;v10551/153420/504231 v10844/153420/504231"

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
    ";;;;;;;;;;;;;;;;;;;v08344 v08915;v08378 v08956;v08385 v08963;v10366 v10649;v10359 v10642;v1031\
    9 v10544;v10288 v10495;v10319 v10586;v10635 v10884;v10628 v10877;v10439 v10759;v10586 v10837;v\
    10495 v10806;v10544 v10837"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v08344/053412/045231 v08915/053412/045231;v08378/053412/045231 v08956/\
      053412/045231;v08385/053412/045231 v08963/053412/045231;v10366/153420/504231 v10649/2435\
      10/540213;v10359/153420/504231 v10642/243510/540213;v10319/243510/540213 v10544/243510/5\
      40213;v10288/153420/504231 v10495/243510/540213;v10319/153420/504231 v10586/243510/54021\
      3;v10635/153420/504231 v10884/153420/504231;v10628/153420/504231 v10877/153420/504231;v1\
      0439/153420/504231 v10759/153420/504231;v10586/153420/504231 v10837/243510/540213;v10495\
      /153420/504231 v10806/153420/504231;v10544/153420/504231 v10837/153420/504231"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v08452 v09062;v08458 v09068;v10392 v10677;v10387 v10670;v10326 v10551;v102\
    93 v10502;v10340 v10593;v10691 v10910;v10670 v10905;v10460 v10780;v10607 v10844;v10516 v10811;\
    v10565 v10858"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v08452/053412/045231 v09062/053412/045231;v08458/053412/045231 v09068/0534\
    12/045231;v10392/243510/540213 v10677/243510/540213;v10387/153420/504231 v10670/243510/540213;\
    v10326/243510/540213 v10551/243510/540213;v10293/243510/540213 v10502/243510/540213;v10340/153\
    420/504231 v10593/243510/540213;v10691/153420/504231 v10910/243510/540213;v10670/153420/50423\
    1 v10905/153420/504231;v10460/153420/504231 v10780/153420/504231;v10607/153420/504231 v10844/2\
    43510/540213;v10516/153420/504231 v10811/243510/540213;v10565/153420/504231 v10858/153420/5042\
    31"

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
    ";;;;;;;;;;;;;;;;;;;;;v08472 v09082;v10406 v10698;v10392 v10691;v10333 v10558;v10300 v10509;v10\
    347 v10600;v10698 v10924;v10677 v10910;v10467 v10787;v10614 v10851;v10523 v10818;v10572 v10865"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v08472/053412/045231 v09082/053412/045231;v10406/153420/504231 v1069\
      8/243510/540213;v10392/153420/504231 v10691/243510/540213;v10333/243510/540213 v10558/24\
      3510/540213;v10300/243510/540213 v10509/243510/540213;v10347/153420/504231 v10600/243510\
      /540213;v10698/153420/504231 v10924/153420/504231;v10677/153420/504231 v10910/153420/504\
      231;v10467/153420/504231 v10787/153420/504231;v10614/153420/504231 v10851/243510/540213;\
      v10523/153420/504231 v10818/243510/540213;v10572/153420/504231 v10865/153420/504231"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v10956 v11065;v10962 v11071;v10939 v11033;v10949 v11040;v10967 v11058;v1\
    1243 v11468;v11250 v11475;v11108 v11333;v11156 v11381;v11163 v11388;v11189 v11414"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v10956/501234/123450 v11065/234501/450123;v10962/501234/123450 v11071/23\
    4501/450123;v10939/501243/123540 v11033/234510/540123;v10949/510243/213540 v11040/243510/54021\
    3;v10967/501243/123540 v11058/234510/540123;v11243/234510/540123 v11468/234510/540123;v11250/2\
    34510/540123 v11475/234510/540123;v11108/234510/540123 v11333/234510/540123;v11156/234510/5401\
    23 v11381/234510/540123;v11163/243510/540213 v11388/243510/540213;v11189/234510/540123 v11414/\
    234510/540123"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v10956 v11065;v10949 v11040;v10939 v11033;v10967 v11058;v11250 v11475;v\
    11243 v11468;v11108 v11333;v11163 v11388;v11156 v11381;v11189 v11414"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v10956/510234/213450 v11065/243501/450213;v10949/501243/123540 v11040/2\
    34510/540123;v10939/510243/213540 v11033/243510/540213;v10967/510243/213540 v11058/243510/5402\
    13;v11250/234510/540123 v11475/234510/540123;v11243/243510/540213 v11468/243510/540213;v11108/\
    243510/540213 v11333/243510/540213;v11163/234510/540123 v11388/234510/540123;v11156/243510/540\
    213 v11381/243510/540213;v11189/243510/540213 v11414/243510/540213"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock140.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v10933 v11015;v10946 v11021;v10949 v11026;v11216 v11441;v11223 v11448;\
    v11095 v11320;v11135 v11360;v11142 v11367;v11176 v11401"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v10933/501234/123450 v11015/234501/450123;v10946/501234/123450 v11021/\
    234501/450123;v10949/234501/450123 v11026/234501/450123;v11216/234510/540123 v11441/234510/540\
    123;v11223/234510/540123 v11448/234510/540123;v11095/234510/540123 v11320/234510/540123;v11135\
    /234510/540123 v11360/234510/540123;v11142/243510/540213 v11367/243510/540213;v11176/234510/54\
    0123 v11401/234510/540123"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v10933 v11015;v10949 v11026;v11223 v11448;v11216 v11441;v11095 v\
      11320;v11142 v11367;v11135 v11360;v11176 v11401"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v10933/510234/213450 v11015/243501/450213;v10949/243501/450213 v11026\
    /243501/450213;v11223/243510/540213 v11448/243510/540213;v11216/243510/540213 v11441/243510/54\
    0213;v11095/243510/540213 v11320/243510/540213;v11142/234510/540123 v11367/234510/540123;v1113\
    5/243510/540213 v11360/243510/540213;v11176/243510/540213 v11401/243510/540213"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v10962 v11053;v11236 v11461;v11236 v11461;v11102 v11327;v11149 v1137\
    4;v11149 v11374;v11183 v11408"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v10962/234501/450123 v11053/234501/450123;v11236/234510/540123 v1146\
    1/234510/540123;v11236/243510/540213 v11461/243510/540213;v11102/234510/540123 v11327/234510/5\
    40123;v11149/234510/540123 v11374/234510/540123;v11149/243510/540213 v11374/243510/540213;v111\
    83/234510/540123 v11408/234510/540123"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11601 v11756;v11518 v11673;v11563 v11718;v11570 v117\
    25;v11588 v11743"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/234501/450123 v11750/234501/450123;v11601/234501/450123 v117\
    56/234501/450123;v11518/234510/540123 v11673/234510/540123;v11563/234510/540123 v11718/234510/\
    540123;v11570/243510/540213 v11725/243510/540213;v11588/234510/540123 v11743/234510/540123"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11518 v11673;v11570 v11725;v11563 v11718;v11588 v11\
    743"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/243501/450213 v11750/243501/450213;v11518/243510/540213 v11\
    673/243510/540213;v11570/234510/540123 v11725/234510/540123;v11563/243510/540213 v11718/243510\
    /540213;v11588/243510/540213 v11743/243510/540213"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655;v11505 v11660;v11505 v11660;v11512 v11667"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/234501/450123 v11655/234501/450123;v11505/234501/450123 v1\
    1660/234501/450123;v11505/243501/450213 v11660/243501/450213;v11512/234501/450123 v11667/23450\
    1/450123"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11551 v11706;v11556 v11711"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/234501/450123 v11700/234501/450123;v11551/234501/450123 v\
    11706/234501/450123;v11556/234501/450123 v11711/234501/450123"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11556 v11711"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/243501/450213 v11700/243501/450213;v11556/243501/450213 \
    v11711/243501/450213"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/234501/450123 v11738/234501/450123"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows032From000
end
end
end
end

/- ENReplay.Batches.GluingBlock140.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v04098 v04596;v04104 v04602;v04079 v04571;v04109 v04613;v05409 v06256;v05421 v06263;v05442 v06\
    284;v05428 v06277;v05581 v06508;v05588 v06515;v05504 v06417;v05602 v06536;v05595 v06529;v0544\
    9 v06298;v05421 v06263;v05459 v06319;v05454 v06312;v05616 v06550;v05588 v06515;v05511 v06424;v\
    05630 v06571;v05623 v06564;v07594 v07841;v07601 v07848;v07607 v07801;v07612 v07808;v07581 v077\
    68;v07678 v08041;v07685 v08048;v07637 v07898;v07691 v08001;v07696 v08008;v07665 v07968"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v04098/045123/034512 v04596/045312/045312;v04104/045123/034512 v04602/045312/045312;v04079/045\
    132/035412 v04571/045321/054312;v04109/045132/035412 v04613/045321/054312;v05409/035142/03514\
    2 v06256/045321/054312;v05421/035142/035142 v06263/045321/054312;v05442/035142/035142 v06284/0\
    45321/054312;v05428/035142/035142 v06277/045321/054312;v05581/045231/053412 v06508/045321/0543\
    12;v05588/045231/053412 v06515/045321/054312;v05504/045231/053412 v06417/045321/054312;v05602/\
    045231/053412 v06536/045321/054312;v05595/045231/053412 v06529/045321/054312;v05449/053142/035\
    241 v06298/054321/054321;v05421/053142/035241 v06263/054321/054321;v05459/054231/053421 v06319\
    /054321/054321;v05454/053142/035241 v06312/054321/054321;v05616/054231/053421 v06550/054321/05\
    4321;v05588/054231/053421 v06515/054321/054321;v05511/054231/053421 v06424/054321/054321;v0563\
    0/054231/053421 v06571/054321/054321;v05623/054231/053421 v06564/054321/054321;v07594/045231/0\
    53412 v07841/145320/504312;v07601/045231/053412 v07848/145320/504312;v07607/045231/053412 v078\
    01/145320/504312;v07612/045231/053412 v07808/154320/504321;v07581/145320/504312 v07768/145320/\
    504312;v07678/045231/053412 v08041/145320/504312;v07685/045231/053412 v08048/145320/504312;v07\
    637/045231/053412 v07898/145320/504312;v07691/045231/053412 v08001/145320/504312;v07696/045231\
    /053412 v08008/154320/504321;v07665/145320/504312 v07968/145320/504312"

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
    ";v04098 v04596;v04079 v04571;v04109 v04613;v05421 v06263;v05449 v06298;v05459 v06319;v05454 v0\
    6312;v05588 v06515;v05616 v06550;v05511 v06424;v05630 v06571;v05623 v06564;v05421 v06263;v0540\
    9 v06256;v05442 v06284;v05428 v06277;v05588 v06515;v05581 v06508;v05504 v06417;v05602 v06536;v\
    05595 v06529;v07601 v07848;v07594 v07841;v07612 v07808;v07607 v07801;v07581 v07768;v07685 v080\
    48;v07678 v08041;v07637 v07898;v07696 v08008;v07691 v08001;v07665 v07968"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v04098/054123/034521 v04596/054312/045321;v04079/054132/035421 v04571/054321/054321;v04109/05\
    4132/035421 v04613/054321/054321;v05421/035142/035142 v06263/045321/054312;v05449/035142/03514\
    2 v06298/045321/054312;v05459/045231/053412 v06319/045321/054312;v05454/035142/035142 v06312/0\
    45321/054312;v05588/045231/053412 v06515/045321/054312;v05616/045231/053412 v06550/045321/0543\
    12;v05511/045231/053412 v06424/045321/054312;v05630/045231/053412 v06571/045321/054312;v05623/\
    045231/053412 v06564/045321/054312;v05421/053142/035241 v06263/054321/054321;v05409/053142/035\
    241 v06256/054321/054321;v05442/053142/035241 v06284/054321/054321;v05428/053142/035241 v06277\
    /054321/054321;v05588/054231/053421 v06515/054321/054321;v05581/054231/053421 v06508/054321/05\
    4321;v05504/054231/053421 v06417/054321/054321;v05602/054231/053421 v06536/054321/054321;v0559\
    5/054231/053421 v06529/054321/054321;v07601/045231/053412 v07848/145320/504312;v07594/054231/0\
    53421 v07841/154320/504321;v07612/054231/053421 v07808/145320/504312;v07607/054231/053421 v078\
    01/154320/504321;v07581/154320/504321 v07768/154320/504321;v07685/045231/053412 v08048/145320/\
    504312;v07678/054231/053421 v08041/154320/504321;v07637/054231/053421 v07898/154320/504321;v07\
    696/054231/053421 v08008/145320/504312;v07691/054231/053421 v08001/154320/504321;v07665/154320\
    /504321 v07968/154320/504321"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v04074 v04566;v04092 v04590;v05416 v06214;v05421 v06221;v05435 v06242;v05428 v06235;v05546 v\
    06466;v05553 v06473;v05497 v06410;v05567 v06494;v05560 v06487;v05421 v06221;v05416 v06214;v054\
    35 v06242;v05428 v06235;v05553 v06473;v05546 v06466;v05497 v06410;v05567 v06494;v05560 v06487;\
    v07570 v07828;v07570 v07828;v07581 v07794;v07581 v07794;v07577 v07762;v07654 v08028;v07654 v08\
    028;v07631 v07892;v07665 v07994;v07665 v07994;v07661 v07962"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v04074/045123/034512 v04566/045312/045312;v04092/045123/034512 v04590/045312/045312;v05416/0\
    35142/035142 v06214/045321/054312;v05421/045231/053412 v06221/045321/054312;v05435/045231/0534\
    12 v06242/045321/054312;v05428/045231/053412 v06235/045321/054312;v05546/045231/053412 v06466/\
    045321/054312;v05553/045231/053412 v06473/045321/054312;v05497/045231/053412 v06410/045321/054\
    312;v05567/045231/053412 v06494/045321/054312;v05560/045231/053412 v06487/045321/054312;v05421\
    /054231/053421 v06221/054321/054321;v05416/053142/035241 v06214/054321/054321;v05435/054231/05\
    3421 v06242/054321/054321;v05428/054231/053421 v06235/054321/054321;v05553/054231/053421 v0647\
    3/054321/054321;v05546/054231/053421 v06466/054321/054321;v05497/054231/053421 v06410/054321/0\
    54321;v05567/054231/053421 v06494/054321/054321;v05560/054231/053421 v06487/054321/054321;v075\
    70/045231/053412 v07828/145320/504312;v07570/054231/053421 v07828/154320/504321;v07581/045231/\
    053412 v07794/145320/504312;v07581/054231/053421 v07794/154320/504321;v07577/045231/053412 v07\
    762/145320/504312;v07654/045231/053412 v08028/145320/504312;v07654/054231/053421 v08028/154320\
    /504321;v07631/045231/053412 v07892/145320/504312;v07665/045231/053412 v07994/145320/504312;v0\
    7665/054231/053421 v07994/154320/504321;v07661/045231/053412 v07962/145320/504312"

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
    ";;;v04122 v04637;v05435 v06291;v05459 v06326;v05485 v06389;v05471 v06375;v05609 v06543;v0\
      5637 v06578;v05532 v06452;v05672 v06641;v05658 v06627;v05459 v06326;v05435 v06291;v0548\
      5 v06389;v05471 v06375;v05637 v06578;v05609 v06543;v05532 v06452;v05672 v06641;v05658 v0\
      6627;v07616 v07854;v07616 v07854;v07616 v07815;v07616 v07815;v07588 v07775;v07700 v08054\
      \x3bv07700 v08054;v07644 v07905;v07700 v08015;v07700 v08015;v07672 v07975"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v04122/045123/034512 v04637/045312/045312;v05435/035142/035142 v06291/045321/054312;v05459/\
    035142/035142 v06326/045321/054312;v05485/035142/035142 v06389/045321/054312;v05471/035142/035\
    142 v06375/045321/054312;v05609/045231/053412 v06543/045321/054312;v05637/045231/053412 v06578\
    /045321/054312;v05532/045231/053412 v06452/045321/054312;v05672/045231/053412 v06641/045321/05\
    4312;v05658/045231/053412 v06627/045321/054312;v05459/053142/035241 v06326/054321/054321;v0543\
    5/053142/035241 v06291/054321/054321;v05485/053142/035241 v06389/054321/054321;v05471/053142/0\
    35241 v06375/054321/054321;v05637/054231/053421 v06578/054321/054321;v05609/054231/053421 v065\
    43/054321/054321;v05532/054231/053421 v06452/054321/054321;v05672/054231/053421 v06641/054321/\
    054321;v05658/054231/053421 v06627/054321/054321;v07616/045231/053412 v07854/145320/504312;v07\
    616/054231/053421 v07854/154320/504321;v07616/145320/504312 v07815/145320/504312;v07616/154320\
    /504321 v07815/154320/504321;v07588/145320/504312 v07775/145320/504312;v07700/045231/053412 v0\
    8054/145320/504312;v07700/054231/053421 v08054/154320/504321;v07644/045231/053412 v07905/14532\
    0/504312;v07700/145320/504312 v08015/145320/504312;v07700/154320/504321 v08015/154320/504321;v\
    07672/145320/504312 v07975/145320/504312"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v07011 v08538;v07031 v08544;v07017 v08556;v07024 v08563;v08227 v08712;v08239 v08719;v0823\
    4 v08663;v08246 v08733;v08260 v08740;v09492 v09600;v09496 v09607;v09504 v09560;v09501 v09586;v\
    09534 v09706;v09541 v09713;v09513 v09638;v09553 v09692;v09548 v09678;v09758 v10030;v09785 v100\
    37;v09747 v09890;v09781 v09932;v09770 v09967;v09981 v10178;v09988 v10185;v09827 v10084;v09876 \
    v10124;v09953 v10164;v09918 v10150"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v07011/203145/130245 v08538/035412/045132;v07031/203145/130245 v08544/035412/045132;v07017\
    /203154/130254 v08556/035421/054132;v07024/203154/130254 v08563/035421/054132;v08227/015243/01\
    3542 v08712/035421/054132;v08239/015243/013542 v08719/035421/054132;v08234/015243/013542 v0866\
    3/035421/054132;v08246/015243/013542 v08733/035421/054132;v08260/015243/013542 v08740/035421/0\
    54132;v09492/402153/132504 v09600/234510/540123;v09496/054312/045321 v09607/243501/450213;v095\
    04/510234/213450 v09560/234510/540123;v09501/312054/312054 v09586/234510/540123;v09534/045321/\
    054312 v09706/135420/504132;v09541/045321/054312 v09713/135420/504132;v09513/045321/054312 v09\
    638/135420/504132;v09553/045321/054312 v09692/234510/540123;v09548/045321/054312 v09678/135420\
    /504132;v09758/402153/132504 v10030/234510/540123;v09785/402153/132504 v10037/234510/540123;v0\
    9747/402153/132504 v09890/234510/540123;v09781/234510/540123 v09932/234510/540123;v09770/13542\
    0/504132 v09967/234510/540123;v09981/135420/504132 v10178/135420/504132;v09988/135420/504132 v\
    10185/135420/504132;v09827/135420/504132 v10084/135420/504132;v09876/135420/504132 v10124/1354\
    20/504132;v09953/135420/504132 v10164/234510/540123;v09918/135420/504132 v10150/135420/504132"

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
    ";;;;;v07091 v08570;v07064 v08582;v07084 v08589;v08239 v08719;v08274 v08761;v08239 v08670;v0827\
    9 v08775;v08284 v08782;v09496 v09607;v09492 v09600;v09496 v09567;v09504 v09593;v09541 v09713;v\
    09574 v09732;v09520 v09645;v09581 v09699;v09553 v09685;v09785 v10037;v09792 v10044;v09754 v098\
    97;v09785 v09939;v09774 v09974;v09988 v10185;v10009 v10204;v09834 v10091;v09883 v10131;v09960 \
    v10171;v09925 v10157"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v07091/203145/130245 v08570/035412/045132;v07064/203154/130254 v08582/035421/054132;v0708\
    4/203154/130254 v08589/035421/054132;v08239/015243/013542 v08719/035421/054132;v08274/015243/0\
    13542 v08761/035421/054132;v08239/035421/054132 v08670/035421/054132;v08279/015243/013542 v087\
    75/035421/054132;v08284/035421/054132 v08782/035421/054132;v09496/054312/045321 v09607/243501/\
    450213;v09492/420135/231405 v09600/243501/450213;v09496/420135/231405 v09567/234510/540123;v09\
    504/420135/231405 v09593/234510/540123;v09541/045321/054312 v09713/135420/504132;v09574/045321\
    /054312 v09732/135420/504132;v09520/045321/054312 v09645/135420/504132;v09581/045321/054312 v0\
    9699/234510/540123;v09553/135420/504132 v09685/135420/504132;v09785/402153/132504 v10037/23451\
    0/540123;v09792/135420/504132 v10044/234510/540123;v09754/135420/504132 v09897/234510/540123;v\
    09785/234510/540123 v09939/234510/540123;v09774/135420/504132 v09974/234510/540123;v09988/1354\
    20/504132 v10185/135420/504132;v10009/135420/504132 v10204/135420/504132;v09834/135420/504132 \
    v10091/135420/504132;v09883/135420/504132 v10131/135420/504132;v09960/135420/504132 v10171/234\
    510/540123;v09925/135420/504132 v10157/135420/504132"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v07044 v08630;v07057 v08636;v08253 v08747;v08284 v08789;v08260 v08698;v08301 v08852;v083\
    20 v08873;v09496 v09567;v09504 v09560;v09501 v09548;v09504 v09553;v09567 v09720;v09593 v09725;\
    v09527 v09652;v09586 v09678;v09560 v09692;v09765 v09995;v09774 v10002;v09747 v09876;v09770 v09\
    918;v09781 v09953;v09995 v10192;v10016 v10197;v09841 v10098;v09890 v10124;v09967 v10150;v0993\
    2 v10164"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v07044/203145/130245 v08630/035412/045132;v07057/203145/130245 v08636/035412/045132;v082\
    53/015243/013542 v08747/035421/054132;v08284/015243/013542 v08789/035421/054132;v08260/035421/\
    054132 v08698/035421/054132;v08301/015243/013542 v08852/035421/054132;v08320/015243/013542 v08\
    873/035421/054132;v09496/402153/132504 v09567/243501/450213;v09504/501243/123540 v09560/243501\
    /450213;v09501/501243/123540 v09548/243501/450213;v09504/312054/312054 v09553/243501/450213;v0\
    9567/045321/054312 v09720/135420/504132;v09593/045321/054312 v09725/234510/540123;v09527/13542\
    0/504132 v09652/135420/504132;v09586/135420/504132 v09678/234510/540123;v09560/135420/504132 v\
    09692/135420/504132;v09765/402153/132504 v09995/234510/540123;v09774/501243/123540 v10002/2345\
    10/540123;v09747/501243/123540 v09876/234510/540123;v09770/234510/540123 v09918/234510/540123;\
    v09781/135420/504132 v09953/234510/540123;v09995/135420/504132 v10192/135420/504132;v10016/135\
    420/504132 v10197/234510/540123;v09841/135420/504132 v10098/135420/504132;v09890/135420/50413\
    2 v10124/234510/540123;v09967/135420/504132 v10150/234510/540123;v09932/135420/504132 v10164/1\
    35420/504132"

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
    ";;;;;;;v07078 v08650;v08267 v08754;v08291 v08796;v08267 v08705;v08308 v08859;v08325 v0888\
      0;v09504 v09593;v09501 v09586;v09504 v09553;v09496 v09581;v09560 v09725;v09586 v09739;v0\
      9527 v09659;v09593 v09685;v09567 v09699;v09774 v10016;v09796 v10023;v09754 v09883;v0977\
      4 v09925;v09785 v09960;v10002 v10197;v10023 v10211;v09848 v10105;v09897 v10131;v09974 v1\
      0157;v09939 v10171"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v07078/203145/130245 v08650/035412/045132;v08267/015243/013542 v08754/035421/05413\
      2;v08291/015243/013542 v08796/035421/054132;v08267/035421/054132 v08705/035421/054132;v0\
      8308/015243/013542 v08859/035421/054132;v08325/035421/054132 v08880/035421/054132;v09504\
      /402153/132504 v09593/243501/450213;v09501/321045/321045 v09586/243501/450213;v09504/321\
      045/321045 v09553/234510/540123;v09496/321045/321045 v09581/243501/450213;v09560/045321/\
      054312 v09725/135420/504132;v09586/045321/054312 v09739/135420/504132;v09527/045321/0543\
      12 v09659/135420/504132;v09593/135420/504132 v09685/234510/540123;v09567/135420/504132 v\
      09699/135420/504132;v09774/402153/132504 v10016/234510/540123;v09796/135420/504132 v1002\
      3/234510/540123;v09754/234510/540123 v09883/234510/540123;v09774/234510/540123 v09925/23\
      4510/540123;v09785/135420/504132 v09960/234510/540123;v10002/135420/504132 v10197/135420\
      /504132;v10023/135420/504132 v10211/135420/504132;v09848/135420/504132 v10105/135420/504\
      132;v09897/135420/504132 v10131/234510/540123;v09974/135420/504132 v10157/234510/540123;\
      v09939/135420/504132 v10171/135420/504132"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v08392 v08970;v08398 v08976;v08350 v08921;v08404 v08988;v08411 v08995;v09574 v09732;v0\
    9541 v09713;v09593 v09725;v09586 v09739;v09666 v10247;v09673 v10254;v09624 v10226;v09685 v1026\
    4;v09678 v10259;v10373 v10705;v10380 v10712;v10293 v10516;v10340 v10565;v10326 v10607;v10656 v\
    10891;v10663 v10898;v10446 v10766;v10502 v10811;v10593 v10858;v10551 v10844"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v08392/035412/045132 v08970/035412/045132;v08398/035412/045132 v08976/035412/045132;v0\
    8350/035421/054132 v08921/035421/054132;v08404/035421/054132 v08988/035421/054132;v08411/03542\
    1/054132 v08995/035421/054132;v09574/054312/045321 v09732/153402/405231;v09541/054312/045321 v\
    09713/153402/405231;v09593/054312/045321 v09725/243501/450213;v09586/054312/045321 v09739/1534\
    02/405231;v09666/045321/054312 v10247/045321/054312;v09673/054312/045321 v10254/054312/045321;\
    v09624/045321/054312 v10226/045321/054312;v09685/045321/054312 v10264/045321/054312;v09678/045\
    321/054312 v10259/045321/054312;v10373/135420/504132 v10705/234510/540123;v10380/135420/50413\
    2 v10712/234510/540123;v10293/135420/504132 v10516/234510/540123;v10340/234510/540123 v10565/2\
    34510/540123;v10326/135420/504132 v10607/234510/540123;v10656/135420/504132 v10891/135420/5041\
    32;v10663/135420/504132 v10898/135420/504132;v10446/135420/504132 v10766/135420/504132;v10502/\
    135420/504132 v10811/135420/504132;v10593/135420/504132 v10858/234510/540123;v10551/135420/504\
    132 v10844/135420/504132"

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
    ";;;;;;;;;v08418 v09002;v08357 v08928;v08424 v09014;v08431 v09021;v09541 v09713;v09534 v09706;v\
    09567 v09720;v09560 v09725;v09673 v10254;v09666 v10247;v09631 v10233;v09699 v10271;v09692 v102\
    64;v10380 v10712;v10399 v10719;v10300 v10523;v10347 v10572;v10333 v10614;v10663 v10898;v10684 \
    v10917;v10453 v10773;v10509 v10818;v10600 v10865;v10558 v10851"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v08418/035412/045132 v09002/035412/045132;v08357/035421/054132 v08928/035421/054\
      132;v08424/035421/054132 v09014/035421/054132;v08431/035421/054132 v09021/035421/054132;\
      v09541/054312/045321 v09713/153402/405231;v09534/054312/045321 v09706/153402/405231;v095\
      67/054312/045321 v09720/153402/405231;v09560/054312/045321 v09725/153402/405231;v09673/0\
      54312/045321 v10254/054312/045321;v09666/054312/045321 v10247/054312/045321;v09631/04532\
      1/054312 v10233/045321/054312;v09699/054312/045321 v10271/054312/045321;v09692/054312/04\
      5321 v10264/135420/504132;v10380/135420/504132 v10712/234510/540123;v10399/135420/50413\
      2 v10719/234510/540123;v10300/135420/504132 v10523/234510/540123;v10347/234510/540123 v1\
      0572/234510/540123;v10333/135420/504132 v10614/234510/540123;v10663/135420/504132 v10898\
      /135420/504132;v10684/135420/504132 v10917/135420/504132;v10453/135420/504132 v10773/135\
      420/504132;v10509/135420/504132 v10818/135420/504132;v10600/135420/504132 v10865/234510/\
      540123;v10558/135420/504132 v10851/135420/504132"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block140.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v08344 v08915;v08378 v08956;v08385 v08963;v09520 v09645;v09513 v09638;v09527 v09652;\
    v09527 v09659;v09631 v10233;v09624 v10226;v09619 v10221;v09659 v10240;v09652 v10240;v10359 v10\
    642;v10366 v10649;v10288 v10495;v10319 v10544;v10319 v10586;v10628 v10877;v10635 v10884;v1043\
    9 v10759;v10495 v10806;v10586 v10837;v10544 v10837"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v08344/035412/045132 v08915/035412/045132;v08378/035412/045132 v08956/035412/045132;\
    v08385/035412/045132 v08963/035412/045132;v09520/054312/045321 v09645/153402/405231;v09513/054\
    312/045321 v09638/153402/405231;v09527/153402/405231 v09652/153402/405231;v09527/054312/04532\
    1 v09659/153402/405231;v09631/054312/045321 v10233/054312/045321;v09624/054312/045321 v10226/0\
    54312/045321;v09619/054312/045321 v10221/054312/045321;v09659/054312/045321 v10240/153402/4052\
    31;v09652/054312/045321 v10240/054312/045321;v10359/135420/504132 v10642/234510/540123;v10366/\
    135420/504132 v10649/234510/540123;v10288/135420/504132 v10495/234510/540123;v10319/234510/540\
    123 v10544/234510/540123;v10319/135420/504132 v10586/234510/540123;v10628/135420/504132 v10877\
    /135420/504132;v10635/135420/504132 v10884/135420/504132;v10439/135420/504132 v10759/135420/50\
    4132;v10495/135420/504132 v10806/135420/504132;v10586/135420/504132 v10837/234510/540123;v1054\
    4/135420/504132 v10837/135420/504132"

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
    ";;;;;;;;;;;v08452 v09062;v08458 v09068;v09581 v09699;v09553 v09692;v09586 v09678;v09593 v\
      09685;v09699 v10271;v09685 v10264;v09659 v10240;v09739 v10259;v09725 v10264;v10387 v1067\
      0;v10392 v10677;v10293 v10502;v10326 v10551;v10340 v10593;v10670 v10905;v10691 v10910;v1\
      0460 v10780;v10516 v10811;v10607 v10844;v10565 v10858"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v08452/035412/045132 v09062/035412/045132;v08458/035412/045132 v09068/035412/0\
      45132;v09581/054312/045321 v09699/243501/450213;v09553/054312/045321 v09692/243501/45021\
      3;v09586/153402/405231 v09678/243501/450213;v09593/153402/405231 v09685/243501/450213;v0\
      9699/045321/054312 v10271/045321/054312;v09685/054312/045321 v10264/054312/045321;v09659\
      /045321/054312 v10240/135420/504132;v09739/054312/045321 v10259/234510/540123;v09725/045\
      321/054312 v10264/243501/450213;v10387/135420/504132 v10670/234510/540123;v10392/234510/\
      540123 v10677/234510/540123;v10293/234510/540123 v10502/234510/540123;v10326/234510/5401\
      23 v10551/234510/540123;v10340/135420/504132 v10593/234510/540123;v10670/135420/504132 v\
      10905/135420/504132;v10691/135420/504132 v10910/234510/540123;v10460/135420/504132 v1078\
      0/135420/504132;v10516/135420/504132 v10811/234510/540123;v10607/135420/504132 v10844/23\
      4510/540123;v10565/135420/504132 v10858/135420/504132"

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

end EN.Certificate.ReplayGluingRows.Block140.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block140 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block140



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block140.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block140.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block140.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block140.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block140.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block140.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block140.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block140.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block140
end
end
