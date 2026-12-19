/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block232.Flags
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
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block241Matrix

/-! Check gluing witnesses and assemble the verified table for block 241. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock241.B0001 -/
section
/- ENReplay.Batches.GluingBlock241.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v08452 v09062;v09593 v09685;v09581 v09699;v09553 v09692;v09586 v09678;v09725 v1026\
    4;v09699 v10271;v09685 v10264;v09659 v10240;v09739 v10259;v10340 v10593;v10387 v10670;v10392 v\
    10677;v10293 v10502;v10326 v10551;v10565 v10858;v10670 v10905;v10691 v10910;v10460 v10780;v105\
    16 v10811;v10607 v10844"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v08452/403512/145203 v09062/403512/145203;v09593/415302/415302 v09685/524301/45132\
    0;v09581/305412/145032 v09699/524301/451320;v09553/305412/145032 v09692/524301/451320;v09586/4\
    15302/415302 v09678/524301/451320;v09725/304521/154023 v10264/524301/451320;v09699/304521/1540\
    23 v10271/304521/154023;v09685/305412/145032 v10264/305412/145032;v09659/304521/154023 v10240/\
    413520/514203;v09739/305412/145032 v10259/523410/541230;v10340/413520/514203 v10593/523410/541\
    230;v10387/413520/514203 v10670/523410/541230;v10392/523410/541230 v10677/523410/541230;v10293\
    /523410/541230 v10502/523410/541230;v10326/523410/541230 v10551/523410/541230;v10565/413520/51\
    4203 v10858/413520/514203;v10670/413520/514203 v10905/413520/514203;v10691/413520/514203 v1091\
    0/523410/541230;v10460/413520/514203 v10780/413520/514203;v10516/413520/514203 v10811/523410/5\
    41230;v10607/413520/514203 v10844/523410/541230"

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
    ";;;;;;;;;;;;;v07078 v08650;v07084 v08589;v07024 v08563;v07057 v08636;v08325 v08880;v08291 v087\
    96;v08267 v08754;v08267 v08705;v08308 v08859;v09785 v09960;v09796 v10023;v09774 v10016;v09774 \
    v09925;v09754 v09883;v09939 v10171;v10023 v10211;v10002 v10197;v09848 v10105;v09974 v10157;v09\
    897 v10131"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v07078/123045/301245 v08650/405312/145302;v07084/123045/301245 v08589/405312/1453\
    02;v07024/123045/301245 v08563/405312/145302;v07057/123054/301254 v08636/405321/154302;v08325/\
    405321/154302 v08880/405321/154302;v08291/205143/130542 v08796/405321/154302;v08267/205143/130\
    542 v08754/405321/154302;v08267/405321/154302 v08705/405321/154302;v08308/205143/130542 v08859\
    /405321/154302;v09785/415320/514302 v09960/524310/541320;v09796/415320/514302 v10023/524310/54\
    1320;v09774/142053/302514 v10016/524310/541320;v09774/524310/541320 v09925/524310/541320;v0975\
    4/524310/541320 v09883/524310/541320;v09939/415320/514302 v10171/415320/514302;v10023/415320/5\
    14302 v10211/415320/514302;v10002/415320/514302 v10197/415320/514302;v09848/415320/514302 v101\
    05/415320/514302;v09974/415320/514302 v10157/524310/541320;v09897/415320/514302 v10131/524310/\
    541320"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v07091 v08570;v07031 v08544;v07064 v08582;v08284 v08782;v08274 v08761;v08239 v08\
    719;v08239 v08670;v08279 v08775;v09774 v09974;v09792 v10044;v09785 v10037;v09785 v09939;v0975\
    4 v09897;v09925 v10157;v10009 v10204;v09988 v10185;v09834 v10091;v09960 v10171;v09883 v10131"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v07091/123045/301245 v08570/405312/145302;v07031/123045/301245 v08544/405312/145\
    302;v07064/123054/301254 v08582/405321/154302;v08284/405321/154302 v08782/405321/154302;v08274\
    /205143/130542 v08761/405321/154302;v08239/205143/130542 v08719/405321/154302;v08239/405321/15\
    4302 v08670/405321/154302;v08279/205143/130542 v08775/405321/154302;v09774/415320/514302 v0997\
    4/524310/541320;v09792/415320/514302 v10044/524310/541320;v09785/142053/302514 v10037/524310/5\
    41320;v09785/524310/541320 v09939/524310/541320;v09754/415320/514302 v09897/524310/541320;v099\
    25/415320/514302 v10157/415320/514302;v10009/415320/514302 v10204/415320/514302;v09988/415320/\
    514302 v10185/415320/514302;v09834/415320/514302 v10091/415320/514302;v09960/415320/514302 v10\
    171/524310/541320;v09883/415320/514302 v10131/415320/514302"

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
    ";;;;;;;;;;;;;;;v07011 v08538;v07017 v08556;v08260 v08740;v08239 v08719;v08227 v08712;v08234 v0\
    8663;v08246 v08733;v09770 v09967;v09785 v10037;v09758 v10030;v09781 v09932;v09747 v09890;v0991\
    8 v10150;v09988 v10185;v09981 v10178;v09827 v10084;v09953 v10164;v09876 v10124"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v07011/123045/301245 v08538/405312/145302;v07017/123054/301254 v08556/405321/15\
    4302;v08260/205143/130542 v08740/405321/154302;v08239/205143/130542 v08719/405321/154302;v0822\
    7/205143/130542 v08712/405321/154302;v08234/205143/130542 v08663/405321/154302;v08246/205143/1\
    30542 v08733/405321/154302;v09770/415320/514302 v09967/524310/541320;v09785/142053/302514 v100\
    37/524310/541320;v09758/142053/302514 v10030/524310/541320;v09781/524310/541320 v09932/524310/\
    541320;v09747/142053/302514 v09890/524310/541320;v09918/415320/514302 v10150/415320/514302;v09\
    988/415320/514302 v10185/415320/514302;v09981/415320/514302 v10178/415320/514302;v09827/415320\
    /514302 v10084/415320/514302;v09953/415320/514302 v10164/524310/541320;v09876/415320/514302 v1\
    0124/415320/514302"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v07044 v08630;v08320 v08873;v08284 v08789;v08253 v08747;v08260 v08698;v08301 v\
    08852;v09781 v09953;v09774 v10002;v09765 v09995;v09770 v09918;v09747 v09876;v09932 v10164;v100\
    16 v10197;v09995 v10192;v09841 v10098;v09967 v10150;v09890 v10124"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v07044/123045/301245 v08630/405312/145302;v08320/205143/130542 v08873/405321/1\
    54302;v08284/205143/130542 v08789/405321/154302;v08253/205143/130542 v08747/405321/154302;v082\
    60/405321/154302 v08698/405321/154302;v08301/205143/130542 v08852/405321/154302;v09781/415320/\
    514302 v09953/524310/541320;v09774/251043/320541 v10002/524310/541320;v09765/142053/302514 v09\
    995/524310/541320;v09770/524310/541320 v09918/524310/541320;v09747/251043/320541 v09876/524310\
    /541320;v09932/415320/514302 v10164/415320/514302;v10016/415320/514302 v10197/524310/541320;v0\
    9995/415320/514302 v10192/415320/514302;v09841/415320/514302 v10098/415320/514302;v09967/41532\
    0/514302 v10150/524310/541320;v09890/415320/514302 v10124/524310/541320"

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
    ";;;;;;;;;;;;;;;;;v08472 v09082;v08431 v09021;v08411 v08995;v08385 v08963;v08458 v09068;v10347 \
    v10600;v10406 v10698;v10392 v10691;v10333 v10558;v10300 v10509;v10572 v10865;v10698 v10924;v10\
    677 v10910;v10467 v10787;v10614 v10851;v10523 v10818"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v08472/405312/145302 v09082/405312/145302;v08431/405312/145302 v09021/405312/\
    145302;v08411/405312/145302 v08995/405312/145302;v08385/405321/154302 v08963/405321/154302;v08\
    458/405321/154302 v09068/405321/154302;v10347/415320/514302 v10600/524310/541320;v10406/415320\
    /514302 v10698/524310/541320;v10392/415320/514302 v10691/524310/541320;v10333/524310/541320 v1\
    0558/524310/541320;v10300/524310/541320 v10509/524310/541320;v10572/415320/514302 v10865/41532\
    0/514302;v10698/415320/514302 v10924/415320/514302;v10677/415320/514302 v10910/415320/514302;v\
    10467/415320/514302 v10787/415320/514302;v10614/415320/514302 v10851/524310/541320;v10523/4153\
    20/514302 v10818/524310/541320"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v08418 v09002;v08398 v08976;v08357 v08928;v08424 v09014;v10333 v10614;v1039\
    9 v10719;v10380 v10712;v10347 v10572;v10300 v10523;v10558 v10851;v10684 v10917;v10663 v10898;v\
    10453 v10773;v10600 v10865;v10509 v10818"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v08418/405312/145302 v09002/405312/145302;v08398/405312/145302 v08976/405312\
    /145302;v08357/405321/154302 v08928/405321/154302;v08424/405321/154302 v09014/405321/154302;v1\
    0333/415320/514302 v10614/524310/541320;v10399/415320/514302 v10719/524310/541320;v10380/41532\
    0/514302 v10712/524310/541320;v10347/524310/541320 v10572/524310/541320;v10300/415320/514302 v\
    10523/524310/541320;v10558/415320/514302 v10851/415320/514302;v10684/415320/514302 v10917/4153\
    20/514302;v10663/415320/514302 v10898/415320/514302;v10453/415320/514302 v10773/415320/514302;\
    v10600/415320/514302 v10865/524310/541320;v10509/415320/514302 v10818/415320/514302"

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
    ";;;;;;;;;;;;;;;;;;;v08392 v08970;v08350 v08921;v08404 v08988;v10326 v10607;v10380 v10712;v1037\
    3 v10705;v10340 v10565;v10293 v10516;v10551 v10844;v10663 v10898;v10656 v10891;v10446 v10766;v\
    10593 v10858;v10502 v10811"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v08392/405312/145302 v08970/405312/145302;v08350/405321/154302 v08921/\
      405321/154302;v08404/405321/154302 v08988/405321/154302;v10326/415320/514302 v10607/5243\
      10/541320;v10380/415320/514302 v10712/524310/541320;v10373/415320/514302 v10705/524310/5\
      41320;v10340/524310/541320 v10565/524310/541320;v10293/415320/514302 v10516/524310/54132\
      0;v10551/415320/514302 v10844/415320/514302;v10663/415320/514302 v10898/415320/514302;v1\
      0656/415320/514302 v10891/415320/514302;v10446/415320/514302 v10766/415320/514302;v10593\
      /415320/514302 v10858/524310/541320;v10502/415320/514302 v10811/415320/514302"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v08344 v08915;v08378 v08956;v10319 v10586;v10366 v10649;v10359 v10642;v103\
    19 v10544;v10288 v10495;v10544 v10837;v10635 v10884;v10628 v10877;v10439 v10759;v10586 v10837;\
    v10495 v10806"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v08344/405312/145302 v08915/405312/145302;v08378/405312/145302 v08956/4053\
    12/145302;v10319/415320/514302 v10586/524310/541320;v10366/415320/514302 v10649/524310/541320;\
    v10359/415320/514302 v10642/524310/541320;v10319/524310/541320 v10544/524310/541320;v10288/415\
    320/514302 v10495/524310/541320;v10544/415320/514302 v10837/415320/514302;v10635/415320/51430\
    2 v10884/415320/514302;v10628/415320/514302 v10877/415320/514302;v10439/415320/514302 v10759/4\
    15320/514302;v10586/415320/514302 v10837/524310/541320;v10495/415320/514302 v10806/415320/5143\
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
    ";;;;;;;;;;;;;;;;;;;;;v08452 v09062;v10340 v10593;v10392 v10677;v10387 v10670;v10326 v10551;v10\
    293 v10502;v10565 v10858;v10691 v10910;v10670 v10905;v10460 v10780;v10607 v10844;v10516 v10811"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v08452/405312/145302 v09062/405312/145302;v10340/415320/514302 v1059\
      3/524310/541320;v10392/524310/541320 v10677/524310/541320;v10387/415320/514302 v10670/52\
      4310/541320;v10326/524310/541320 v10551/524310/541320;v10293/524310/541320 v10502/524310\
      /541320;v10565/415320/514302 v10858/415320/514302;v10691/415320/514302 v10910/524310/541\
      320;v10670/415320/514302 v10905/415320/514302;v10460/415320/514302 v10780/415320/514302;\
      v10607/415320/514302 v10844/524310/541320;v10516/415320/514302 v10811/524310/541320"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v10962 v11053;v10967 v11058;v10967 v11058;v10949 v11026;v10949 v11026;v1\
    1183 v11408;v11236 v11461;v11236 v11461;v11102 v11327;v11149 v11374;v11149 v11374"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v10962/523401/451230 v11053/523401/451230;v10967/250134/230451 v11058/52\
    3401/451230;v10967/251034/320451 v11058/524301/451320;v10949/523410/541230 v11026/523410/54123\
    0;v10949/524310/541320 v11026/524310/541320;v11183/523410/541230 v11408/523410/541230;v11236/5\
    23410/541230 v11461/523410/541230;v11236/524310/541320 v11461/524310/541320;v11102/523410/5412\
    30 v11327/523410/541230;v11149/523410/541230 v11374/523410/541230;v11149/524310/541320 v11374/\
    524310/541320"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v10956 v11065;v10962 v11071;v10939 v11033;v10949 v11040;v11189 v11414;v\
    11243 v11468;v11250 v11475;v11108 v11333;v11156 v11381;v11163 v11388"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v10956/250134/230451 v11065/523401/451230;v10962/250134/230451 v11071/5\
    23401/451230;v10939/250143/230541 v11033/523410/541230;v10949/251043/320541 v11040/524310/5413\
    20;v11189/523410/541230 v11414/523410/541230;v11243/523410/541230 v11468/523410/541230;v11250/\
    523410/541230 v11475/523410/541230;v11108/523410/541230 v11333/523410/541230;v11156/523410/541\
    230 v11381/523410/541230;v11163/524310/541320 v11388/524310/541320"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock241.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v10956 v11065;v10949 v11040;v10939 v11033;v11189 v11414;v11250 v11475;\
    v11243 v11468;v11108 v11333;v11163 v11388;v11156 v11381"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v10956/251034/320451 v11065/524301/451320;v10949/250143/230541 v11040/\
    523410/541230;v10939/251043/320541 v11033/524310/541320;v11189/524310/541320 v11414/524310/541\
    320;v11250/523410/541230 v11475/523410/541230;v11243/524310/541320 v11468/524310/541320;v11108\
    /524310/541320 v11333/524310/541320;v11163/523410/541230 v11388/523410/541230;v11156/524310/54\
    1320 v11381/524310/541320"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v10933 v11015;v10946 v11021;v11176 v11401;v11216 v11441;v11223 v\
      11448;v11095 v11320;v11135 v11360;v11142 v11367"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v10933/250134/230451 v11015/523401/451230;v10946/250134/230451 v11021\
    /523401/451230;v11176/523410/541230 v11401/523410/541230;v11216/523410/541230 v11441/523410/54\
    1230;v11223/523410/541230 v11448/523410/541230;v11095/523410/541230 v11320/523410/541230;v1113\
    5/523410/541230 v11360/523410/541230;v11142/524310/541320 v11367/524310/541320"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v10933 v11015;v11176 v11401;v11223 v11448;v11216 v11441;v11095 v1132\
    0;v11142 v11367;v11135 v11360"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v10933/251034/320451 v11015/524301/451320;v11176/524310/541320 v1140\
    1/524310/541320;v11223/524310/541320 v11448/524310/541320;v11216/524310/541320 v11441/524310/5\
    41320;v11095/524310/541320 v11320/524310/541320;v11142/523410/541230 v11367/523410/541230;v111\
    35/524310/541320 v11360/524310/541320"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738;v11588 v11743;v11588 v11743;v11512 v11667;v11556 v117\
    11;v11556 v11711"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/523401/451230 v11738/523401/451230;v11588/523401/451230 v117\
    43/523401/451230;v11588/524301/451320 v11743/524301/451320;v11512/523410/541230 v11667/523410/\
    541230;v11556/523410/541230 v11711/523410/541230;v11556/524310/541320 v11711/524310/541320"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11601 v11756;v11518 v11673;v11563 v11718;v11570 v11\
    725"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/523401/451230 v11750/523401/451230;v11601/523401/451230 v11\
    756/523401/451230;v11518/523410/541230 v11673/523410/541230;v11563/523410/541230 v11718/523410\
    /541230;v11570/524310/541320 v11725/524310/541320"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11518 v11673;v11570 v11725;v11563 v11718"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/524301/451320 v11750/524301/451320;v11518/524310/541320 v1\
    1673/524310/541320;v11570/523410/541230 v11725/523410/541230;v11563/524310/541320 v11718/52431\
    0/541320"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655;v11505 v11660;v11505 v11660"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/523401/451230 v11655/523401/451230;v11505/523401/451230 v\
    11660/523401/451230;v11505/524301/451320 v11660/524301/451320"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11551 v11706"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/523401/451230 v11700/523401/451230;v11551/523401/451230 \
    v11706/523401/451230"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/524301/451320 v11700/524301/451320"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows032From000
end
end
end
end

/- ENReplay.Batches.GluingBlock241.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v04122 v04637;v04109 v04613;v04109 v04613;v04092 v04590;v05471 v06375;v05435 v06291;v05459 v06\
    326;v05485 v06389;v05658 v06627;v05609 v06543;v05637 v06578;v05532 v06452;v05672 v06641;v0547\
    1 v06375;v05459 v06326;v05435 v06291;v05485 v06389;v05658 v06627;v05637 v06578;v05609 v06543;v\
    05532 v06452;v05672 v06641;v07588 v07775;v07616 v07854;v07616 v07854;v07616 v07815;v07616 v078\
    15;v07672 v07975;v07700 v08054;v07700 v08054;v07644 v07905;v07700 v08015;v07700 v08015"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v04122/104523/104523 v04637/304512/145023;v04109/104523/104523 v04613/304512/145023;v04109/105\
    423/104532 v04613/305412/145032;v04092/104532/105423 v04590/304521/154023;v05471/103542/10524\
    3 v06375/304521/154023;v05435/103542/105243 v06291/304521/154023;v05459/103542/105243 v06326/3\
    04521/154023;v05485/103542/105243 v06389/304521/154023;v05658/204531/150423 v06627/304521/1540\
    23;v05609/204531/150423 v06543/304521/154023;v05637/204531/150423 v06578/304521/154023;v05532/\
    204531/150423 v06452/304521/154023;v05672/204531/150423 v06641/304521/154023;v05471/105342/105\
    342 v06375/305421/154032;v05459/105342/105342 v06326/305421/154032;v05435/105342/105342 v06291\
    /305421/154032;v05485/105342/105342 v06389/305421/154032;v05658/205431/150432 v06627/305421/15\
    4032;v05637/205431/150432 v06578/305421/154032;v05609/205431/150432 v06543/305421/154032;v0553\
    2/205431/150432 v06452/305421/154032;v05672/205431/150432 v06641/305421/154032;v07588/314520/5\
    14023 v07775/314520/514023;v07616/204531/150423 v07854/314520/514023;v07616/205431/150432 v078\
    54/315420/514032;v07616/314520/514023 v07815/314520/514023;v07616/315420/514032 v07815/315420/\
    514032;v07672/314520/514023 v07975/314520/514023;v07700/204531/150423 v08054/314520/514023;v07\
    700/205431/150432 v08054/315420/514032;v07644/204531/150423 v07905/314520/514023;v07700/314520\
    /514023 v08015/314520/514023;v07700/315420/514032 v08015/315420/514032"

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
    ";v04098 v04596;v04104 v04602;v04079 v04571;v05428 v06277;v05409 v06256;v05421 v06263;v05442 v0\
    6284;v05595 v06529;v05581 v06508;v05588 v06515;v05504 v06417;v05602 v06536;v05454 v06312;v0544\
    9 v06298;v05421 v06263;v05459 v06319;v05623 v06564;v05616 v06550;v05588 v06515;v05511 v06424;v\
    05630 v06571;v07581 v07768;v07594 v07841;v07601 v07848;v07607 v07801;v07612 v07808;v07665 v079\
    68;v07678 v08041;v07685 v08048;v07637 v07898;v07691 v08001;v07696 v08008"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v04098/104523/104523 v04596/304512/145023;v04104/104523/104523 v04602/304512/145023;v04079/10\
    4532/105423 v04571/304521/154023;v05428/103542/105243 v06277/304521/154023;v05409/103542/10524\
    3 v06256/304521/154023;v05421/103542/105243 v06263/304521/154023;v05442/103542/105243 v06284/3\
    04521/154023;v05595/204531/150423 v06529/304521/154023;v05581/204531/150423 v06508/304521/1540\
    23;v05588/204531/150423 v06515/304521/154023;v05504/204531/150423 v06417/304521/154023;v05602/\
    204531/150423 v06536/304521/154023;v05454/105342/105342 v06312/305421/154032;v05449/105342/105\
    342 v06298/305421/154032;v05421/105342/105342 v06263/305421/154032;v05459/205431/150432 v06319\
    /305421/154032;v05623/205431/150432 v06564/305421/154032;v05616/205431/150432 v06550/305421/15\
    4032;v05588/205431/150432 v06515/305421/154032;v05511/205431/150432 v06424/305421/154032;v0563\
    0/205431/150432 v06571/305421/154032;v07581/314520/514023 v07768/314520/514023;v07594/204531/1\
    50423 v07841/314520/514023;v07601/204531/150423 v07848/314520/514023;v07607/204531/150423 v078\
    01/314520/514023;v07612/204531/150423 v07808/315420/514032;v07665/314520/514023 v07968/314520/\
    514023;v07678/204531/150423 v08041/314520/514023;v07685/204531/150423 v08048/314520/514023;v07\
    637/204531/150423 v07898/314520/514023;v07691/204531/150423 v08001/314520/514023;v07696/204531\
    /150423 v08008/315420/514032"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v04098 v04596;v04079 v04571;v05454 v06312;v05421 v06263;v05449 v06298;v05459 v06319;v05623 v\
    06564;v05588 v06515;v05616 v06550;v05511 v06424;v05630 v06571;v05428 v06277;v05421 v06263;v054\
    09 v06256;v05442 v06284;v05595 v06529;v05588 v06515;v05581 v06508;v05504 v06417;v05602 v06536;\
    v07581 v07768;v07601 v07848;v07594 v07841;v07612 v07808;v07607 v07801;v07665 v07968;v07685 v08\
    048;v07678 v08041;v07637 v07898;v07696 v08008;v07691 v08001"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v04098/105423/104532 v04596/305412/145032;v04079/105432/105432 v04571/305421/154032;v05454/1\
    03542/105243 v06312/304521/154023;v05421/103542/105243 v06263/304521/154023;v05449/103542/1052\
    43 v06298/304521/154023;v05459/204531/150423 v06319/304521/154023;v05623/204531/150423 v06564/\
    304521/154023;v05588/204531/150423 v06515/304521/154023;v05616/204531/150423 v06550/304521/154\
    023;v05511/204531/150423 v06424/304521/154023;v05630/204531/150423 v06571/304521/154023;v05428\
    /105342/105342 v06277/305421/154032;v05421/105342/105342 v06263/305421/154032;v05409/105342/10\
    5342 v06256/305421/154032;v05442/105342/105342 v06284/305421/154032;v05595/205431/150432 v0652\
    9/305421/154032;v05588/205431/150432 v06515/305421/154032;v05581/205431/150432 v06508/305421/1\
    54032;v05504/205431/150432 v06417/305421/154032;v05602/205431/150432 v06536/305421/154032;v075\
    81/315420/514032 v07768/315420/514032;v07601/204531/150423 v07848/314520/514023;v07594/205431/\
    150432 v07841/315420/514032;v07612/205431/150432 v07808/314520/514023;v07607/205431/150432 v07\
    801/315420/514032;v07665/315420/514032 v07968/315420/514032;v07685/204531/150423 v08048/314520\
    /514023;v07678/205431/150432 v08041/315420/514032;v07637/205431/150432 v07898/315420/514032;v0\
    7696/205431/150432 v08008/314520/514023;v07691/205431/150432 v08001/315420/514032"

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
    ";;;v04074 v04566;v05428 v06235;v05416 v06214;v05421 v06221;v05435 v06242;v05560 v06487;v0\
      5546 v06466;v05553 v06473;v05497 v06410;v05567 v06494;v05428 v06235;v05421 v06221;v0541\
      6 v06214;v05435 v06242;v05560 v06487;v05553 v06473;v05546 v06466;v05497 v06410;v05567 v0\
      6494;v07577 v07762;v07570 v07828;v07570 v07828;v07581 v07794;v07581 v07794;v07661 v07962\
      \x3bv07654 v08028;v07654 v08028;v07631 v07892;v07665 v07994;v07665 v07994"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v04074/104523/104523 v04566/304512/145023;v05428/204531/150423 v06235/304521/154023;v05416/\
    103542/105243 v06214/304521/154023;v05421/204531/150423 v06221/304521/154023;v05435/204531/150\
    423 v06242/304521/154023;v05560/204531/150423 v06487/304521/154023;v05546/204531/150423 v06466\
    /304521/154023;v05553/204531/150423 v06473/304521/154023;v05497/204531/150423 v06410/304521/15\
    4023;v05567/204531/150423 v06494/304521/154023;v05428/205431/150432 v06235/305421/154032;v0542\
    1/205431/150432 v06221/305421/154032;v05416/105342/105342 v06214/305421/154032;v05435/205431/1\
    50432 v06242/305421/154032;v05560/205431/150432 v06487/305421/154032;v05553/205431/150432 v064\
    73/305421/154032;v05546/205431/150432 v06466/305421/154032;v05497/205431/150432 v06410/305421/\
    154032;v05567/205431/150432 v06494/305421/154032;v07577/204531/150423 v07762/314520/514023;v07\
    570/204531/150423 v07828/314520/514023;v07570/205431/150432 v07828/315420/514032;v07581/204531\
    /150423 v07794/314520/514023;v07581/205431/150432 v07794/315420/514032;v07661/204531/150423 v0\
    7962/314520/514023;v07654/204531/150423 v08028/314520/514023;v07654/205431/150432 v08028/31542\
    0/514032;v07631/204531/150423 v07892/314520/514023;v07665/204531/150423 v07994/314520/514023;v\
    07665/205431/150432 v07994/315420/514032"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v07078 v08650;v07024 v08563;v07084 v08589;v07057 v08636;v08325 v08880;v08267 v08754;v0829\
    1 v08796;v08267 v08705;v08308 v08859;v09496 v09581;v09504 v09593;v09501 v09586;v09504 v09553;v\
    09567 v09699;v09560 v09725;v09586 v09739;v09527 v09659;v09593 v09685;v09785 v09960;v09774 v100\
    16;v09796 v10023;v09754 v09883;v09774 v09925;v09939 v10171;v10002 v10197;v10023 v10211;v09848 \
    v10105;v09897 v10131;v09974 v10157"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v07078/120345/201345 v08650/403512/145203;v07024/120345/201345 v08563/403512/145203;v07084\
    /120345/201345 v08589/403512/145203;v07057/120354/201354 v08636/403521/154203;v08325/403521/15\
    4203 v08880/403521/154203;v08267/201543/120543 v08754/403521/154203;v08291/201543/120543 v0879\
    6/403521/154203;v08267/403521/154203 v08705/403521/154203;v08308/201543/120543 v08859/403521/1\
    54203;v09496/032145/032145 v09581/524301/451320;v09504/140253/203514 v09593/524301/451320;v095\
    01/032145/032145 v09586/524301/451320;v09504/032145/032145 v09553/523410/541230;v09567/413520/\
    514203 v09699/413520/514203;v09560/304521/154023 v09725/413520/514203;v09586/304521/154023 v09\
    739/413520/514203;v09527/304521/154023 v09659/413520/514203;v09593/413520/514203 v09685/523410\
    /541230;v09785/413520/514203 v09960/523410/541230;v09774/140253/203514 v10016/523410/541230;v0\
    9796/413520/514203 v10023/523410/541230;v09754/523410/541230 v09883/523410/541230;v09774/52341\
    0/541230 v09925/523410/541230;v09939/413520/514203 v10171/413520/514203;v10002/413520/514203 v\
    10197/413520/514203;v10023/413520/514203 v10211/413520/514203;v09848/413520/514203 v10105/4135\
    20/514203;v09897/413520/514203 v10131/523410/541230;v09974/413520/514203 v10157/523410/541230"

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
    ";;;;;v07011 v08538;v07031 v08544;v07017 v08556;v08260 v08740;v08227 v08712;v08239 v08719;v0823\
    4 v08663;v08246 v08733;v09501 v09586;v09492 v09600;v09496 v09607;v09504 v09560;v09548 v09678;v\
    09534 v09706;v09541 v09713;v09513 v09638;v09553 v09692;v09770 v09967;v09758 v10030;v09785 v100\
    37;v09747 v09890;v09781 v09932;v09918 v10150;v09981 v10178;v09988 v10185;v09827 v10084;v09876 \
    v10124;v09953 v10164"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v07011/120345/201345 v08538/403512/145203;v07031/120345/201345 v08544/403512/145203;v0701\
    7/120354/201354 v08556/403521/154203;v08260/201543/120543 v08740/403521/154203;v08227/201543/1\
    20543 v08712/403521/154203;v08239/201543/120543 v08719/403521/154203;v08234/201543/120543 v086\
    63/403521/154203;v08246/201543/120543 v08733/403521/154203;v09501/031254/023154 v09586/523410/\
    541230;v09492/140253/203514 v09600/523410/541230;v09496/305412/145032 v09607/524301/451320;v09\
    504/251034/320451 v09560/523410/541230;v09548/304521/154023 v09678/413520/514203;v09534/304521\
    /154023 v09706/413520/514203;v09541/304521/154023 v09713/413520/514203;v09513/304521/154023 v0\
    9638/413520/514203;v09553/304521/154023 v09692/523410/541230;v09770/413520/514203 v09967/52341\
    0/541230;v09758/140253/203514 v10030/523410/541230;v09785/140253/203514 v10037/523410/541230;v\
    09747/140253/203514 v09890/523410/541230;v09781/523410/541230 v09932/523410/541230;v09918/4135\
    20/514203 v10150/413520/514203;v09981/413520/514203 v10178/413520/514203;v09988/413520/514203 \
    v10185/413520/514203;v09827/413520/514203 v10084/413520/514203;v09876/413520/514203 v10124/413\
    520/514203;v09953/413520/514203 v10164/523410/541230"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v07091 v08570;v07064 v08582;v08284 v08782;v08239 v08719;v08274 v08761;v08239 v08670;v082\
    79 v08775;v09504 v09593;v09496 v09607;v09492 v09600;v09496 v09567;v09553 v09685;v09541 v09713;\
    v09574 v09732;v09520 v09645;v09581 v09699;v09774 v09974;v09785 v10037;v09792 v10044;v09754 v09\
    897;v09785 v09939;v09925 v10157;v09988 v10185;v10009 v10204;v09834 v10091;v09883 v10131;v0996\
    0 v10171"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v07091/120345/201345 v08570/403512/145203;v07064/120354/201354 v08582/403521/154203;v082\
    84/403521/154203 v08782/403521/154203;v08239/201543/120543 v08719/403521/154203;v08274/201543/\
    120543 v08761/403521/154203;v08239/403521/154203 v08670/403521/154203;v08279/201543/120543 v08\
    775/403521/154203;v09504/142035/302415 v09593/523410/541230;v09496/305412/145032 v09607/524301\
    /451320;v09492/142035/302415 v09600/524301/451320;v09496/142035/302415 v09567/523410/541230;v0\
    9553/413520/514203 v09685/413520/514203;v09541/304521/154023 v09713/413520/514203;v09574/30452\
    1/154023 v09732/413520/514203;v09520/304521/154023 v09645/413520/514203;v09581/304521/154023 v\
    09699/523410/541230;v09774/413520/514203 v09974/523410/541230;v09785/140253/203514 v10037/5234\
    10/541230;v09792/413520/514203 v10044/523410/541230;v09754/413520/514203 v09897/523410/541230;\
    v09785/523410/541230 v09939/523410/541230;v09925/413520/514203 v10157/413520/514203;v09988/413\
    520/514203 v10185/413520/514203;v10009/413520/514203 v10204/413520/514203;v09834/413520/51420\
    3 v10091/413520/514203;v09883/413520/514203 v10131/413520/514203;v09960/413520/514203 v10171/5\
    23410/541230"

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
    ";;;;;;;v07044 v08630;v08320 v08873;v08253 v08747;v08284 v08789;v08260 v08698;v08301 v0885\
      2;v09504 v09553;v09496 v09567;v09504 v09560;v09501 v09548;v09560 v09692;v09567 v09720;v0\
      9593 v09725;v09527 v09652;v09586 v09678;v09781 v09953;v09765 v09995;v09774 v10002;v0974\
      7 v09876;v09770 v09918;v09932 v10164;v09995 v10192;v10016 v10197;v09841 v10098;v09890 v1\
      0124;v09967 v10150"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v07044/120345/201345 v08630/403512/145203;v08320/201543/120543 v08873/403521/15420\
      3;v08253/201543/120543 v08747/403521/154203;v08284/201543/120543 v08789/403521/154203;v0\
      8260/403521/154203 v08698/403521/154203;v08301/201543/120543 v08852/403521/154203;v09504\
      /031254/023154 v09553/524301/451320;v09496/140253/203514 v09567/524301/451320;v09504/250\
      143/230541 v09560/524301/451320;v09501/250143/230541 v09548/524301/451320;v09560/413520/\
      514203 v09692/413520/514203;v09567/304521/154023 v09720/413520/514203;v09593/304521/1540\
      23 v09725/523410/541230;v09527/413520/514203 v09652/413520/514203;v09586/413520/514203 v\
      09678/523410/541230;v09781/413520/514203 v09953/523410/541230;v09765/140253/203514 v0999\
      5/523410/541230;v09774/250143/230541 v10002/523410/541230;v09747/250143/230541 v09876/52\
      3410/541230;v09770/523410/541230 v09918/523410/541230;v09932/413520/514203 v10164/413520\
      /514203;v09995/413520/514203 v10192/413520/514203;v10016/413520/514203 v10197/523410/541\
      230;v09841/413520/514203 v10098/413520/514203;v09890/413520/514203 v10124/523410/541230;\
      v09967/413520/514203 v10150/523410/541230"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v08472 v09082;v08411 v08995;v08431 v09021;v08385 v08963;v08458 v09068;v09567 v09699;v0\
    9553 v09685;v09548 v09678;v09560 v09692;v09720 v10271;v09692 v10264;v09678 v10259;v09652 v1024\
    0;v09725 v10264;v10347 v10600;v10392 v10691;v10406 v10698;v10300 v10509;v10333 v10558;v10572 v\
    10865;v10677 v10910;v10698 v10924;v10467 v10787;v10523 v10818;v10614 v10851"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v08472/403512/145203 v09082/403512/145203;v08411/403512/145203 v08995/403512/145203;v0\
    8431/403512/145203 v09021/403512/145203;v08385/403521/154203 v08963/403521/154203;v08458/40352\
    1/154203 v09068/403521/154203;v09567/415302/415302 v09699/415302/415302;v09553/415302/415302 v\
    09685/415302/415302;v09548/305412/145032 v09678/415302/415302;v09560/415302/415302 v09692/4153\
    02/415302;v09720/305412/145032 v10271/415302/415302;v09692/304521/154023 v10264/415302/415302;\
    v09678/305412/145032 v10259/305412/145032;v09652/304521/154023 v10240/304521/154023;v09725/305\
    412/145032 v10264/523410/541230;v10347/413520/514203 v10600/523410/541230;v10392/413520/51420\
    3 v10691/523410/541230;v10406/413520/514203 v10698/523410/541230;v10300/523410/541230 v10509/5\
    23410/541230;v10333/523410/541230 v10558/523410/541230;v10572/413520/514203 v10865/413520/5142\
    03;v10677/413520/514203 v10910/413520/514203;v10698/413520/514203 v10924/413520/514203;v10467/\
    413520/514203 v10787/413520/514203;v10523/413520/514203 v10818/523410/541230;v10614/413520/514\
    203 v10851/523410/541230"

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
    ";;;;;;;;;v08392 v08970;v08398 v08976;v08350 v08921;v08404 v08988;v09586 v09739;v09574 v09732;v\
    09541 v09713;v09593 v09725;v09678 v10259;v09666 v10247;v09673 v10254;v09624 v10226;v09685 v102\
    64;v10326 v10607;v10373 v10705;v10380 v10712;v10293 v10516;v10340 v10565;v10551 v10844;v10656 \
    v10891;v10663 v10898;v10446 v10766;v10502 v10811;v10593 v10858"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v08392/403512/145203 v08970/403512/145203;v08398/403512/145203 v08976/403512/145\
      203;v08350/403521/154203 v08921/403521/154203;v08404/403521/154203 v08988/403521/154203;\
      v09586/305412/145032 v09739/415302/415302;v09574/305412/145032 v09732/415302/415302;v095\
      41/305412/145032 v09713/415302/415302;v09593/305412/145032 v09725/524301/451320;v09678/3\
      04521/154023 v10259/304521/154023;v09666/304521/154023 v10247/304521/154023;v09673/30541\
      2/145032 v10254/305412/145032;v09624/304521/154023 v10226/304521/154023;v09685/304521/15\
      4023 v10264/304521/154023;v10326/413520/514203 v10607/523410/541230;v10373/413520/51420\
      3 v10705/523410/541230;v10380/413520/514203 v10712/523410/541230;v10293/413520/514203 v1\
      0516/523410/541230;v10340/523410/541230 v10565/523410/541230;v10551/413520/514203 v10844\
      /413520/514203;v10656/413520/514203 v10891/413520/514203;v10663/413520/514203 v10898/413\
      520/514203;v10446/413520/514203 v10766/413520/514203;v10502/413520/514203 v10811/413520/\
      514203;v10593/413520/514203 v10858/523410/541230"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block241.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v08418 v09002;v08357 v08928;v08424 v09014;v09560 v09725;v09541 v09713;v09534 v09706;\
    v09567 v09720;v09692 v10264;v09673 v10254;v09666 v10247;v09631 v10233;v09699 v10271;v10333 v10\
    614;v10380 v10712;v10399 v10719;v10300 v10523;v10347 v10572;v10558 v10851;v10663 v10898;v1068\
    4 v10917;v10453 v10773;v10509 v10818;v10600 v10865"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v08418/403512/145203 v09002/403512/145203;v08357/403521/154203 v08928/403521/154203;\
    v08424/403521/154203 v09014/403521/154203;v09560/305412/145032 v09725/415302/415302;v09541/305\
    412/145032 v09713/415302/415302;v09534/305412/145032 v09706/415302/415302;v09567/305412/14503\
    2 v09720/415302/415302;v09692/305412/145032 v10264/413520/514203;v09673/305412/145032 v10254/3\
    05412/145032;v09666/305412/145032 v10247/305412/145032;v09631/304521/154023 v10233/304521/1540\
    23;v09699/305412/145032 v10271/305412/145032;v10333/413520/514203 v10614/523410/541230;v10380/\
    413520/514203 v10712/523410/541230;v10399/413520/514203 v10719/523410/541230;v10300/413520/514\
    203 v10523/523410/541230;v10347/523410/541230 v10572/523410/541230;v10558/413520/514203 v10851\
    /413520/514203;v10663/413520/514203 v10898/413520/514203;v10684/413520/514203 v10917/413520/51\
    4203;v10453/413520/514203 v10773/413520/514203;v10509/413520/514203 v10818/413520/514203;v1060\
    0/413520/514203 v10865/523410/541230"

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
    ";;;;;;;;;;;v08344 v08915;v08378 v08956;v09527 v09659;v09520 v09645;v09513 v09638;v09527 v\
      09652;v09652 v10240;v09631 v10233;v09624 v10226;v09619 v10221;v09659 v10240;v10319 v1058\
      6;v10359 v10642;v10366 v10649;v10288 v10495;v10319 v10544;v10544 v10837;v10628 v10877;v1\
      0635 v10884;v10439 v10759;v10495 v10806;v10586 v10837"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v08344/403512/145203 v08915/403512/145203;v08378/403512/145203 v08956/403512/1\
      45203;v09527/305412/145032 v09659/415302/415302;v09520/305412/145032 v09645/415302/41530\
      2;v09513/305412/145032 v09638/415302/415302;v09527/415302/415302 v09652/415302/415302;v0\
      9652/305412/145032 v10240/305412/145032;v09631/305412/145032 v10233/305412/145032;v09624\
      /305412/145032 v10226/305412/145032;v09619/305412/145032 v10221/305412/145032;v09659/305\
      412/145032 v10240/415302/415302;v10319/413520/514203 v10586/523410/541230;v10359/413520/\
      514203 v10642/523410/541230;v10366/413520/514203 v10649/523410/541230;v10288/413520/5142\
      03 v10495/523410/541230;v10319/523410/541230 v10544/523410/541230;v10544/413520/514203 v\
      10837/413520/514203;v10628/413520/514203 v10877/413520/514203;v10635/413520/514203 v1088\
      4/413520/514203;v10439/413520/514203 v10759/413520/514203;v10495/413520/514203 v10806/41\
      3520/514203;v10586/413520/514203 v10837/523410/541230"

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

end EN.Certificate.ReplayGluingRows.Block241.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block241 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block241



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block241.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block241.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block241.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block241.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block241.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block241.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block241.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block241.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block241
end
end
