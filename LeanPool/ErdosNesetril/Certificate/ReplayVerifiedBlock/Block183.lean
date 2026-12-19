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
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block183.Rows024From000.Targets
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block157Matrix

/-! Check gluing witnesses and assemble the verified table for block 183. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock183.B0001 -/
section
/- ENReplay.Batches.GluingBlock183.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v08472 v09082;v09553 v09685;v09548 v09678;v09560 v09692;v09567 v09699;v10392 v1069\
    1;v10300 v10509;v10406 v10698;v10333 v10558;v10347 v10600;v09692 v10264;v09678 v10259;v09652 v\
    10240;v09725 v10264;v09720 v10271;v10677 v10910;v10523 v10818;v10698 v10924;v10467 v10787;v106\
    14 v10851;v10572 v10865"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v08472/305412/145032 v09082/305412/145032;v09553/513402/415230 v09685/513402/41523\
    0;v09548/504312/145320 v09678/513402/415230;v09560/513402/415230 v09692/513402/415230;v09567/5\
    13402/415230 v09699/513402/415230;v10392/315420/514032 v10691/324510/541023;v10300/324510/5410\
    23 v10509/324510/541023;v10406/315420/514032 v10698/324510/541023;v10333/324510/541023 v10558/\
    324510/541023;v10347/315420/514032 v10600/324510/541023;v09692/405321/154302 v10264/513402/415\
    230;v09678/504312/145320 v10259/504312/145320;v09652/405321/154302 v10240/405321/154302;v09725\
    /504312/145320 v10264/324510/541023;v09720/504312/145320 v10271/513402/415230;v10677/315420/51\
    4032 v10910/315420/514032;v10523/315420/514032 v10818/324510/541023;v10698/315420/514032 v1092\
    4/315420/514032;v10467/315420/514032 v10787/315420/514032;v10614/315420/514032 v10851/324510/5\
    41023;v10572/315420/514032 v10865/315420/514032"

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
    ";;;;;;;;;;;;;v07091 v08570;v07031 v08544;v07064 v08582;v07084 v08589;v09792 v10044;v09785 v099\
    39;v09785 v10037;v09754 v09897;v09774 v09974;v08274 v08761;v08239 v08719;v08239 v08670;v08279 \
    v08775;v08284 v08782;v10009 v10204;v09960 v10171;v09988 v10185;v09834 v10091;v09883 v10131;v09\
    925 v10157"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v07091/320145/231045 v08570/503412/145230;v07031/320145/231045 v08544/503412/1452\
    30;v07064/320154/231054 v08582/503421/154230;v07084/320154/231054 v08589/503421/154230;v09792/\
    513420/514230 v10044/423510/541203;v09785/423510/541203 v09939/423510/541203;v09785/240153/230\
    514 v10037/423510/541203;v09754/513420/514230 v09897/423510/541203;v09774/513420/514230 v09974\
    /423510/541203;v08274/501243/123540 v08761/503421/154230;v08239/501243/123540 v08719/503421/15\
    4230;v08239/503421/154230 v08670/503421/154230;v08279/501243/123540 v08775/503421/154230;v0828\
    4/503421/154230 v08782/503421/154230;v10009/513420/514230 v10204/513420/514230;v09960/513420/5\
    14230 v10171/423510/541203;v09988/513420/514230 v10185/513420/514230;v09834/513420/514230 v100\
    91/513420/514230;v09883/513420/514230 v10131/513420/514230;v09925/513420/514230 v10157/513420/\
    514230"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v07011 v08538;v07017 v08556;v07024 v08563;v09785 v10037;v09781 v09932;v09758 v10\
    030;v09747 v09890;v09770 v09967;v08239 v08719;v08227 v08712;v08234 v08663;v08246 v08733;v0826\
    0 v08740;v09988 v10185;v09953 v10164;v09981 v10178;v09827 v10084;v09876 v10124;v09918 v10150"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v07011/320145/231045 v08538/503412/145230;v07017/320154/231054 v08556/503421/154\
    230;v07024/320154/231054 v08563/503421/154230;v09785/240153/230514 v10037/423510/541203;v09781\
    /423510/541203 v09932/423510/541203;v09758/240153/230514 v10030/423510/541203;v09747/240153/23\
    0514 v09890/423510/541203;v09770/513420/514230 v09967/423510/541203;v08239/501243/123540 v0871\
    9/503421/154230;v08227/501243/123540 v08712/503421/154230;v08234/501243/123540 v08663/503421/1\
    54230;v08246/501243/123540 v08733/503421/154230;v08260/501243/123540 v08740/503421/154230;v099\
    88/513420/514230 v10185/513420/514230;v09953/513420/514230 v10164/423510/541203;v09981/513420/\
    514230 v10178/513420/514230;v09827/513420/514230 v10084/513420/514230;v09876/513420/514230 v10\
    124/513420/514230;v09918/513420/514230 v10150/513420/514230"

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
    ";;;;;;;;;;;;;;;v07044 v08630;v07057 v08636;v09774 v10002;v09770 v09918;v09765 v09995;v09747 v0\
    9876;v09781 v09953;v08284 v08789;v08253 v08747;v08260 v08698;v08301 v08852;v08320 v08873;v1001\
    6 v10197;v09967 v10150;v09995 v10192;v09841 v10098;v09890 v10124;v09932 v10164"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v07044/320145/231045 v08630/503412/145230;v07057/320145/231045 v08636/503412/14\
    5230;v09774/150243/203541 v10002/423510/541203;v09770/423510/541203 v09918/423510/541203;v0976\
    5/240153/230514 v09995/423510/541203;v09747/150243/203541 v09876/423510/541203;v09781/513420/5\
    14230 v09953/423510/541203;v08284/501243/123540 v08789/503421/154230;v08253/501243/123540 v087\
    47/503421/154230;v08260/503421/154230 v08698/503421/154230;v08301/501243/123540 v08852/503421/\
    154230;v08320/501243/123540 v08873/503421/154230;v10016/513420/514230 v10197/423510/541203;v09\
    967/513420/514230 v10150/423510/541203;v09995/513420/514230 v10192/513420/514230;v09841/513420\
    /514230 v10098/513420/514230;v09890/513420/514230 v10124/423510/541203;v09932/513420/514230 v1\
    0164/513420/514230"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v07078 v08650;v09796 v10023;v09774 v09925;v09774 v10016;v09754 v09883;v09785 v\
    09960;v08291 v08796;v08267 v08754;v08267 v08705;v08308 v08859;v08325 v08880;v10023 v10211;v099\
    74 v10157;v10002 v10197;v09848 v10105;v09897 v10131;v09939 v10171"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v07078/320145/231045 v08650/503412/145230;v09796/513420/514230 v10023/423510/5\
    41203;v09774/423510/541203 v09925/423510/541203;v09774/240153/230514 v10016/423510/541203;v097\
    54/423510/541203 v09883/423510/541203;v09785/513420/514230 v09960/423510/541203;v08291/501243/\
    123540 v08796/503421/154230;v08267/501243/123540 v08754/503421/154230;v08267/503421/154230 v08\
    705/503421/154230;v08308/501243/123540 v08859/503421/154230;v08325/503421/154230 v08880/503421\
    /154230;v10023/513420/514230 v10211/513420/514230;v09974/513420/514230 v10157/423510/541203;v1\
    0002/513420/514230 v10197/513420/514230;v09848/513420/514230 v10105/513420/514230;v09897/51342\
    0/514230 v10131/423510/541203;v09939/513420/514230 v10171/513420/514230"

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
    ";;;;;;;;;;;;;;;;;v10956 v11065;v10939 v11033;v10962 v11071;v10949 v11040;v10967 v11058;v10399 \
    v10719;v10380 v10712;v10366 v10649;v10392 v10677;v10406 v10698;v11243 v11468;v11156 v11381;v11\
    250 v11475;v11108 v11333;v11163 v11388;v11189 v11414"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v10956/051234/023451 v11065/324501/451023;v10939/051243/023541 v11033/324510/\
    541023;v10962/051234/023451 v11071/324501/451023;v10949/150243/203541 v11040/423510/541203;v10\
    967/051243/023541 v11058/324510/541023;v10399/513402/415230 v10719/423501/451203;v10380/513402\
    /415230 v10712/423501/451203;v10366/513402/415230 v10649/423501/451203;v10392/423501/451203 v1\
    0677/423501/451203;v10406/513402/415230 v10698/423501/451203;v11243/324510/541023 v11468/32451\
    0/541023;v11156/324510/541023 v11381/324510/541023;v11250/324510/541023 v11475/324510/541023;v\
    11108/324510/541023 v11333/324510/541023;v11163/423510/541203 v11388/423510/541203;v11189/3245\
    10/541023 v11414/324510/541023"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v10933 v11015;v10949 v11040;v10946 v11021;v10949 v11026;v10347 v10572;v1034\
    0 v10565;v10319 v10544;v10326 v10551;v10333 v10558;v11216 v11441;v11135 v11360;v11223 v11448;v\
    11095 v11320;v11142 v11367;v11176 v11401"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v10933/051234/023451 v11015/324501/451023;v10949/051234/023451 v11040/324501\
    /451023;v10946/051234/023451 v11021/324501/451023;v10949/324501/451023 v11026/324501/451023;v1\
    0347/423501/451203 v10572/423501/451203;v10340/423501/451203 v10565/423501/451203;v10319/42350\
    1/451203 v10544/423501/451203;v10326/423501/451203 v10551/423501/451203;v10333/423501/451203 v\
    10558/423501/451203;v11216/324510/541023 v11441/324510/541023;v11135/324510/541023 v11360/3245\
    10/541023;v11223/324510/541023 v11448/324510/541023;v11095/324510/541023 v11320/324510/541023;\
    v11142/423510/541203 v11367/423510/541203;v11176/324510/541023 v11401/324510/541023"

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
    ";;;;;;;;;;;;;;;;;;;v10956 v11065;v10939 v11033;v10967 v11058;v10380 v10712;v10373 v10705;v1035\
    9 v10642;v10387 v10670;v10392 v10691;v11250 v11475;v11163 v11388;v11243 v11468;v11108 v11333;v\
    11156 v11381;v11189 v11414"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v10956/150234/203451 v11065/423501/451203;v10939/150243/203541 v11033/\
      423510/541203;v10967/150243/203541 v11058/423510/541203;v10380/513402/415230 v10712/4235\
      01/451203;v10373/513402/415230 v10705/423501/451203;v10359/513402/415230 v10642/423501/4\
      51203;v10387/513402/415230 v10670/423501/451203;v10392/513402/415230 v10691/423501/45120\
      3;v11250/324510/541023 v11475/324510/541023;v11163/324510/541023 v11388/324510/541023;v1\
      1243/423510/541203 v11468/423510/541203;v11108/423510/541203 v11333/423510/541203;v11156\
      /423510/541203 v11381/423510/541203;v11189/423510/541203 v11414/423510/541203"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v10933 v11015;v10949 v11026;v10300 v10523;v10293 v10516;v10288 v10495;v102\
    93 v10502;v10300 v10509;v11223 v11448;v11142 v11367;v11216 v11441;v11095 v11320;v11135 v11360;\
    v11176 v11401"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v10933/150234/203451 v11015/423501/451203;v10949/423501/451203 v11026/4235\
    01/451203;v10300/513402/415230 v10523/423501/451203;v10293/513402/415230 v10516/423501/451203;\
    v10288/513402/415230 v10495/423501/451203;v10293/423501/451203 v10502/423501/451203;v10300/423\
    501/451203 v10509/423501/451203;v11223/423510/541203 v11448/423510/541203;v11142/324510/54102\
    3 v11367/324510/541023;v11216/423510/541203 v11441/423510/541203;v11095/423510/541203 v11320/4\
    23510/541203;v11135/423510/541203 v11360/423510/541203;v11176/423510/541203 v11401/423510/5412\
    03"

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
    ";;;;;;;;;;;;;;;;;;;;;v10962 v11053;v10333 v10614;v10326 v10607;v10319 v10586;v10340 v10593;v10\
    347 v10600;v11236 v11461;v11149 v11374;v11236 v11461;v11102 v11327;v11149 v11374;v11183 v11408"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v10962/324501/451023 v11053/324501/451023;v10333/513402/415230 v1061\
      4/423501/451203;v10326/513402/415230 v10607/423501/451203;v10319/513402/415230 v10586/42\
      3501/451203;v10340/513402/415230 v10593/423501/451203;v10347/513402/415230 v10600/423501\
      /451203;v11236/324510/541023 v11461/324510/541023;v11149/324510/541023 v11374/324510/541\
      023;v11236/423510/541203 v11461/423510/541203;v11102/324510/541023 v11327/324510/541023;\
      v11149/423510/541203 v11374/423510/541203;v11183/324510/541023 v11408/324510/541023"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v08418 v09002;v08398 v08976;v08357 v08928;v08424 v09014;v08431 v09021;v1\
    0684 v10917;v10600 v10865;v10663 v10898;v10453 v10773;v10509 v10818;v10558 v10851"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v08418/503412/145230 v09002/503412/145230;v08398/503412/145230 v08976/50\
    3412/145230;v08357/503421/154230 v08928/503421/154230;v08424/503421/154230 v09014/503421/15423\
    0;v08431/503421/154230 v09021/503421/154230;v10684/513420/514230 v10917/513420/514230;v10600/5\
    13420/514230 v10865/423510/541203;v10663/513420/514230 v10898/513420/514230;v10453/513420/5142\
    30 v10773/513420/514230;v10509/513420/514230 v10818/513420/514230;v10558/513420/514230 v10851/\
    513420/514230"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v08392 v08970;v08350 v08921;v08404 v08988;v08411 v08995;v10663 v10898;v\
    10593 v10858;v10656 v10891;v10446 v10766;v10502 v10811;v10551 v10844"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v08392/503412/145230 v08970/503412/145230;v08350/503421/154230 v08921/5\
    03421/154230;v08404/503421/154230 v08988/503421/154230;v08411/503421/154230 v08995/503421/1542\
    30;v10663/513420/514230 v10898/513420/514230;v10593/513420/514230 v10858/423510/541203;v10656/\
    513420/514230 v10891/513420/514230;v10446/513420/514230 v10766/513420/514230;v10502/513420/514\
    230 v10811/513420/514230;v10551/513420/514230 v10844/513420/514230"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock183.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08344 v08915;v08378 v08956;v08385 v08963;v10635 v10884;v10586 v10837;\
    v10628 v10877;v10439 v10759;v10495 v10806;v10544 v10837"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08344/503412/145230 v08915/503412/145230;v08378/503412/145230 v08956/\
    503412/145230;v08385/503412/145230 v08963/503412/145230;v10635/513420/514230 v10884/513420/514\
    230;v10586/513420/514230 v10837/423510/541203;v10628/513420/514230 v10877/513420/514230;v10439\
    /513420/514230 v10759/513420/514230;v10495/513420/514230 v10806/513420/514230;v10544/513420/51\
    4230 v10837/513420/514230"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08452 v09062;v08458 v09068;v10691 v10910;v10607 v10844;v10670 v\
      10905;v10460 v10780;v10516 v10811;v10565 v10858"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08452/503412/145230 v09062/503412/145230;v08458/503412/145230 v09068\
    /503412/145230;v10691/513420/514230 v10910/423510/541203;v10607/513420/514230 v10844/423510/54\
    1203;v10670/513420/514230 v10905/513420/514230;v10460/513420/514230 v10780/513420/514230;v1051\
    6/513420/514230 v10811/423510/541203;v10565/513420/514230 v10858/513420/514230"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08472 v09082;v10698 v10924;v10614 v10851;v10677 v10910;v10467 v1078\
    7;v10523 v10818;v10572 v10865"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08472/503412/145230 v09082/503412/145230;v10698/513420/514230 v1092\
    4/513420/514230;v10614/513420/514230 v10851/423510/541203;v10677/513420/514230 v10910/513420/5\
    14230;v10467/513420/514230 v10787/513420/514230;v10523/513420/514230 v10818/423510/541203;v105\
    72/513420/514230 v10865/513420/514230"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11601 v11756;v11518 v11673;v11570 v117\
    25;v11588 v11743"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/324501/451023 v11750/324501/451023;v11563/324510/541023 v117\
    18/324510/541023;v11601/324501/451023 v11756/324501/451023;v11518/324510/541023 v11673/324510/\
    541023;v11570/423510/541203 v11725/423510/541203;v11588/324510/541023 v11743/324510/541023"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11570 v11725;v11505 v11660;v11551 v11706;v11556 v11\
    711"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/324501/451023 v11700/324501/451023;v11570/324501/451023 v11\
    725/324501/451023;v11505/324510/541023 v11660/324510/541023;v11551/324501/451023 v11706/324501\
    /451023;v11556/324501/451023 v11711/324501/451023"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11518 v11673;v11563 v11718;v11588 v11743"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/423501/451203 v11750/423501/451203;v11518/423510/541203 v1\
    1673/423510/541203;v11563/423510/541203 v11718/423510/541203;v11588/423510/541203 v11743/42351\
    0/541203"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655;v11505 v11660;v11512 v11667"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/324501/451023 v11655/324501/451023;v11505/423501/451203 v\
    11660/423501/451203;v11512/324501/451023 v11667/324501/451023"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/423501/451203 v11700/423501/451203;v11556/423501/451203 \
    v11711/423501/451203"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/324501/451023 v11738/324501/451023"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows032From000
end
end
end
end

/- ENReplay.Batches.GluingBlock183.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v07011 v08538;v07017 v08556;v07031 v08544;v07024 v08563;v05409 v06256;v05421 v06263;v05416 v06\
    214;v05435 v06291;v08227 v08712;v08246 v08733;v08239 v08719;v08234 v08663;v08260 v08740;v0949\
    2 v09600;v09496 v09607;v09504 v09560;v09501 v09586;v09758 v10030;v09747 v09890;v09785 v10037;v\
    09781 v09932;v09770 v09967;v09534 v09706;v09541 v09713;v09513 v09638;v09553 v09692;v09548 v096\
    78;v09981 v10178;v09876 v10124;v09988 v10185;v09827 v10084;v09953 v10164;v09918 v10150"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v07011/023145/031245 v08538/305412/145032;v07017/023154/031254 v08556/305421/154032;v07031/023\
    145/031245 v08544/305412/145032;v07024/023154/031254 v08563/305421/154032;v05409/305124/13405\
    2 v06256/405312/145302;v05421/305124/134052 v06263/405312/145302;v05416/405213/143502 v06214/4\
    05312/145302;v05435/305124/134052 v06291/405312/145302;v08227/105243/103542 v08712/305421/1540\
    32;v08246/105243/103542 v08733/305421/154032;v08239/105243/103542 v08719/305421/154032;v08234/\
    105243/103542 v08663/305421/154032;v08260/105243/103542 v08740/305421/154032;v09492/042153/032\
    514 v09600/324510/541023;v09496/504312/145320 v09607/423501/451203;v09504/150234/203451 v09560\
    /324510/541023;v09501/132054/302154 v09586/324510/541023;v09758/042153/032514 v10030/324510/54\
    1023;v09747/042153/032514 v09890/324510/541023;v09785/042153/032514 v10037/324510/541023;v0978\
    1/324510/541023 v09932/324510/541023;v09770/315420/514032 v09967/324510/541023;v09534/405321/1\
    54302 v09706/315420/514032;v09541/405321/154302 v09713/315420/514032;v09513/405321/154302 v096\
    38/315420/514032;v09553/405321/154302 v09692/324510/541023;v09548/405321/154302 v09678/315420/\
    514032;v09981/315420/514032 v10178/315420/514032;v09876/315420/514032 v10124/315420/514032;v09\
    988/315420/514032 v10185/315420/514032;v09827/315420/514032 v10084/315420/514032;v09953/315420\
    /514032 v10164/324510/541023;v09918/315420/514032 v10150/315420/514032"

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
    4 v09560;v09501 v09548;v09504 v09553;v09765 v09995;v09747 v09876;v09774 v10002;v09770 v09918;v\
    09781 v09953;v09567 v09720;v09593 v09725;v09527 v09652;v09586 v09678;v09560 v09692;v09995 v101\
    92;v09890 v10124;v10016 v10197;v09841 v10098;v09967 v10150;v09932 v10164"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v07044/023145/031245 v08630/305412/145032;v07064/023145/031245 v08582/305412/145032;v07057/02\
    3145/031245 v08636/305412/145032;v05442/305124/134052 v06284/405312/145302;v05459/405213/14350\
    2 v06319/405312/145302;v05435/405213/143502 v06242/405312/145302;v05485/405213/143502 v06389/4\
    05312/145302;v08253/105243/103542 v08747/305421/154032;v08301/105243/103542 v08852/305421/1540\
    32;v08284/105243/103542 v08789/305421/154032;v08260/305421/154032 v08698/305421/154032;v08320/\
    105243/103542 v08873/305421/154032;v09496/042153/032514 v09567/423501/451203;v09504/051243/023\
    541 v09560/423501/451203;v09501/051243/023541 v09548/423501/451203;v09504/132054/302154 v09553\
    /423501/451203;v09765/042153/032514 v09995/324510/541023;v09747/051243/023541 v09876/324510/54\
    1023;v09774/051243/023541 v10002/324510/541023;v09770/324510/541023 v09918/324510/541023;v0978\
    1/315420/514032 v09953/324510/541023;v09567/405321/154302 v09720/315420/514032;v09593/405321/1\
    54302 v09725/324510/541023;v09527/315420/514032 v09652/315420/514032;v09586/315420/514032 v096\
    78/324510/541023;v09560/315420/514032 v09692/315420/514032;v09995/315420/514032 v10192/315420/\
    514032;v09890/315420/514032 v10124/324510/541023;v10016/315420/514032 v10197/324510/541023;v09\
    841/315420/514032 v10098/315420/514032;v09967/315420/514032 v10150/324510/541023;v09932/315420\
    /514032 v10164/315420/514032"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v07091 v08570;v07084 v08589;v05421 v06263;v05449 v06298;v05421 v06221;v05459 v06326;v08239 v\
    08719;v08279 v08775;v08274 v08761;v08239 v08670;v08284 v08782;v09496 v09607;v09492 v09600;v094\
    96 v09567;v09504 v09593;v09785 v10037;v09754 v09897;v09792 v10044;v09785 v09939;v09774 v09974;\
    v09541 v09713;v09574 v09732;v09520 v09645;v09581 v09699;v09553 v09685;v09988 v10185;v09883 v10\
    131;v10009 v10204;v09834 v10091;v09960 v10171;v09925 v10157"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v07091/023145/031245 v08570/305412/145032;v07084/023154/031254 v08589/305421/154032;v05421/3\
    05124/134052 v06263/405312/145302;v05449/405213/143502 v06298/405312/145302;v05421/405213/1435\
    02 v06221/405312/145302;v05459/305124/134052 v06326/405312/145302;v08239/105243/103542 v08719/\
    305421/154032;v08279/105243/103542 v08775/305421/154032;v08274/105243/103542 v08761/305421/154\
    032;v08239/305421/154032 v08670/305421/154032;v08284/305421/154032 v08782/305421/154032;v09496\
    /504312/145320 v09607/423501/451203;v09492/240135/230415 v09600/423501/451203;v09496/240135/23\
    0415 v09567/324510/541023;v09504/240135/230415 v09593/324510/541023;v09785/042153/032514 v1003\
    7/324510/541023;v09754/315420/514032 v09897/324510/541023;v09792/315420/514032 v10044/324510/5\
    41023;v09785/324510/541023 v09939/324510/541023;v09774/315420/514032 v09974/324510/541023;v095\
    41/405321/154302 v09713/315420/514032;v09574/405321/154302 v09732/315420/514032;v09520/405321/\
    154302 v09645/315420/514032;v09581/405321/154302 v09699/324510/541023;v09553/315420/514032 v09\
    685/315420/514032;v09988/315420/514032 v10185/315420/514032;v09883/315420/514032 v10131/315420\
    /514032;v10009/315420/514032 v10204/315420/514032;v09834/315420/514032 v10091/315420/514032;v0\
    9960/315420/514032 v10171/324510/541023;v09925/315420/514032 v10157/315420/514032"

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
      8308 v08859;v08291 v08796;v08267 v08705;v08325 v08880;v09504 v09593;v09501 v09586;v0950\
      4 v09553;v09496 v09581;v09774 v10016;v09754 v09883;v09796 v10023;v09774 v09925;v09785 v0\
      9960;v09560 v09725;v09586 v09739;v09527 v09659;v09593 v09685;v09567 v09699;v10002 v10197\
      \x3bv09897 v10131;v10023 v10211;v09848 v10105;v09974 v10157;v09939 v10171"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v07078/023145/031245 v08650/305412/145032;v05428/305124/134052 v06277/405312/145302;v05454/\
    405213/143502 v06312/405312/145302;v05428/405213/143502 v06235/405312/145302;v05471/305124/134\
    052 v06375/405312/145302;v08267/105243/103542 v08754/305421/154032;v08308/105243/103542 v08859\
    /305421/154032;v08291/105243/103542 v08796/305421/154032;v08267/305421/154032 v08705/305421/15\
    4032;v08325/305421/154032 v08880/305421/154032;v09504/042153/032514 v09593/423501/451203;v0950\
    1/231045/320145 v09586/423501/451203;v09504/231045/320145 v09553/324510/541023;v09496/231045/3\
    20145 v09581/423501/451203;v09774/042153/032514 v10016/324510/541023;v09754/324510/541023 v098\
    83/324510/541023;v09796/315420/514032 v10023/324510/541023;v09774/324510/541023 v09925/324510/\
    541023;v09785/315420/514032 v09960/324510/541023;v09560/405321/154302 v09725/315420/514032;v09\
    586/405321/154302 v09739/315420/514032;v09527/405321/154302 v09659/315420/514032;v09593/315420\
    /514032 v09685/324510/541023;v09567/315420/514032 v09699/315420/514032;v10002/315420/514032 v1\
    0197/315420/514032;v09897/315420/514032 v10131/324510/541023;v10023/315420/514032 v10211/31542\
    0/514032;v09848/315420/514032 v10105/315420/514032;v09974/315420/514032 v10157/324510/541023;v\
    09939/315420/514032 v10171/315420/514032"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v04098 v04596;v04104 v04602;v04079 v04571;v04109 v04613;v05581 v06508;v05602 v06536;v0558\
    8 v06515;v05504 v06417;v05595 v06529;v05449 v06298;v05421 v06263;v05459 v06319;v05454 v06312;v\
    07594 v07841;v07607 v07801;v07601 v07848;v07612 v07808;v07581 v07768;v05616 v06550;v05588 v065\
    15;v05511 v06424;v05630 v06571;v05623 v06564;v07678 v08041;v07691 v08001;v07685 v08048;v07637 \
    v07898;v07696 v08008;v07665 v07968"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v04098/405123/134502 v04596/405312/145302;v04104/405123/134502 v04602/405312/145302;v04079\
    /405132/135402 v04571/405321/154302;v04109/405132/135402 v04613/405321/154302;v05581/405231/15\
    3402 v06508/405321/154302;v05602/405231/153402 v06536/405321/154302;v05588/405231/153402 v0651\
    5/405321/154302;v05504/405231/153402 v06417/405321/154302;v05595/405231/153402 v06529/405321/1\
    54302;v05449/503142/135240 v06298/504321/154320;v05421/503142/135240 v06263/504321/154320;v054\
    59/504231/153420 v06319/504321/154320;v05454/503142/135240 v06312/504321/154320;v07594/405231/\
    153402 v07841/415320/514302;v07607/405231/153402 v07801/415320/514302;v07601/405231/153402 v07\
    848/415320/514302;v07612/405231/153402 v07808/514320/514320;v07581/415320/514302 v07768/415320\
    /514302;v05616/504231/153420 v06550/504321/154320;v05588/504231/153420 v06515/504321/154320;v0\
    5511/504231/153420 v06424/504321/154320;v05630/504231/153420 v06571/504321/154320;v05623/50423\
    1/153420 v06564/504321/154320;v07678/405231/153402 v08041/415320/514302;v07691/405231/153402 v\
    08001/415320/514302;v07685/405231/153402 v08048/415320/514302;v07637/405231/153402 v07898/4153\
    20/514302;v07696/405231/153402 v08008/514320/514320;v07665/415320/514302 v07968/415320/514302"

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
    1 v06424;v05623 v06564;v05421 v06263;v05409 v06256;v05442 v06284;v05428 v06277;v07601 v07848;v\
    07612 v07808;v07594 v07841;v07607 v07801;v07581 v07768;v05588 v06515;v05581 v06508;v05504 v064\
    17;v05602 v06536;v05595 v06529;v07685 v08048;v07696 v08008;v07678 v08041;v07637 v07898;v07691 \
    v08001;v07665 v07968"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v04098/504123/134520 v04596/504312/145320;v04079/504132/135420 v04571/504321/154320;v0410\
    9/504132/135420 v04613/504321/154320;v05588/405231/153402 v06515/405321/154302;v05630/405231/1\
    53402 v06571/405321/154302;v05616/405231/153402 v06550/405321/154302;v05511/405231/153402 v064\
    24/405321/154302;v05623/405231/153402 v06564/405321/154302;v05421/503142/135240 v06263/504321/\
    154320;v05409/503142/135240 v06256/504321/154320;v05442/503142/135240 v06284/504321/154320;v05\
    428/503142/135240 v06277/504321/154320;v07601/405231/153402 v07848/415320/514302;v07612/504231\
    /153420 v07808/415320/514302;v07594/504231/153420 v07841/514320/514320;v07607/504231/153420 v0\
    7801/514320/514320;v07581/514320/514320 v07768/514320/514320;v05588/504231/153420 v06515/50432\
    1/154320;v05581/504231/153420 v06508/504321/154320;v05504/504231/153420 v06417/504321/154320;v\
    05602/504231/153420 v06536/504321/154320;v05595/504231/153420 v06529/504321/154320;v07685/4052\
    31/153402 v08048/415320/514302;v07696/504231/153420 v08008/415320/514302;v07678/504231/153420 \
    v08041/514320/514320;v07637/504231/153420 v07898/514320/514320;v07691/504231/153420 v08001/514\
    320/514320;v07665/514320/514320 v07968/514320/514320"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v04074 v04566;v04092 v04590;v05546 v06466;v05567 v06494;v05553 v06473;v05497 v06410;v055\
    60 v06487;v05421 v06221;v05416 v06214;v05435 v06242;v05428 v06235;v07570 v07828;v07581 v07794;\
    v07570 v07828;v07581 v07794;v07577 v07762;v05553 v06473;v05546 v06466;v05497 v06410;v05567 v06\
    494;v05560 v06487;v07654 v08028;v07665 v07994;v07654 v08028;v07631 v07892;v07665 v07994;v0766\
    1 v07962"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v04074/405123/134502 v04566/405312/145302;v04092/405123/134502 v04590/405312/145302;v055\
    46/405231/153402 v06466/405321/154302;v05567/405231/153402 v06494/405321/154302;v05553/405231/\
    153402 v06473/405321/154302;v05497/405231/153402 v06410/405321/154302;v05560/405231/153402 v06\
    487/405321/154302;v05421/504231/153420 v06221/504321/154320;v05416/503142/135240 v06214/504321\
    /154320;v05435/504231/153420 v06242/504321/154320;v05428/504231/153420 v06235/504321/154320;v0\
    7570/405231/153402 v07828/415320/514302;v07581/405231/153402 v07794/415320/514302;v07570/50423\
    1/153420 v07828/514320/514320;v07581/504231/153420 v07794/514320/514320;v07577/405231/153402 v\
    07762/415320/514302;v05553/504231/153420 v06473/504321/154320;v05546/504231/153420 v06466/5043\
    21/154320;v05497/504231/153420 v06410/504321/154320;v05567/504231/153420 v06494/504321/154320;\
    v05560/504231/153420 v06487/504321/154320;v07654/405231/153402 v08028/415320/514302;v07665/405\
    231/153402 v07994/415320/514302;v07654/504231/153420 v08028/514320/514320;v07631/405231/15340\
    2 v07892/415320/514302;v07665/504231/153420 v07994/514320/514320;v07661/405231/153402 v07962/4\
    15320/514302"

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
      7;v05459 v06326;v05435 v06291;v05485 v06389;v05471 v06375;v07616 v07854;v07616 v07815;v0\
      7616 v07854;v07616 v07815;v07588 v07775;v05637 v06578;v05609 v06543;v05532 v06452;v0567\
      2 v06641;v05658 v06627;v07700 v08054;v07700 v08015;v07700 v08054;v07644 v07905;v07700 v0\
      8015;v07672 v07975"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v04122/405123/134502 v04637/405312/145302;v05609/405231/153402 v06543/405321/15430\
      2;v05672/405231/153402 v06641/405321/154302;v05637/405231/153402 v06578/405321/154302;v0\
      5532/405231/153402 v06452/405321/154302;v05658/405231/153402 v06627/405321/154302;v05459\
      /503142/135240 v06326/504321/154320;v05435/503142/135240 v06291/504321/154320;v05485/503\
      142/135240 v06389/504321/154320;v05471/503142/135240 v06375/504321/154320;v07616/405231/\
      153402 v07854/415320/514302;v07616/415320/514302 v07815/415320/514302;v07616/504231/1534\
      20 v07854/514320/514320;v07616/514320/514320 v07815/514320/514320;v07588/415320/514302 v\
      07775/415320/514302;v05637/504231/153420 v06578/504321/154320;v05609/504231/153420 v0654\
      3/504321/154320;v05532/504231/153420 v06452/504321/154320;v05672/504231/153420 v06641/50\
      4321/154320;v05658/504231/153420 v06627/504321/154320;v07700/405231/153402 v08054/415320\
      /514302;v07700/415320/514302 v08015/415320/514302;v07700/504231/153420 v08054/514320/514\
      320;v07644/405231/153402 v07905/415320/514302;v07700/514320/514320 v08015/514320/514320;\
      v07672/415320/514302 v07975/415320/514302"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v08392 v08970;v08404 v08988;v08398 v08976;v08350 v08921;v08411 v08995;v09574 v09732;v0\
    9541 v09713;v09593 v09725;v09586 v09739;v10373 v10705;v10293 v10516;v10380 v10712;v10340 v1056\
    5;v10326 v10607;v09666 v10247;v09673 v10254;v09624 v10226;v09685 v10264;v09678 v10259;v10656 v\
    10891;v10502 v10811;v10663 v10898;v10446 v10766;v10593 v10858;v10551 v10844"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v08392/305412/145032 v08970/305412/145032;v08404/305421/154032 v08988/305421/154032;v0\
    8398/305412/145032 v08976/305412/145032;v08350/305421/154032 v08921/305421/154032;v08411/30542\
    1/154032 v08995/305421/154032;v09574/504312/145320 v09732/513402/415230;v09541/504312/145320 v\
    09713/513402/415230;v09593/504312/145320 v09725/423501/451203;v09586/504312/145320 v09739/5134\
    02/415230;v10373/315420/514032 v10705/324510/541023;v10293/315420/514032 v10516/324510/541023;\
    v10380/315420/514032 v10712/324510/541023;v10340/324510/541023 v10565/324510/541023;v10326/315\
    420/514032 v10607/324510/541023;v09666/405321/154302 v10247/405321/154302;v09673/504312/14532\
    0 v10254/504312/145320;v09624/405321/154302 v10226/405321/154302;v09685/405321/154302 v10264/4\
    05321/154302;v09678/405321/154302 v10259/405321/154302;v10656/315420/514032 v10891/315420/5140\
    32;v10502/315420/514032 v10811/315420/514032;v10663/315420/514032 v10898/315420/514032;v10446/\
    315420/514032 v10766/315420/514032;v10593/315420/514032 v10858/324510/541023;v10551/315420/514\
    032 v10844/315420/514032"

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
    09586 v09678;v09593 v09685;v10387 v10670;v10293 v10502;v10392 v10677;v10326 v10551;v10340 v105\
    93;v09699 v10271;v09685 v10264;v09659 v10240;v09739 v10259;v09725 v10264;v10670 v10905;v10516 \
    v10811;v10691 v10910;v10460 v10780;v10607 v10844;v10565 v10858"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v08452/305412/145032 v09062/305412/145032;v08424/305412/145032 v09014/305412/145\
      032;v08378/305421/154032 v08956/305421/154032;v08458/305412/145032 v09068/305412/145032;\
      v09581/504312/145320 v09699/423501/451203;v09553/504312/145320 v09692/423501/451203;v095\
      86/513402/415230 v09678/423501/451203;v09593/513402/415230 v09685/423501/451203;v10387/3\
      15420/514032 v10670/324510/541023;v10293/324510/541023 v10502/324510/541023;v10392/32451\
      0/541023 v10677/324510/541023;v10326/324510/541023 v10551/324510/541023;v10340/315420/51\
      4032 v10593/324510/541023;v09699/405321/154302 v10271/405321/154302;v09685/504312/14532\
      0 v10264/504312/145320;v09659/405321/154302 v10240/315420/514032;v09739/504312/145320 v1\
      0259/324510/541023;v09725/405321/154302 v10264/423501/451203;v10670/315420/514032 v10905\
      /315420/514032;v10516/315420/514032 v10811/324510/541023;v10691/315420/514032 v10910/324\
      510/541023;v10460/315420/514032 v10780/315420/514032;v10607/315420/514032 v10844/324510/\
      541023;v10565/315420/514032 v10858/315420/514032"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block183.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v08418 v09002;v08357 v08928;v08431 v09021;v09541 v09713;v09534 v09706;v09567 v09720;\
    v09560 v09725;v10380 v10712;v10300 v10523;v10399 v10719;v10347 v10572;v10333 v10614;v09673 v10\
    254;v09666 v10247;v09631 v10233;v09699 v10271;v09692 v10264;v10663 v10898;v10509 v10818;v1068\
    4 v10917;v10453 v10773;v10600 v10865;v10558 v10851"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v08418/305412/145032 v09002/305412/145032;v08357/305421/154032 v08928/305421/154032;\
    v08431/305421/154032 v09021/305421/154032;v09541/504312/145320 v09713/513402/415230;v09534/504\
    312/145320 v09706/513402/415230;v09567/504312/145320 v09720/513402/415230;v09560/504312/14532\
    0 v09725/513402/415230;v10380/315420/514032 v10712/324510/541023;v10300/315420/514032 v10523/3\
    24510/541023;v10399/315420/514032 v10719/324510/541023;v10347/324510/541023 v10572/324510/5410\
    23;v10333/315420/514032 v10614/324510/541023;v09673/504312/145320 v10254/504312/145320;v09666/\
    504312/145320 v10247/504312/145320;v09631/405321/154302 v10233/405321/154302;v09699/504312/145\
    320 v10271/504312/145320;v09692/504312/145320 v10264/315420/514032;v10663/315420/514032 v10898\
    /315420/514032;v10509/315420/514032 v10818/315420/514032;v10684/315420/514032 v10917/315420/51\
    4032;v10453/315420/514032 v10773/315420/514032;v10600/315420/514032 v10865/324510/541023;v1055\
    8/315420/514032 v10851/315420/514032"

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
    ";;;;;;;;;;;v08344 v08915;v08385 v08963;v09520 v09645;v09513 v09638;v09527 v09652;v09527 v\
      09659;v10359 v10642;v10288 v10495;v10366 v10649;v10319 v10544;v10319 v10586;v09631 v1023\
      3;v09624 v10226;v09619 v10221;v09659 v10240;v09652 v10240;v10628 v10877;v10495 v10806;v1\
      0635 v10884;v10439 v10759;v10586 v10837;v10544 v10837"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v08344/305412/145032 v08915/305412/145032;v08385/305412/145032 v08963/305412/1\
      45032;v09520/504312/145320 v09645/513402/415230;v09513/504312/145320 v09638/513402/41523\
      0;v09527/513402/415230 v09652/513402/415230;v09527/504312/145320 v09659/513402/415230;v1\
      0359/315420/514032 v10642/324510/541023;v10288/315420/514032 v10495/324510/541023;v10366\
      /315420/514032 v10649/324510/541023;v10319/324510/541023 v10544/324510/541023;v10319/315\
      420/514032 v10586/324510/541023;v09631/504312/145320 v10233/504312/145320;v09624/504312/\
      145320 v10226/504312/145320;v09619/504312/145320 v10221/504312/145320;v09659/504312/1453\
      20 v10240/513402/415230;v09652/504312/145320 v10240/504312/145320;v10628/315420/514032 v\
      10877/315420/514032;v10495/315420/514032 v10806/315420/514032;v10635/315420/514032 v1088\
      4/315420/514032;v10439/315420/514032 v10759/315420/514032;v10586/315420/514032 v10837/32\
      4510/541023;v10544/315420/514032 v10837/315420/514032"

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

end EN.Certificate.ReplayGluingRows.Block183.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block183 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block183



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block183.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block183.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block183.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block183.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block183.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block183.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block183.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block183.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block183
end
end
