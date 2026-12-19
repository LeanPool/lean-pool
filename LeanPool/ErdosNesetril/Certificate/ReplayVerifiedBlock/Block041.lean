/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block041.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block040Matrix

/-! Check gluing witnesses and assemble the verified table for block 041. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock041.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block041



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01726 v01807;v01738 v01819;v01738 v01819;v10333 v10558 v10614 v10851;v10326 v10551 v10607 v10\
    844;v10340 v10565 v10593 v10858;v10319 v10544 v10586 v10837"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v01726/23401/34012 v01807/23401/34012;v01738/23401/34012 v01819/23401/34012;v01738/24301/\
      34021 v01819/24301/34021;v10333/453012/345201 v10558/453012/345201 v10614/543021/354210 \
      v10851/453012/345201;v10326/453012/345201 v10551/453012/345201 v10607/543021/354210 v108\
      44/453012/345201;v10340/453012/345201 v10565/453012/345201 v10593/543021/354210 v10858/4\
      53012/345201;v10319/453012/345201 v10544/453012/345201 v10586/543021/354210 v10837/45301\
      2/345201"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 7) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row000From000Check : ∀ j : Fin 7,
    0 ≤ j.val + 0 → treeProgramGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel


theorem Row000From000OK (j : Fin 7) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block041
end

section
namespace EN.Certificate.ReplayGluingRows.Block041



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v01726 v01807;v01738 v01819;v10347 v10600 v10572 v10865;v10340 v10593 v10565 v10858;v10326 v1\
    0607 v10551 v10844;v10319 v10586 v10544 v10837"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v01726/32401/34102 v01807/32401/34102;v01738/42301/34120 v01819/42301/34120;v10347/543021/354\
    210 v10600/453012/345201 v10572/543021/354210 v10865/543021/354210;v10340/543021/354210 v10593\
    /453012/345201 v10565/543021/354210 v10858/543021/354210;v10326/543021/354210 v10607/453012/34\
    5201 v10551/543021/354210 v10844/543021/354210;v10319/543021/354210 v10586/453012/345201 v1054\
    4/543021/354210 v10837/543021/354210"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 7) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 7) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Tail : ∀ j : Fin 6, Row001From000Claim (indexAfter (n := 7) 1 j) := by
  decide +kernel

theorem Row001From000Check : ∀ j : Fin 7, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 7) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block041
end

section
namespace EN.Certificate.ReplayGluingRows.Block041



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01726 v01807;v10300 v10509 v10523 v10818;v10293 v10502 v10516 v10811;v10293 v10516 v10502 v\
    10811;v10288 v10495 v10495 v10806"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v01726/34201/34201 v01807/34201/34201;v10300/453012/345201 v10509/453012/345201 v10523/54302\
    1/354210 v10818/453012/345201;v10293/453012/345201 v10502/453012/345201 v10516/543021/354210 v\
    10811/453012/345201;v10293/543021/354210 v10516/453012/345201 v10502/543021/354210 v10811/5430\
    21/354210;v10288/453012/345201 v10495/453012/345201 v10495/543021/354210 v10806/453012/345201"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 7) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 7) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Tail : ∀ j : Fin 5, Row002From000Claim (indexAfter (n := 7) 2 j) := by
  decide +kernel

theorem Row002From000Check : ∀ j : Fin 7, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 7) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block041
end

section
namespace EN.Certificate.ReplayGluingRows.Block041



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v37052 v37080 v37117 v37172 v37117 v37172 v37509 v37536 v37090 v38744 v37201 v38786 v37201 \
    v38786 v37544 v39822;v37046 v37074 v37116 v37171 v37110 v37164 v37505 v37532 v37088 v38738 v37\
    200 v38785 v37198 v38779 v37542 v39818;v37048 v37081 v37112 v37173 v37124 v37193 v37507 v3753\
    7 v37076 v38740 v37166 v38781 v37189 v38793 v37534 v39820;v37042 v37066 v37104 v37170 v37102 v\
    37155 v37501 v37524 v37068 v38734 v37157 v38773 v37183 v38771 v37528 v39814"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v37052/5641203/5346201 v37080/5640312/3564201 v37117/5640312/3564201 v37172/5640312/356420\
    1 v37117/5641203/5346201 v37172/5641203/5346201 v37509/5640213/3546201 v37536/5640213/3546201 \
    v37090/6543021/4653210 v38744/5641203/5346201 v37201/6542130/6435210 v38786/5640312/3564201 v3\
    7201/6543021/4653210 v38786/5641203/5346201 v37544/6542031/4635210 v39822/5640213/3546201;v370\
    46/5641203/5346201 v37074/5641203/5346201 v37116/5640312/3564201 v37171/5640312/3564201 v37110\
    /5641203/5346201 v37164/5641203/5346201 v37505/5641203/5346201 v37532/5641203/5346201 v37088/6\
    543021/4653210 v38738/5641203/5346201 v37200/6542130/6435210 v38785/5640312/3564201 v37198/654\
    3021/4653210 v38779/5641203/5346201 v37542/6543021/4653210 v39818/5641203/5346201;v37048/65421\
    30/6435210 v37081/5640312/3564201 v37112/6542130/6435210 v37173/5640312/3564201 v37124/6543021\
    /4653210 v37193/5641203/5346201 v37507/6542130/6435210 v37537/5640312/3564201 v37076/6542130/6\
    435210 v38740/6542130/6435210 v37166/6542130/6435210 v38781/6542130/6435210 v37189/6543021/465\
    3210 v38793/6543021/4653210 v37534/6542130/6435210 v39820/6542130/6435210;v37042/5641203/53462\
    01 v37066/5641203/5346201 v37104/6542130/6435210 v37170/5640312/3564201 v37102/5641203/534620\
    1 v37155/5641203/5346201 v37501/5641302/5364201 v37524/5641302/5364201 v37068/6542130/6435210 \
    v38734/5641203/5346201 v37157/6542130/6435210 v38773/6542130/6435210 v37183/6543021/4653210 v3\
    8771/5641203/5346201 v37528/6543120/6453210 v39814/5641302/5364201"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 7) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 7) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Tail : ∀ j : Fin 4, Row003From000Claim (indexAfter (n := 7) 3 j) := by
  decide +kernel

theorem Row003From000Check : ∀ j : Fin 7, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 7) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block041
end

section
namespace EN.Certificate.ReplayGluingRows.Block041



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v37045 v37073 v37109 v37163 v37109 v37163 v37504 v37531 v37087 v38737 v37197 v38778 v3719\
    7 v38778 v37541 v39817;v37047 v37075 v37111 v37165 v37123 v37188 v37506 v37533 v37075 v38739 v\
    37165 v38780 v37188 v38792 v37533 v39819;v37041 v37065 v37103 v37162 v37101 v37154 v37500 v375\
    23 v37067 v38733 v37156 v38772 v37182 v38770 v37527 v39813"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v37045/5641203/5346201 v37073/5640312/3564201 v37109/5640312/3564201 v37163/5640312/356420\
    1 v37109/5641203/5346201 v37163/5641203/5346201 v37504/5640213/3546201 v37531/5640213/3546201 \
    v37087/6543021/4653210 v38737/5641203/5346201 v37197/6542130/6435210 v38778/5640312/3564201 v3\
    7197/6543021/4653210 v38778/5641203/5346201 v37541/6542031/4635210 v39817/5640213/3546201;v370\
    47/5640312/3564201 v37075/5640312/3564201 v37111/6542130/6435210 v37165/5640312/3564201 v37123\
    /5641203/5346201 v37188/5641203/5346201 v37506/5640312/3564201 v37533/5640312/3564201 v37075/6\
    542130/6435210 v38739/5640312/3564201 v37165/6542130/6435210 v38780/6542130/6435210 v37188/654\
    3021/4653210 v38792/5641203/5346201 v37533/6542130/6435210 v39819/5640312/3564201;v37041/56412\
    03/5346201 v37065/5641203/5346201 v37103/6542130/6435210 v37162/5640312/3564201 v37101/5641203\
    /5346201 v37154/5641203/5346201 v37500/5641302/5364201 v37523/5641302/5364201 v37067/6542130/6\
    435210 v38733/5641203/5346201 v37156/6542130/6435210 v38772/6542130/6435210 v37182/6543021/465\
    3210 v38770/5641203/5346201 v37527/6543120/6453210 v39813/5641302/5364201"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 7) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 7) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Tail : ∀ j : Fin 3, Row004From000Claim (indexAfter (n := 7) 4 j) := by
  decide +kernel

theorem Row004From000Check : ∀ j : Fin 7, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 7) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block041
end

section
namespace EN.Certificate.ReplayGluingRows.Block041



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v37045 v37087 v37109 v37197 v37109 v37197 v37504 v37541 v37073 v38737 v37163 v38778 v3716\
    3 v38778 v37531 v39817;v37041 v37067 v37101 v37182 v37103 v37156 v37500 v37527 v37065 v38733 v\
    37154 v38770 v37162 v38772 v37523 v39813"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v37045/6543021/4653210 v37087/5640312/3564201 v37109/6542130/6435210 v37197/5640312/35642\
    01 v37109/6543021/4653210 v37197/5641203/5346201 v37504/6542031/4635210 v37541/5640213/354620\
    1 v37073/6543021/4653210 v38737/6543021/4653210 v37163/6542130/6435210 v38778/6542130/6435210 \
    v37163/6543021/4653210 v38778/6543021/4653210 v37531/6542031/4635210 v39817/6542031/4635210;v3\
    7041/6542130/6435210 v37067/5641203/5346201 v37101/6542130/6435210 v37182/5640312/3564201 v371\
    03/5641203/5346201 v37156/5641203/5346201 v37500/6543120/6453210 v37527/5641302/5364201 v37065\
    /6542130/6435210 v38733/6542130/6435210 v37154/6542130/6435210 v38770/6542130/6435210 v37162/6\
    543021/4653210 v38772/5641203/5346201 v37523/6543120/6453210 v39813/6543120/6453210"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 7) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 7) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Tail : ∀ j : Fin 2, Row005From000Claim (indexAfter (n := 7) 5 j) := by
  decide +kernel

theorem Row005From000Check : ∀ j : Fin 7, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 7) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block041
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block041 -/
section
/- EN.Certificate.ReplayGluingRows.Block041.Row006From000 -/
section
noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block041



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v37040 v37064 v37100 v37153 v37100 v37153 v37499 v37522 v37064 v38732 v37153 v38769 v371\
    53 v38769 v37522 v39812"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v37040/5641203/5346201 v37064/5640312/3564201 v37100/6542130/6435210 v37153/5640312/3564\
    201 v37100/5641203/5346201 v37153/5641203/5346201 v37499/5640213/3546201 v37522/5640213/354620\
    1 v37064/6543021/4653210 v38732/5641203/5346201 v37153/6542130/6435210 v38769/6542130/6435210 \
    v37153/6543021/4653210 v38769/5641203/5346201 v37522/6542031/4635210 v39812/5640213/3546201"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 7) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 7) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Tail : ∀ j : Fin 1, Row006From000Claim (indexAfter (n := 7) 6 j) := by
  decide +kernel

theorem Row006From000Check : ∀ j : Fin 7, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 7) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block041
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block041 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block041



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block041.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block041.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block041.Row000From000,
  EN.Certificate.ReplayGluingRows.Block041.Row001From000,
  EN.Certificate.ReplayGluingRows.Block041.Row002From000,
  EN.Certificate.ReplayGluingRows.Block041.Row003From000,
  EN.Certificate.ReplayGluingRows.Block041.Row004From000,
  EN.Certificate.ReplayGluingRows.Block041.Row005From000,
  EN.Certificate.ReplayGluingRows.Block041.Row006From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block041.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block041.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block041.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block041.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block041.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block041.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block041.Row006From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block041.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block041.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block041.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block041.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block041
end
end
end
