/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block140.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block123.Rows000From000.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block095Matrix

/-! Check gluing witnesses and assemble the verified table for block 148. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock148.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block148.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v07469 v07559;v07432 v07522;v07462 v07552;v07462 v07552;v07623 v07707;v07616 v07700;v07616 v07\
    700;v07588 v07672;v07861 v08061;v07743 v07943;v07815 v08015;v07815 v08015;v07775 v07975"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v07469/245301/450312 v07559/245301/450312;v07432/245310/540312 v07522/245310/540312;v07462/245\
    310/540312 v07552/245310/540312;v07462/254310/540321 v07552/254310/540321;v07623/345201/45301\
    2 v07707/345201/453012;v07616/245310/540312 v07700/245310/540312;v07616/254310/540321 v07700/2\
    54310/540321;v07588/245310/540312 v07672/245310/540312;v07861/245310/540312 v08061/245310/5403\
    12;v07743/245310/540312 v07943/245310/540312;v07815/245310/540312 v08015/245310/540312;v07815/\
    254310/540321 v08015/254310/540321;v07775/245310/540312 v07975/245310/540312"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row000From000Check : ∀ j : Fin 13,
    0 ≤ j.val + 0 → treeProgramGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel


theorem Row000From000OK (j : Fin 13) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v07420 v07510;v07425 v07515;v07425 v07515;v07588 v07672;v07581 v07665;v07581 v07665;v07577 v0\
    7661;v07835 v08035;v07730 v07930;v07794 v07994;v07794 v07994;v07762 v07962"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v07420/245301/450312 v07510/245301/450312;v07425/245301/450312 v07515/245301/450312;v07425/25\
    4301/450321 v07515/254301/450321;v07588/345201/453012 v07672/345201/453012;v07581/345201/45301\
    2 v07665/345201/453012;v07581/354201/453021 v07665/354201/453021;v07577/345201/453012 v07661/3\
    45201/453012;v07835/245310/540312 v08035/245310/540312;v07730/245310/540312 v07930/245310/5403\
    12;v07794/245310/540312 v07994/245310/540312;v07794/254310/540321 v07994/254310/540321;v07762/\
    245310/540312 v07962/245310/540312"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Tail : ∀ j : Fin 12, Row001From000Claim (indexAfter (n := 13) 1 j) := by
  decide +kernel

theorem Row001From000Check : ∀ j : Fin 13, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 13) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block148.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block148.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v07451 v07541;v07457 v07547;v07616 v07700;v07607 v07691;v07612 v07696;v07581 v07665;v07854 v\
    08054;v07736 v07936;v07801 v08001;v07808 v08008;v07768 v07968"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v07451/245301/450312 v07541/245301/450312;v07457/245301/450312 v07547/245301/450312;v07616/3\
    45201/453012 v07700/345201/453012;v07607/345201/453012 v07691/345201/453012;v07612/345201/4530\
    12 v07696/345201/453012;v07581/245310/540312 v07665/245310/540312;v07854/245310/540312 v08054/\
    245310/540312;v07736/245310/540312 v07936/245310/540312;v07801/245310/540312 v08001/245310/540\
    312;v07808/254310/540321 v08008/254310/540321;v07768/245310/540312 v07968/245310/540312"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Tail : ∀ j : Fin 11, Row002From000Claim (indexAfter (n := 13) 2 j) := by
  decide +kernel

theorem Row002From000Check : ∀ j : Fin 13, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 13) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v07451 v07541;v07616 v07700;v07612 v07696;v07607 v07691;v07581 v07665;v07854 v08054;v07736 \
    v07936;v07808 v08008;v07801 v08001;v07768 v07968"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v07451/254301/450321 v07541/254301/450321;v07616/354201/453021 v07700/354201/453021;v07612/\
    354201/453021 v07696/354201/453021;v07607/354201/453021 v07691/354201/453021;v07581/254310/540\
    321 v07665/254310/540321;v07854/254310/540321 v08054/254310/540321;v07736/254310/540321 v07936\
    /254310/540321;v07808/245310/540312 v08008/245310/540312;v07801/254310/540321 v08001/254310/54\
    0321;v07768/254310/540321 v07968/254310/540321"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Tail : ∀ j : Fin 10, Row003From000Claim (indexAfter (n := 13) 3 j) := by
  decide +kernel

theorem Row003From000Check : ∀ j : Fin 13, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 13) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block148.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block148.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v07469 v07559;v07462 v07552;v07462 v07552;v07432 v07522;v07861 v08061;v07775 v07975;v0781\
    5 v08015;v07815 v08015;v07743 v07943"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v07469/345201/453012 v07559/345201/453012;v07462/345210/543012 v07552/345210/543012;v07462\
    /354210/543021 v07552/354210/543021;v07432/345210/543012 v07522/345210/543012;v07861/345210/54\
    3012 v08061/345210/543012;v07775/345210/543012 v07975/345210/543012;v07815/345210/543012 v0801\
    5/345210/543012;v07815/354210/543021 v08015/354210/543021;v07743/345210/543012 v07943/345210/5\
    43012"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Tail : ∀ j : Fin 9, Row004From000Claim (indexAfter (n := 13) 4 j) := by
  decide +kernel

theorem Row004From000Check : ∀ j : Fin 13, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 13) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v07451 v07541;v07457 v07547;v07425 v07515;v07854 v08054;v07768 v07968;v07801 v08001;v0780\
    8 v08008;v07736 v07936"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v07451/345201/453012 v07541/345201/453012;v07457/345201/453012 v07547/345201/453012;v0742\
    5/345210/543012 v07515/345210/543012;v07854/345210/543012 v08054/345210/543012;v07768/345210/5\
    43012 v07968/345210/543012;v07801/345210/543012 v08001/345210/543012;v07808/354210/543021 v080\
    08/354210/543021;v07736/345210/543012 v07936/345210/543012"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Tail : ∀ j : Fin 8, Row005From000Claim (indexAfter (n := 13) 5 j) := by
  decide +kernel

theorem Row005From000Check : ∀ j : Fin 13, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 13) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block148.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block148.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v07451 v07541;v07425 v07515;v07854 v08054;v07768 v07968;v07808 v08008;v07801 v08001;v077\
    36 v07936"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v07451/354201/453021 v07541/354201/453021;v07425/354210/543021 v07515/354210/543021;v078\
    54/354210/543021 v08054/354210/543021;v07768/354210/543021 v07968/354210/543021;v07808/345210/\
    543012 v08008/345210/543012;v07801/354210/543021 v08001/354210/543021;v07736/354210/543021 v07\
    936/354210/543021"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Tail : ∀ j : Fin 7, Row006From000Claim (indexAfter (n := 13) 6 j) := by
  decide +kernel

theorem Row006From000Check : ∀ j : Fin 13, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 13) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v07420 v07510;v07835 v08035;v07762 v07962;v07794 v07994;v07794 v07994;v07730 v07930"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v07420/345201/453012 v07510/345201/453012;v07835/345210/543012 v08035/345210/543012;v07\
    762/345210/543012 v07962/345210/543012;v07794/345210/543012 v07994/345210/543012;v07794/354210\
    /543021 v07994/354210/543021;v07730/345210/543012 v07930/345210/543012"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Tail : ∀ j : Fin 6, Row007From000Claim (indexAfter (n := 13) 7 j) := by
  decide +kernel

theorem Row007From000Check : ∀ j : Fin 13, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 13) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block148.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block148.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v08133 v08223;v08101 v08191;v08127 v08217;v08127 v08217;v08101 v08191"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v08133/245301/450312 v08223/245301/450312;v08101/245310/540312 v08191/245310/540312;v0\
    8127/245310/540312 v08217/245310/540312;v08127/254310/540321 v08217/254310/540321;v08101/34521\
    0/543012 v08191/345210/543012"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Tail : ∀ j : Fin 5, Row008From000Claim (indexAfter (n := 13) 8 j) := by
  decide +kernel

theorem Row008From000Check : ∀ j : Fin 13, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 13) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v08085 v08175;v08094 v08184;v08094 v08184;v08090 v08180"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v08085/245301/450312 v08175/245301/450312;v08094/245301/450312 v08184/245301/450312;v\
    08094/254301/450321 v08184/254301/450321;v08090/245301/450312 v08180/245301/450312"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Tail : ∀ j : Fin 4, Row009From000Claim (indexAfter (n := 13) 9 j) := by
  decide +kernel

theorem Row009From000Check : ∀ j : Fin 13, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 13) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block148.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block148.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v08118 v08208;v08123 v08213;v08094 v08184"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v08118/245301/450312 v08208/245301/450312;v08123/245301/450312 v08213/245301/450312;\
    v08094/345210/543012 v08184/345210/543012"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1 = true

theorem Row010From000Tail : ∀ j : Fin 3, Row010From000Claim (indexAfter (n := 13) 10 j) := by
  decide +kernel

theorem Row010From000Check : ∀ j : Fin 13, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 13) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v08118 v08208;v08094 v08184"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v08118/254301/450321 v08208/254301/450321;v08094/354210/543021 v08184/354210/543021"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1 = true

theorem Row011From000Tail : ∀ j : Fin 2, Row011From000Claim (indexAfter (n := 13) 11 j) := by
  decide +kernel

theorem Row011From000Check : ∀ j : Fin 13, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 13) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block148.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block148 -/
section
/- EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Batch012From000 -/
section
noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block148.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v08085 v08175"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v08085/345201/453012 v08175/345201/453012"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 13) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 13) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Tail : ∀ j : Fin 1, Row012From000Claim (indexAfter (n := 13) 12 j) := by
  decide +kernel

theorem Row012From000Check : ∀ j : Fin 13, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 13) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block148.Rows008From000
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block148 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block148



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block148.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block148.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row012From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block148.Rows008From000.Row012From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block148.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block148.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block148.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block148.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block148
end
end
end
