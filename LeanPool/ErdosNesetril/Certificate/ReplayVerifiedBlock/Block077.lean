/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block077.Rows000From000.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block073Matrix

/-! Check gluing witnesses and assemble the verified table for block 077. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock077.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block077.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02539 v02751;v02526 v02696;v02717 v03\
    055;v02586 v02882;v02675 v02979;v02738 v03000;v10340 v11149 v13491 v13867;v09534 v09706 v1039\
    9 v10719;v09548 v09678 v10406 v10698;v09513 v09638 v10366 v10649;v09541 v09713 v10380 v10712;v\
    09553 v09692 v10392 v10677"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v01372/01423/01342 v02149/03412/03412;v01309/01432/01432 v02065/03421/04312;v01388/01432/0143\
    2 v02181/03421/04312;v02513/31024/21304 v02772/34201/34201;v02539/10243/10243 v02751/24310/430\
    21;v02526/31024/21304 v02696/24310/43021;v02717/02431/04132 v03055/13420/40312;v02586/02431/04\
    132 v02882/13420/40312;v02675/13420/40312 v02979/13420/40312;v02738/02431/04132 v03000/24310/4\
    3021;v10340/014523/014523 v11149/125403/401532 v13491/145302/405312 v13867/145302/405312;v0953\
    4/430215/243105 v09706/341205/423015 v10399/541023/324510 v10719/452013/342501;v09548/430215/2\
    43105 v09678/341205/423015 v10406/541023/324510 v10698/452013/342501;v09513/430215/243105 v096\
    38/341205/423015 v10366/541023/324510 v10649/452013/342501;v09541/430215/243105 v09713/341205/\
    423015 v10380/541023/324510 v10712/452013/342501;v09553/430215/243105 v09692/352104/432051 v10\
    392/452013/342501 v10677/452013/342501"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row000From000Check : ∀ j : Fin 16,
    0 ≤ j.val + 0 → treeProgramGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel


theorem Row000From000OK (j : Fin 16) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02675;v02539 v02662;v02641 v03034;v02565 v0\
    2861;v02662 v02958;v02675 v02958;v10326 v11142 v13484 v13860;v09567 v09720 v10347 v10572;v0956\
    0 v09692 v10333 v10558;v09527 v09652 v10319 v10544;v09593 v09725 v10340 v10565;v09586 v09678 v\
    10326 v10551"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v01293/01423/01342 v02049/03412/03412;v01351/01423/01342 v02128/03412/03412;v02526/01342/0142\
    3 v02696/34201/34201;v02539/02431/04132 v02675/34201/34201;v02539/34201/34201 v02662/34201/342\
    01;v02641/02431/04132 v03034/13420/40312;v02565/02431/04132 v02861/13420/40312;v02662/02431/04\
    132 v02958/13420/40312;v02675/02431/04132 v02958/24310/43021;v10326/025413/041532 v11142/12540\
    3/401532 v13484/145302/405312 v13860/145302/405312;v09567/430215/243105 v09720/352104/432051 v\
    10347/452013/342501 v10572/452013/342501;v09560/341205/423015 v09692/341205/423015 v10333/4520\
    13/342501 v10558/452013/342501;v09527/341205/423015 v09652/341205/423015 v10319/452013/342501 \
    v10544/452013/342501;v09593/430215/243105 v09725/352104/432051 v10340/452013/342501 v10565/452\
    013/342501;v09586/341205/423015 v09678/352104/432051 v10326/452013/342501 v10551/452013/342501"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Tail : ∀ j : Fin 15, Row001From000Claim (indexAfter (n := 16) 1 j) := by
  decide +kernel

theorem Row001From000Check : ∀ j : Fin 16, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 16) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block077.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block077.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02526 v02738;v02539 v02675;v02751 v03076;v02607 v02903;v02696 v\
    03000;v02751 v02979;v10392 v11163 v13512 v13888;v09560 v09725 v10333 v10614;v09567 v09699 v103\
    47 v10600;v09527 v09659 v10319 v10586;v09586 v09739 v10326 v10607;v09593 v09685 v10340 v10593"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v01430/01423/01342 v02260/03412/03412;v02539/20134/12034 v02751/34201/34201;v02526/20134/120\
    34 v02738/34201/34201;v02539/42013/23140 v02675/24310/43021;v02751/02431/04132 v03076/13420/40\
    312;v02607/02431/04132 v02903/13420/40312;v02696/13420/40312 v03000/13420/40312;v02751/13420/4\
    0312 v02979/24310/43021;v10392/025413/041532 v11163/125403/401532 v13512/145302/405312 v13888/\
    145302/405312;v09560/430215/243105 v09725/341205/423015 v10333/541023/324510 v10614/452013/342\
    501;v09567/341205/423015 v09699/341205/423015 v10347/541023/324510 v10600/452013/342501;v09527\
    /430215/243105 v09659/341205/423015 v10319/541023/324510 v10586/452013/342501;v09586/430215/24\
    3105 v09739/352104/432051 v10326/541023/324510 v10607/452013/342501;v09593/341205/423015 v0968\
    5/352104/432051 v10340/541023/324510 v10593/452013/342501"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Tail : ∀ j : Fin 14, Row002From000Claim (indexAfter (n := 16) 2 j) := by
  decide +kernel

theorem Row002From000Check : ∀ j : Fin 16, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 16) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v01372 v02149;v01388 v02181;v01309 v02065;v02717 v03055;v02738 v03000;v02675 v02979;v02586 \
    v02882;v10340 v13491 v11149 v13867;v05616 v06550 v08418 v09002;v05623 v06564 v08431 v09021;v05\
    511 v06424 v08357 v08928;v05588 v06515 v08398 v08976;v05630 v06571 v08424 v09014"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v01372/41023/21340 v02149/43012/23410;v01388/41032/21430 v02181/43021/24310;v01309/41032/21\
    430 v02065/43021/24310;v02717/42031/24130 v03055/43120/42310;v02738/42031/24130 v03000/34210/4\
    3201;v02675/43120/42310 v02979/43120/42310;v02586/42031/24130 v02882/43120/42310;v10340/410532\
    /215403 v13491/541320/524310 v11149/521430/521430 v13867/541320/524310;v05616/520314/241350 v0\
    6550/530214/243150 v08418/540123/234510 v09002/540123/234510;v05623/520314/241350 v06564/53021\
    4/243150 v08431/540213/243510 v09021/540213/243510;v05511/520314/241350 v06424/530214/243150 v\
    08357/540213/243510 v08928/540213/243510;v05588/520314/241350 v06515/530214/243150 v08398/5401\
    23/234510 v08976/540123/234510;v05630/520314/241350 v06571/530214/243150 v08424/540213/243510 \
    v09014/540213/243510"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Tail : ∀ j : Fin 13, Row003From000Claim (indexAfter (n := 16) 3 j) := by
  decide +kernel

theorem Row003From000Check : ∀ j : Fin 16, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 16) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block077.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block077.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01430 v02260;v01351 v02128;v02751 v03076;v02751 v02979;v02696 v03000;v02607 v02903;v1039\
    2 v13512 v11163 v13888;v05637 v06578 v08431 v09021;v05658 v06627 v08472 v09082;v05532 v06452 v\
    08385 v08963;v05609 v06543 v08411 v08995;v05672 v06641 v08458 v09068"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v01430/41023/21340 v02260/43012/23410;v01351/41032/21430 v02128/43021/24310;v02751/42031/2\
    4130 v03076/43120/42310;v02751/43120/42310 v02979/34210/43201;v02696/43120/42310 v03000/43120/\
    42310;v02607/42031/24130 v02903/43120/42310;v10392/520431/251430 v13512/541320/524310 v11163/5\
    21430/521430 v13888/541320/524310;v05637/520314/241350 v06578/530214/243150 v08431/540123/2345\
    10 v09021/540123/234510;v05658/520314/241350 v06627/530214/243150 v08472/540123/234510 v09082/\
    540123/234510;v05532/520314/241350 v06452/530214/243150 v08385/540213/243510 v08963/540213/243\
    510;v05609/520314/241350 v06543/530214/243150 v08411/540123/234510 v08995/540123/234510;v05672\
    /520314/241350 v06641/530214/243150 v08458/540213/243510 v09068/540213/243510"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Tail : ∀ j : Fin 12, Row004From000Claim (indexAfter (n := 16) 4 j) := by
  decide +kernel

theorem Row004From000Check : ∀ j : Fin 16, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 16) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v01293 v02049;v02641 v03034;v02675 v02958;v02662 v02958;v02565 v02861;v10326 v13484 v1114\
    2 v13860;v05553 v06473 v08357 v08928;v05560 v06487 v08385 v08963;v05497 v06410 v08344 v08915;v\
    05546 v06466 v08350 v08921;v05567 v06494 v08378 v08956"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v01293/41023/21340 v02049/43012/23410;v02641/42031/24130 v03034/43120/42310;v02675/42031/\
    24130 v02958/34210/43201;v02662/42031/24130 v02958/43120/42310;v02565/42031/24130 v02861/43120\
    /42310;v10326/520431/251430 v13484/541320/524310 v11142/521430/521430 v13860/541320/524310;v05\
    553/520314/241350 v06473/530214/243150 v08357/540123/234510 v08928/540123/234510;v05560/520314\
    /241350 v06487/530214/243150 v08385/540123/234510 v08963/540123/234510;v05497/520314/241350 v0\
    6410/530214/243150 v08344/540123/234510 v08915/540123/234510;v05546/520314/241350 v06466/53021\
    4/243150 v08350/540123/234510 v08921/540123/234510;v05567/520314/241350 v06494/530214/243150 v\
    08378/540123/234510 v08956/540123/234510"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Tail : ∀ j : Fin 11, Row005From000Claim (indexAfter (n := 16) 5 j) := by
  decide +kernel

theorem Row005From000Check : ∀ j : Fin 16, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 16) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block077.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block077.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03246 v03492;v03197 v03443;v14675 v14766 v14766 v15064;v096\
    66 v10247 v10684 v10917;v09678 v10259 v10698 v10924;v09624 v10226 v10635 v10884;v09673 v10254 \
    v10663 v10898;v09685 v10264 v10691 v10910"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v03262/24301/34021 v03508/24301/34021;v03197/24310/43021 v03443/24310/43021;v03246/24310\
    /43021 v03492/24310/43021;v03197/34210/43201 v03443/34210/43201;v14675/013425/014235 v14766/24\
    5103/430512 v14766/542130/532410 v15064/354012/345021;v09666/430215/243105 v10247/430215/24310\
    5 v10684/541023/324510 v10917/541023/324510;v09678/430215/243105 v10259/341205/423015 v10698/5\
    41023/324510 v10924/541023/324510;v09624/430215/243105 v10226/430215/243105 v10635/541023/3245\
    10 v10884/541023/324510;v09673/530124/234150 v10254/530124/234150 v10663/541023/324510 v10898/\
    541023/324510;v09685/430215/243105 v10264/430215/243105 v10691/541023/324510 v10910/452013/342\
    501"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Tail : ∀ j : Fin 10, Row006From000Claim (indexAfter (n := 16) 6 j) := by
  decide +kernel

theorem Row006From000Check : ∀ j : Fin 16, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 16) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v03147 v03393;v03176 v03422;v03163 v03409;v14666 v14741 v14752 v14974;v09699 v1027\
      1 v10600 v10865;v09725 v10264 v10614 v10851;v09659 v10240 v10586 v10837;v09685 v10264 v1\
      0593 v10858;v09739 v10259 v10607 v10844"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v03147/24301/34021 v03393/24301/34021;v03176/24301/34021 v03422/24301/34021;v03163/2430\
    1/34021 v03409/24301/34021;v14666/245103/430512 v14741/354012/345021 v14752/542130/532410 v149\
    74/354012/345021;v09699/430215/243105 v10271/452013/342501 v10600/541023/324510 v10865/452013/\
    342501;v09725/430215/243105 v10264/452013/342501 v10614/541023/324510 v10851/452013/342501;v09\
    659/430215/243105 v10240/341205/423015 v10586/541023/324510 v10837/452013/342501;v09685/530124\
    /234150 v10264/530124/234150 v10593/541023/324510 v10858/452013/342501;v09739/530124/234150 v1\
    0259/452013/342501 v10607/541023/324510 v10844/452013/342501"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Tail : ∀ j : Fin 9, Row007From000Claim (indexAfter (n := 16) 7 j) := by
  decide +kernel

theorem Row007From000Check : ∀ j : Fin 16, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 16) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block077.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block077.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03234 v03480;v03176 v03422;v14670 v14745 v14745 v15021;v09692 v10264 v10558 v10851;v0\
    9720 v10271 v10572 v10865;v09652 v10240 v10544 v10837;v09678 v10259 v10551 v10844;v09725 v1026\
    4 v10565 v10858"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v03234/24301/34021 v03480/24301/34021;v03176/34210/43201 v03422/34210/43201;v14670/245\
    103/430512 v14745/245103/430512 v14745/542130/532410 v15021/354012/345021;v09692/430215/24310\
    5 v10264/541023/324510 v10558/541023/324510 v10851/541023/324510;v09720/530124/234150 v10271/5\
    41023/324510 v10572/541023/324510 v10865/541023/324510;v09652/430215/243105 v10240/430215/2431\
    05 v10544/541023/324510 v10837/541023/324510;v09678/530124/234150 v10259/541023/324510 v10551/\
    541023/324510 v10844/541023/324510;v09725/530124/234150 v10264/352104/432051 v10565/541023/324\
    510 v10858/541023/324510"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Tail : ∀ j : Fin 8, Row008From000Claim (indexAfter (n := 16) 8 j) := by
  decide +kernel

theorem Row008From000Check : ∀ j : Fin 16, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 16) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v03147 v03393;v14666 v14752 v14741 v14974;v09631 v10233 v10453 v10773;v09652 v10240 v\
    10467 v10787;v09619 v10221 v10439 v10759;v09624 v10226 v10446 v10766;v09659 v10240 v10460 v107\
    80"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v03147/34201/34201 v03393/34201/34201;v14666/453021/354201 v14752/245103/430512 v1474\
    1/453021/354201 v14974/453021/354201;v09631/530124/234150 v10233/530124/234150 v10453/541023/3\
    24510 v10773/541023/324510;v09652/530124/234150 v10240/530124/234150 v10467/541023/324510 v107\
    87/541023/324510;v09619/530124/234150 v10221/530124/234150 v10439/541023/324510 v10759/541023/\
    324510;v09624/530124/234150 v10226/530124/234150 v10446/541023/324510 v10766/541023/324510;v09\
    659/530124/234150 v10240/541023/324510 v10460/541023/324510 v10780/541023/324510"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Tail : ∀ j : Fin 7, Row009From000Claim (indexAfter (n := 16) 9 j) := by
  decide +kernel

theorem Row009From000Check : ∀ j : Fin 16, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 16) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block077.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block077.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v41142 v41921 v42121 v42249 v42121 v42249 v43079 v43107 v41921 v46375 v42249 v46475 \
    v42249 v46475 v43107 v46868;v28562 v31433 v37281 v38988 v29236 v31798 v37552 v39831 v30004 v34\
    033 v37609 v40011 v30096 v34215 v37704 v40208;v28575 v31454 v37293 v39002 v29256 v31828 v3755\
    6 v39836 v30005 v34035 v37613 v40016 v30097 v34217 v37708 v40213;v28538 v31414 v37264 v38969 v\
    29209 v31777 v37550 v39829 v29994 v34030 v37607 v40009 v30093 v34212 v37702 v40206;v28555 v314\
    41 v37273 v38979 v29228 v31807 v37551 v39830 v30003 v34032 v37608 v40010 v30095 v34214 v37703 \
    v40207;v28576 v31459 v37294 v39003 v29257 v31833 v37555 v39835 v30006 v34036 v37612 v40015 v30\
    098 v34218 v37707 v40212"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v41142/0143526/0153246 v41921/0361524/0351642 v42121/5214360/6214305 v42249/1360524/\
    3051642 v42121/5216043/4216503 v42249/1362405/5031462 v43079/2360415/3501462 v43107/2360415/35\
    01462 v41921/6305142/2461530 v46375/2561304/5304612 v42249/6314250/6241350 v46475/6523140/6423\
    510 v42249/6315042/4261530 v46475/2561304/5304612 v43107/6324051/4621350 v46868/2560314/350461\
    2;v28562/6304125/2451360 v31433/5403216/2543106 v37281/6402135/2435160 v38988/6402135/2435160 \
    v29236/6304125/2451360 v31798/5403216/2543106 v37552/6512034/4235610 v39831/6512034/4235610 v3\
    0004/6314025/4251360 v34033/6413025/4253160 v37609/6512034/4235610 v40011/6512034/4235610 v300\
    96/6314025/4251360 v34215/6413025/4253160 v37704/6512034/4235610 v40208/6512034/4235610;v28575\
    /6304125/2451360 v31454/5403216/2543106 v37293/6402135/2435160 v39002/6402135/2435160 v29256/6\
    304125/2451360 v31828/5403216/2543106 v37556/6512034/4235610 v39836/6512034/4235610 v30005/631\
    4025/4251360 v34035/6413025/4253160 v37613/6512034/4235610 v40016/6512034/4235610 v30097/63140\
    25/4251360 v34217/6413025/4253160 v37708/6512034/4235610 v40213/6512034/4235610;v28538/6304125\
    /2451360 v31414/5403216/2543106 v37264/6402135/2435160 v38969/6402135/2435160 v29209/6304125/2\
    451360 v31777/5403216/2543106 v37550/6512034/4235610 v39829/6512034/4235610 v29994/6205134/241\
    5630 v34030/6413025/4253160 v37607/6512034/4235610 v40009/6512034/4235610 v30093/6314025/42513\
    60 v34212/6413025/4253160 v37702/6512034/4235610 v40206/6512034/4235610;v28555/6304125/245136\
    0 v31441/5403216/2543106 v37273/6402135/2435160 v38979/6402135/2435160 v29228/6304125/2451360 \
    v31807/5403216/2543106 v37551/6512034/4235610 v39830/6512034/4235610 v30003/6205134/2415630 v3\
    4032/6413025/4253160 v37608/6304152/2461350 v40010/6512034/4235610 v30095/6314025/4251360 v342\
    14/6413025/4253160 v37703/6512034/4235610 v40207/6512034/4235610;v28576/6304125/2451360 v31459\
    /5403216/2543106 v37294/6402135/2435160 v39003/6402135/2435160 v29257/6304125/2451360 v31833/5\
    403216/2543106 v37555/6512034/4235610 v39835/6512034/4235610 v30006/6314025/4251360 v34036/641\
    3025/4253160 v37612/6512034/4235610 v40015/6512034/4235610 v30098/6314025/4251360 v34218/64130\
    25/4253160 v37707/6512034/4235610 v40212/6512034/4235610"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1 = true

theorem Row010From000Tail : ∀ j : Fin 6, Row010From000Claim (indexAfter (n := 16) 10 j) := by
  decide +kernel

theorem Row010From000Check : ∀ j : Fin 16, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 16) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v18268 v18696 v19177 v19698 v19177 v19698 v20871 v21011 v25713 v25940 v26254 v2694\
    7 v26254 v26947 v30382 v30845;v18269 v18698 v19182 v19704 v19179 v19701 v20873 v21014 v25715 v\
    25943 v26260 v26953 v26256 v26951 v30384 v30848;v18256 v18682 v19156 v19674 v19147 v19664 v208\
    60 v20998 v25699 v25924 v26239 v26920 v26220 v26909 v30369 v30830;v18263 v18690 v19164 v19683 \
    v19171 v19691 v20867 v21006 v25707 v25933 v26230 v26930 v26247 v26939 v30377 v30839;v18270 v18\
    699 v19181 v19703 v19180 v19702 v20872 v21013 v25714 v25942 v26258 v26952 v26257 v26950 v3038\
    3 v30847"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v18268/6301524/2351640 v18696/6301524/2351640 v19177/6401523/2356140 v19698/6401523\
    /2356140 v19177/6402315/2534160 v19698/6402315/2534160 v20871/6501324/2354610 v21011/6501324/2\
    354610 v25713/6501423/2356410 v25940/6501423/2356410 v26254/6401532/2365140 v26947/6501423/235\
    6410 v26254/6403215/2543160 v26947/6502314/2534610 v30382/6501324/2354610 v30845/6501324/23546\
    10;v18269/6302415/2531460 v18698/6302415/2531460 v19182/6401523/2356140 v19704/6401523/235614\
    0 v19179/6402315/2534160 v19701/6402315/2534160 v20873/6502314/2534610 v21014/6502314/2534610 \
    v25715/6502314/2534610 v25943/6502314/2534610 v26260/6401532/2365140 v26953/6501423/2356410 v2\
    6256/6403215/2543160 v26951/6502314/2534610 v30384/6502314/2534610 v30848/6502314/2534610;v182\
    56/6302415/2531460 v18682/6302415/2531460 v19156/6401523/2356140 v19674/6401523/2356140 v19147\
    /6402315/2534160 v19664/6402315/2534160 v20860/6502314/2534610 v20998/6502314/2534610 v25699/6\
    502314/2534610 v25924/6502314/2534610 v26239/6401532/2365140 v26920/6501423/2356410 v26220/640\
    3215/2543160 v26909/6502314/2534610 v30369/6502314/2534610 v30830/6502314/2534610;v18263/63015\
    24/2351640 v18690/6301524/2351640 v19164/6401523/2356140 v19683/6401523/2356140 v19171/6402315\
    /2534160 v19691/6402315/2534160 v20867/6501423/2356410 v21006/6501423/2356410 v25707/6501423/2\
    356410 v25933/6501423/2356410 v26230/6401532/2365140 v26930/6501423/2356410 v26247/6403215/254\
    3160 v26939/6502314/2534610 v30377/6501423/2356410 v30839/6501423/2356410;v18270/6302415/25314\
    60 v18699/6302415/2531460 v19181/6401523/2356140 v19703/6401523/2356140 v19180/6402315/253416\
    0 v19702/6402315/2534160 v20872/6502413/2536410 v21013/6502413/2536410 v25714/6502314/2534610 \
    v25942/6502314/2534610 v26258/6401532/2365140 v26952/6501423/2356410 v26257/6403215/2543160 v2\
    6950/6502314/2534610 v30383/6502413/2536410 v30847/6502413/2536410"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1 = true

theorem Row011From000Tail : ∀ j : Fin 5, Row011From000Claim (indexAfter (n := 16) 11 j) := by
  decide +kernel

theorem Row011From000Check : ∀ j : Fin 16, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 16) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block077.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock077.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block077.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v18273 v18705 v19191 v19719 v19191 v19719 v20881 v21025 v25723 v25955 v26271 v2697\
    5 v26271 v26975 v30394 v30862;v18259 v18686 v19158 v19677 v19152 v19670 v20864 v21003 v25703 v\
    25929 v26241 v26924 v26226 v26915 v30373 v30835;v18264 v18692 v19166 v19686 v19176 v19697 v208\
    70 v21010 v25709 v25936 v26232 v26934 v26253 v26945 v30380 v30843;v18274 v18706 v19190 v19718 \
    v19194 v19722 v20879 v21023 v25720 v25952 v26269 v26974 v26275 v26971 v30391 v30859"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v18273/6301524/2351640 v18705/6301524/2351640 v19191/6401523/2356140 v19719/640152\
    3/2356140 v19191/6402315/2534160 v19719/6402315/2534160 v20881/6501324/2354610 v21025/6501324/\
    2354610 v25723/6501423/2356410 v25955/6501423/2356410 v26271/6401532/2365140 v26975/6501423/23\
    56410 v26271/6403215/2543160 v26975/6502314/2534610 v30394/6501324/2354610 v30862/6501324/2354\
    610;v18259/6302415/2531460 v18686/6302415/2531460 v19158/6401523/2356140 v19677/6401523/235614\
    0 v19152/6402315/2534160 v19670/6402315/2534160 v20864/6502314/2534610 v21003/6502314/2534610 \
    v25703/6502314/2534610 v25929/6502314/2534610 v26241/6401532/2365140 v26924/6501423/2356410 v2\
    6226/6403215/2543160 v26915/6502314/2534610 v30373/6502314/2534610 v30835/6502314/2534610;v182\
    64/6301524/2351640 v18692/6301524/2351640 v19166/6401523/2356140 v19686/6401523/2356140 v19176\
    /6402315/2534160 v19697/6402315/2534160 v20870/6501423/2356410 v21010/6501423/2356410 v25709/6\
    501423/2356410 v25936/6501423/2356410 v26232/6401532/2365140 v26934/6501423/2356410 v26253/640\
    3215/2543160 v26945/6502314/2534610 v30380/6501423/2356410 v30843/6501423/2356410;v18274/63015\
    24/2351640 v18706/6301524/2351640 v19190/6401523/2356140 v19718/6401523/2356140 v19194/6402315\
    /2534160 v19722/6402315/2534160 v20879/6502413/2536410 v21023/6502413/2536410 v25720/6502314/2\
    534610 v25952/6502314/2534610 v26269/6401532/2365140 v26974/6501423/2356410 v26275/6403215/254\
    3160 v26971/6502314/2534610 v30391/6502413/2536410 v30859/6502413/2536410"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Tail : ∀ j : Fin 4, Row012From000Claim (indexAfter (n := 16) 12 j) := by
  decide +kernel

theorem Row012From000Check : ∀ j : Fin 16, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 16) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v18253 v18679 v19144 v19661 v19144 v19661 v20858 v20996 v25696 v25921 v26218 v269\
    06 v26218 v26906 v30367 v30828;v18254 v18680 v19145 v19662 v19155 v19673 v20859 v20997 v25697 \
    v25922 v26217 v26907 v26238 v26919 v30368 v30829;v18260 v18687 v19151 v19669 v19159 v19678 v20\
    863 v21002 v25702 v25928 v26224 v26914 v26242 v26923 v30372 v30834"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v18253/6301524/2351640 v18679/6301524/2351640 v19144/6401523/2356140 v19661/64015\
    23/2356140 v19144/6402315/2534160 v19661/6402315/2534160 v20858/6501324/2354610 v20996/6501324\
    /2354610 v25696/6501423/2356410 v25921/6501423/2356410 v26218/6401532/2365140 v26906/6501423/2\
    356410 v26218/6403215/2543160 v26906/6502314/2534610 v30367/6501324/2354610 v30828/6501324/235\
    4610;v18254/6301524/2351640 v18680/6301524/2351640 v19145/6401523/2356140 v19662/6401523/23561\
    40 v19155/6402315/2534160 v19673/6402315/2534160 v20859/6501423/2356410 v20997/6501423/235641\
    0 v25697/6501423/2356410 v25922/6501423/2356410 v26217/6401532/2365140 v26907/6501423/2356410 \
    v26238/6403215/2543160 v26919/6502314/2534610 v30368/6501423/2356410 v30829/6501423/2356410;v1\
    8260/6301524/2351640 v18687/6301524/2351640 v19151/6401523/2356140 v19669/6401523/2356140 v191\
    59/6402315/2534160 v19678/6402315/2534160 v20863/6501423/2356410 v21002/6501423/2356410 v25702\
    /6501423/2356410 v25928/6501423/2356410 v26224/6401532/2365140 v26914/6501423/2356410 v26242/6\
    403215/2543160 v26923/6502314/2534610 v30372/6501423/2356410 v30834/6501423/2356410"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1 = true

theorem Row013From000Tail : ∀ j : Fin 3, Row013From000Claim (indexAfter (n := 16) 13 j) := by
  decide +kernel

theorem Row013From000Check : ∀ j : Fin 16, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 16) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block077.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block077.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v18262 v18689 v19163 v19682 v19163 v19682 v20866 v21005 v25706 v25932 v26229 v26\
    929 v26229 v26929 v30376 v30838;v18265 v18693 v19175 v19696 v19167 v19687 v20869 v21009 v2570\
    8 v25935 v26251 v26944 v26233 v26933 v30379 v30842"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v18262/6301524/2351640 v18689/6301524/2351640 v19163/6401523/2356140 v19682/6401\
    523/2356140 v19163/6402315/2534160 v19682/6402315/2534160 v20866/6501324/2354610 v21005/650132\
    4/2354610 v25706/6501423/2356410 v25932/6501423/2356410 v26229/6401532/2365140 v26929/6501423/\
    2356410 v26229/6403215/2543160 v26929/6502314/2534610 v30376/6501324/2354610 v30838/6501324/23\
    54610;v18265/6302415/2531460 v18693/6302415/2531460 v19175/6401523/2356140 v19696/6401523/2356\
    140 v19167/6402315/2534160 v19687/6402315/2534160 v20869/6502314/2534610 v21009/6502314/253461\
    0 v25708/6502314/2534610 v25935/6502314/2534610 v26251/6401532/2365140 v26944/6501423/2356410 \
    v26233/6403215/2543160 v26933/6502314/2534610 v30379/6502314/2534610 v30842/6502314/2534610"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1 = true

theorem Row014From000Tail : ∀ j : Fin 2, Row014From000Claim (indexAfter (n := 16) 14 j) := by
  decide +kernel

theorem Row014From000Check : ∀ j : Fin 16, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 16) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v18276 v18708 v19193 v19721 v19193 v19721 v20878 v21022 v25719 v25951 v26273 v2\
    6970 v26273 v26970 v30390 v30858"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v18276/6301524/2351640 v18708/6301524/2351640 v19193/6401523/2356140 v19721/640\
    1523/2356140 v19193/6402315/2534160 v19721/6402315/2534160 v20878/6501324/2354610 v21022/65013\
    24/2354610 v25719/6501423/2356410 v25951/6501423/2356410 v26273/6401532/2365140 v26970/6501423\
    /2356410 v26273/6403215/2543160 v26970/6502314/2534610 v30390/6501324/2354610 v30858/6501324/2\
    354610"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1 = true

theorem Row015From000Tail : ∀ j : Fin 1, Row015From000Claim (indexAfter (n := 16) 15 j) := by
  decide +kernel

theorem Row015From000Check : ∀ j : Fin 16, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 16) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block077.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block077 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block077



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block077.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block077.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row015From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block077.Rows008From000.Row015From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block077.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block077.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block077.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block077.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block077
end
end
