/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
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
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block095Matrix

/-! Check gluing witnesses and assemble the verified table for block 095. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock095.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block095.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01430 v02260;v01388 v02181;v01351 v02128;v02526 v02738;v02539 v02751;v02539 v02675;v02696 v03\
    000;v02751 v03076;v02607 v02903;v02751 v02979;v10392 v11163 v13512 v13888;v09567 v09699 v1034\
    7 v10600;v09560 v09725 v10333 v10614;v09527 v09659 v10319 v10586;v09586 v09739 v10326 v10607;v\
    09593 v09685 v10340 v10593"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v01430/10423/10342 v02260/30412/13402;v01388/10423/10342 v02181/30412/13402;v01351/10432/1043\
    2 v02128/30421/14302;v02526/02134/02134 v02738/43201/34210;v02539/02134/02134 v02751/43201/342\
    10;v02539/24013/23041 v02675/42310/43120;v02696/31420/41302 v03000/31420/41302;v02751/20431/14\
    032 v03076/31420/41302;v02607/20431/14032 v02903/31420/41302;v02751/31420/41302 v02979/42310/4\
    3120;v10392/205413/140532 v11163/215403/410532 v13512/415302/415302 v13888/415302/415302;v0956\
    7/431205/423105 v09699/431205/423105 v10347/451023/324501 v10600/542013/342510;v09560/340215/2\
    43015 v09725/431205/423105 v10333/451023/324501 v10614/542013/342510;v09527/340215/243015 v096\
    59/431205/423105 v10319/451023/324501 v10586/542013/342510;v09586/340215/243015 v09739/532104/\
    432150 v10326/451023/324501 v10607/542013/342510;v09593/431205/423105 v09685/532104/432150 v10\
    340/451023/324501 v10593/542013/342510"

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
    ";v01372 v02149;v01309 v02065;v02539 v02751;v02513 v02772;v02526 v02696;v02675 v02979;v02717 v0\
    3055;v02586 v02882;v02738 v03000;v10340 v11149 v13491 v13867;v09548 v09678 v10406 v10698;v0953\
    4 v09706 v10399 v10719;v09513 v09638 v10366 v10649;v09541 v09713 v10380 v10712;v09553 v09692 v\
    10392 v10677"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v01372/10423/10342 v02149/30412/13402;v01309/10432/10432 v02065/30421/14302;v02539/01243/0124\
    3 v02751/42310/43120;v02513/13024/20314 v02772/43201/34210;v02526/13024/20314 v02696/42310/431\
    20;v02675/31420/41302 v02979/31420/41302;v02717/20431/14032 v03055/31420/41302;v02586/20431/14\
    032 v02882/31420/41302;v02738/20431/14032 v03000/42310/43120;v10340/104523/104523 v11149/21540\
    3/410532 v13491/415302/415302 v13867/415302/415302;v09548/340215/243015 v09678/431205/423105 v\
    10406/451023/324501 v10698/542013/342510;v09534/340215/243015 v09706/431205/423105 v10399/4510\
    23/324501 v10719/542013/342510;v09513/340215/243015 v09638/431205/423105 v10366/451023/324501 \
    v10649/542013/342510;v09541/340215/243015 v09713/431205/423105 v10380/451023/324501 v10712/542\
    013/342510;v09553/340215/243015 v09692/532104/432150 v10392/542013/342510 v10677/542013/342510"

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

end EN.Certificate.ReplayGluingRows.Block095.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block095.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01293 v02049;v02539 v02675;v02526 v02696;v02539 v02662;v02662 v02958;v02641 v03034;v02565 v\
    02861;v02675 v02958;v10326 v11142 v13484 v13860;v09560 v09692 v10333 v10558;v09567 v09720 v103\
    47 v10572;v09527 v09652 v10319 v10544;v09593 v09725 v10340 v10565;v09586 v09678 v10326 v10551"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v01293/10423/10342 v02049/30412/13402;v02539/20431/14032 v02675/43201/34210;v02526/10342/104\
    23 v02696/43201/34210;v02539/43201/34210 v02662/43201/34210;v02662/20431/14032 v02958/31420/41\
    302;v02641/20431/14032 v03034/31420/41302;v02565/20431/14032 v02861/31420/41302;v02675/20431/1\
    4032 v02958/42310/43120;v10326/205413/140532 v11142/215403/410532 v13484/415302/415302 v13860/\
    415302/415302;v09560/431205/423105 v09692/431205/423105 v10333/542013/342510 v10558/542013/342\
    510;v09567/340215/243015 v09720/532104/432150 v10347/542013/342510 v10572/542013/342510;v09527\
    /431205/423105 v09652/431205/423105 v10319/542013/342510 v10544/542013/342510;v09593/340215/24\
    3015 v09725/532104/432150 v10340/542013/342510 v10565/542013/342510;v09586/431205/423105 v0967\
    8/532104/432150 v10326/542013/342510 v10551/542013/342510"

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
    ";;;v01430 v02260;v01388 v02181;v01351 v02128;v02696 v03000;v02751 v03076;v02751 v02979;v02607 \
    v02903;v10392 v13512 v11163 v13888;v05658 v06627 v08472 v09082;v05637 v06578 v08431 v09021;v05\
    532 v06452 v08385 v08963;v05609 v06543 v08411 v08995;v05672 v06641 v08458 v09068"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v01430/14023/20341 v02260/34012/23401;v01388/14023/20341 v02181/34012/23401;v01351/14032/20\
    431 v02128/34021/24301;v02696/34120/42301 v03000/34120/42301;v02751/24031/24031 v03076/34120/4\
    2301;v02751/34120/42301 v02979/43210/43210;v02607/24031/24031 v02903/34120/42301;v10392/250431\
    /250431 v13512/451320/524301 v11163/251430/520431 v13888/451320/524301;v05658/250314/240351 v0\
    6627/350214/243051 v08472/450123/234501 v09082/450123/234501;v05637/250314/240351 v06578/35021\
    4/243051 v08431/450123/234501 v09021/450123/234501;v05532/250314/240351 v06452/350214/243051 v\
    08385/450213/243501 v08963/450213/243501;v05609/250314/240351 v06543/350214/243051 v08411/4501\
    23/234501 v08995/450123/234501;v05672/250314/240351 v06641/350214/243051 v08458/450213/243501 \
    v09068/450213/243501"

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

end EN.Certificate.ReplayGluingRows.Block095.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block095.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01372 v02149;v01309 v02065;v02675 v02979;v02717 v03055;v02738 v03000;v02586 v02882;v1034\
    0 v13491 v11149 v13867;v05623 v06564 v08431 v09021;v05616 v06550 v08418 v09002;v05511 v06424 v\
    08357 v08928;v05588 v06515 v08398 v08976;v05630 v06571 v08424 v09014"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v01372/14023/20341 v02149/34012/23401;v01309/14032/20431 v02065/34021/24301;v02675/34120/4\
    2301 v02979/34120/42301;v02717/24031/24031 v03055/34120/42301;v02738/24031/24031 v03000/43210/\
    43210;v02586/24031/24031 v02882/34120/42301;v10340/140532/205413 v13491/451320/524301 v11149/2\
    51430/520431 v13867/451320/524301;v05623/250314/240351 v06564/350214/243051 v08431/450213/2435\
    01 v09021/450213/243501;v05616/250314/240351 v06550/350214/243051 v08418/450123/234501 v09002/\
    450123/234501;v05511/250314/240351 v06424/350214/243051 v08357/450213/243501 v08928/450213/243\
    501;v05588/250314/240351 v06515/350214/243051 v08398/450123/234501 v08976/450123/234501;v05630\
    /250314/240351 v06571/350214/243051 v08424/450213/243501 v09014/450213/243501"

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
    ";;;;;v01293 v02049;v02662 v02958;v02641 v03034;v02675 v02958;v02565 v02861;v10326 v13484 v1114\
    2 v13860;v05560 v06487 v08385 v08963;v05553 v06473 v08357 v08928;v05497 v06410 v08344 v08915;v\
    05546 v06466 v08350 v08921;v05567 v06494 v08378 v08956"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v01293/14023/20341 v02049/34012/23401;v02662/24031/24031 v02958/34120/42301;v02641/24031/\
    24031 v03034/34120/42301;v02675/24031/24031 v02958/43210/43210;v02565/24031/24031 v02861/34120\
    /42301;v10326/250431/250431 v13484/451320/524301 v11142/251430/520431 v13860/451320/524301;v05\
    560/250314/240351 v06487/350214/243051 v08385/450123/234501 v08963/450123/234501;v05553/250314\
    /240351 v06473/350214/243051 v08357/450123/234501 v08928/450123/234501;v05497/250314/240351 v0\
    6410/350214/243051 v08344/450123/234501 v08915/450123/234501;v05546/250314/240351 v06466/35021\
    4/243051 v08350/450123/234501 v08921/450123/234501;v05567/250314/240351 v06494/350214/243051 v\
    08378/450123/234501 v08956/450123/234501"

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

end EN.Certificate.ReplayGluingRows.Block095.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block095.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03234 v03480;v03246 v03492;v03176 v03422;v03176 v03422;v14670 v14745 v14745 v15021;v097\
    20 v10271 v10572 v10865;v09692 v10264 v10558 v10851;v09652 v10240 v10544 v10837;v09678 v10259 \
    v10551 v10844;v09725 v10264 v10565 v10858"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v03234/42301/34120 v03480/42301/34120;v03246/42301/34120 v03492/42301/34120;v03176/42310\
    /43120 v03422/42310/43120;v03176/43210/43210 v03422/43210/43210;v14670/425103/431502 v14745/42\
    5103/431502 v14745/452130/532401 v15021/534012/345120;v09720/350124/234051 v10271/451023/32450\
    1 v10572/451023/324501 v10865/451023/324501;v09692/340215/243015 v10264/451023/324501 v10558/4\
    51023/324501 v10851/451023/324501;v09652/340215/243015 v10240/340215/243015 v10544/451023/3245\
    01 v10837/451023/324501;v09678/350124/234051 v10259/451023/324501 v10551/451023/324501 v10844/\
    451023/324501;v09725/350124/234051 v10264/532104/432150 v10565/451023/324501 v10858/451023/324\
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
    ";;;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v14675 v14766 v14766 v15064;v09678 v1025\
      9 v10698 v10924;v09666 v10247 v10684 v10917;v09624 v10226 v10635 v10884;v09673 v10254 v1\
      0663 v10898;v09685 v10264 v10691 v10910"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v03262/42301/34120 v03508/42301/34120;v03197/42310/43120 v03443/42310/43120;v03197/4321\
    0/43210 v03443/43210/43210;v14675/103425/104235 v14766/425103/431502 v14766/452130/532401 v150\
    64/534012/345120;v09678/340215/243015 v10259/431205/423105 v10698/451023/324501 v10924/451023/\
    324501;v09666/340215/243015 v10247/340215/243015 v10684/451023/324501 v10917/451023/324501;v09\
    624/340215/243015 v10226/340215/243015 v10635/451023/324501 v10884/451023/324501;v09673/350124\
    /234051 v10254/350124/234051 v10663/451023/324501 v10898/451023/324501;v09685/340215/243015 v1\
    0264/340215/243015 v10691/451023/324501 v10910/542013/342510"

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

end EN.Certificate.ReplayGluingRows.Block095.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block095.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03163 v03409;v14666 v14741 v14752 v14974;v09725 v10264 v10614 v10851;v0\
    9699 v10271 v10600 v10865;v09659 v10240 v10586 v10837;v09685 v10264 v10593 v10858;v09739 v1025\
    9 v10607 v10844"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v03147/42301/34120 v03393/42301/34120;v03163/42301/34120 v03409/42301/34120;v14666/425\
    103/431502 v14741/534012/345120 v14752/452130/532401 v14974/534012/345120;v09725/340215/24301\
    5 v10264/542013/342510 v10614/451023/324501 v10851/542013/342510;v09699/340215/243015 v10271/5\
    42013/342510 v10600/451023/324501 v10865/542013/342510;v09659/340215/243015 v10240/431205/4231\
    05 v10586/451023/324501 v10837/542013/342510;v09685/350124/234051 v10264/350124/234051 v10593/\
    451023/324501 v10858/542013/342510;v09739/350124/234051 v10259/542013/342510 v10607/451023/324\
    501 v10844/542013/342510"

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
    ";;;;;;;;;v03147 v03393;v14666 v14752 v14741 v14974;v09652 v10240 v10467 v10787;v09631 v10233 v\
    10453 v10773;v09619 v10221 v10439 v10759;v09624 v10226 v10446 v10766;v09659 v10240 v10460 v107\
    80"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v03147/43201/34210 v03393/43201/34210;v14666/543021/354210 v14752/425103/431502 v1474\
    1/543021/354210 v14974/543021/354210;v09652/350124/234051 v10240/350124/234051 v10467/451023/3\
    24501 v10787/451023/324501;v09631/350124/234051 v10233/350124/234051 v10453/451023/324501 v107\
    73/451023/324501;v09619/350124/234051 v10221/350124/234051 v10439/451023/324501 v10759/451023/\
    324501;v09624/350124/234051 v10226/350124/234051 v10446/451023/324501 v10766/451023/324501;v09\
    659/350124/234051 v10240/451023/324501 v10460/451023/324501 v10780/451023/324501"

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

end EN.Certificate.ReplayGluingRows.Block095.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block095.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v41142 v41921 v42121 v42249 v42121 v42249 v43079 v43107 v41921 v46375 v42249 v46475 \
    v42249 v46475 v43107 v46868;v28575 v31454 v37293 v39002 v29256 v31828 v37556 v39836 v30005 v34\
    035 v37613 v40016 v30097 v34217 v37708 v40213;v28562 v31433 v37281 v38988 v29236 v31798 v3755\
    2 v39831 v30004 v34033 v37609 v40011 v30096 v34215 v37704 v40208;v28538 v31414 v37264 v38969 v\
    29209 v31777 v37550 v39829 v29994 v34030 v37607 v40009 v30093 v34212 v37702 v40206;v28555 v314\
    41 v37273 v38979 v29228 v31807 v37551 v39830 v30003 v34032 v37608 v40010 v30095 v34214 v37703 \
    v40207;v28576 v31459 v37294 v39003 v29257 v31833 v37555 v39835 v30006 v34036 v37612 v40015 v30\
    098 v34218 v37707 v40212"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v41142/1043526/1053246 v41921/3061524/1350642 v42121/2514360/6204315 v42249/3160524/\
    3150642 v42121/2516043/4206513 v42249/3162405/5130462 v43079/3260415/3510462 v43107/3260415/35\
    10462 v41921/3605142/2460531 v46375/5261304/5314602 v42249/3614250/6240351 v46475/5623140/6423\
    501 v42249/3615042/4260531 v46475/5261304/5314602 v43107/3624051/4620351 v46868/5260314/351460\
    2;v28575/3604125/2450361 v31454/4503216/2543016 v37293/4602135/2435061 v39002/4602135/2435061 \
    v29256/3604125/2450361 v31828/4503216/2543016 v37556/5612034/4235601 v39836/5612034/4235601 v3\
    0005/3614025/4250361 v34035/4613025/4253061 v37613/5612034/4235601 v40016/5612034/4235601 v300\
    97/3614025/4250361 v34217/4613025/4253061 v37708/5612034/4235601 v40213/5612034/4235601;v28562\
    /3604125/2450361 v31433/4503216/2543016 v37281/4602135/2435061 v38988/4602135/2435061 v29236/3\
    604125/2450361 v31798/4503216/2543016 v37552/5612034/4235601 v39831/5612034/4235601 v30004/361\
    4025/4250361 v34033/4613025/4253061 v37609/5612034/4235601 v40011/5612034/4235601 v30096/36140\
    25/4250361 v34215/4613025/4253061 v37704/5612034/4235601 v40208/5612034/4235601;v28538/3604125\
    /2450361 v31414/4503216/2543016 v37264/4602135/2435061 v38969/4602135/2435061 v29209/3604125/2\
    450361 v31777/4503216/2543016 v37550/5612034/4235601 v39829/5612034/4235601 v29994/2605134/240\
    5631 v34030/4613025/4253061 v37607/5612034/4235601 v40009/5612034/4235601 v30093/3614025/42503\
    61 v34212/4613025/4253061 v37702/5612034/4235601 v40206/5612034/4235601;v28555/3604125/245036\
    1 v31441/4503216/2543016 v37273/4602135/2435061 v38979/4602135/2435061 v29228/3604125/2450361 \
    v31807/4503216/2543016 v37551/5612034/4235601 v39830/5612034/4235601 v30003/2605134/2405631 v3\
    4032/4613025/4253061 v37608/3604152/2460351 v40010/5612034/4235601 v30095/3614025/4250361 v342\
    14/4613025/4253061 v37703/5612034/4235601 v40207/5612034/4235601;v28576/3604125/2450361 v31459\
    /4503216/2543016 v37294/4602135/2435061 v39003/4602135/2435061 v29257/3604125/2450361 v31833/4\
    503216/2543016 v37555/5612034/4235601 v39835/5612034/4235601 v30006/3614025/4250361 v34036/461\
    3025/4253061 v37612/5612034/4235601 v40015/5612034/4235601 v30098/3614025/4250361 v34218/46130\
    25/4253061 v37707/5612034/4235601 v40212/5612034/4235601"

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
    ";;;;;;;;;;;v18273 v18705 v19191 v19719 v19191 v19719 v20881 v21025 v25723 v25955 v26271 v2697\
    5 v26271 v26975 v30394 v30862;v18269 v18698 v19179 v19701 v19182 v19704 v20873 v21014 v25715 v\
    25943 v26256 v26951 v26260 v26953 v30384 v30848;v18259 v18686 v19158 v19677 v19152 v19670 v208\
    64 v21003 v25703 v25929 v26241 v26924 v26226 v26915 v30373 v30835;v18264 v18692 v19166 v19686 \
    v19176 v19697 v20870 v21010 v25709 v25936 v26232 v26934 v26253 v26945 v30380 v30843;v18274 v18\
    706 v19190 v19718 v19194 v19722 v20879 v21023 v25720 v25952 v26269 v26974 v26275 v26971 v3039\
    1 v30859"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v18273/3601524/2350641 v18705/3601524/2350641 v19191/4601523/2356041 v19719/4601523\
    /2356041 v19191/4602315/2534061 v19719/4602315/2534061 v20881/5601324/2354601 v21025/5601324/2\
    354601 v25723/5601423/2356401 v25955/5601423/2356401 v26271/4601532/2365041 v26975/5601423/235\
    6401 v26271/4603215/2543061 v26975/5602314/2534601 v30394/5601324/2354601 v30862/5601324/23546\
    01;v18269/3601524/2350641 v18698/3601524/2350641 v19179/4601523/2356041 v19701/4601523/235604\
    1 v19182/4602315/2534061 v19704/4602315/2534061 v20873/5601324/2354601 v21014/5601324/2354601 \
    v25715/5601423/2356401 v25943/5601423/2356401 v26256/4601532/2365041 v26951/5601423/2356401 v2\
    6260/4603215/2543061 v26953/5602314/2534601 v30384/5601324/2354601 v30848/5601324/2354601;v182\
    59/3602415/2530461 v18686/3602415/2530461 v19158/4601523/2356041 v19677/4601523/2356041 v19152\
    /4602315/2534061 v19670/4602315/2534061 v20864/5602314/2534601 v21003/5602314/2534601 v25703/5\
    602314/2534601 v25929/5602314/2534601 v26241/4601532/2365041 v26924/5601423/2356401 v26226/460\
    3215/2543061 v26915/5602314/2534601 v30373/5602314/2534601 v30835/5602314/2534601;v18264/36015\
    24/2350641 v18692/3601524/2350641 v19166/4601523/2356041 v19686/4601523/2356041 v19176/4602315\
    /2534061 v19697/4602315/2534061 v20870/5601423/2356401 v21010/5601423/2356401 v25709/5601423/2\
    356401 v25936/5601423/2356401 v26232/4601532/2365041 v26934/5601423/2356401 v26253/4603215/254\
    3061 v26945/5602314/2534601 v30380/5601423/2356401 v30843/5601423/2356401;v18274/3601524/23506\
    41 v18706/3601524/2350641 v19190/4601523/2356041 v19718/4601523/2356041 v19194/4602315/253406\
    1 v19722/4602315/2534061 v20879/5602413/2536401 v21023/5602413/2536401 v25720/5602314/2534601 \
    v25952/5602314/2534601 v26269/4601532/2365041 v26974/5601423/2356401 v26275/4603215/2543061 v2\
    6971/5602314/2534601 v30391/5602413/2536401 v30859/5602413/2536401"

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

end EN.Certificate.ReplayGluingRows.Block095.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock095.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block095.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v18268 v18696 v19177 v19698 v19177 v19698 v20871 v21011 v25713 v25940 v26254 v2694\
    7 v26254 v26947 v30382 v30845;v18256 v18682 v19156 v19674 v19147 v19664 v20860 v20998 v25699 v\
    25924 v26239 v26920 v26220 v26909 v30369 v30830;v18263 v18690 v19164 v19683 v19171 v19691 v208\
    67 v21006 v25707 v25933 v26230 v26930 v26247 v26939 v30377 v30839;v18270 v18699 v19181 v19703 \
    v19180 v19702 v20872 v21013 v25714 v25942 v26258 v26952 v26257 v26950 v30383 v30847"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v18268/3601524/2350641 v18696/3601524/2350641 v19177/4601523/2356041 v19698/460152\
    3/2356041 v19177/4602315/2534061 v19698/4602315/2534061 v20871/5601324/2354601 v21011/5601324/\
    2354601 v25713/5601423/2356401 v25940/5601423/2356401 v26254/4601532/2365041 v26947/5601423/23\
    56401 v26254/4603215/2543061 v26947/5602314/2534601 v30382/5601324/2354601 v30845/5601324/2354\
    601;v18256/3602415/2530461 v18682/3602415/2530461 v19156/4601523/2356041 v19674/4601523/235604\
    1 v19147/4602315/2534061 v19664/4602315/2534061 v20860/5602314/2534601 v20998/5602314/2534601 \
    v25699/5602314/2534601 v25924/5602314/2534601 v26239/4601532/2365041 v26920/5601423/2356401 v2\
    6220/4603215/2543061 v26909/5602314/2534601 v30369/5602314/2534601 v30830/5602314/2534601;v182\
    63/3601524/2350641 v18690/3601524/2350641 v19164/4601523/2356041 v19683/4601523/2356041 v19171\
    /4602315/2534061 v19691/4602315/2534061 v20867/5601423/2356401 v21006/5601423/2356401 v25707/5\
    601423/2356401 v25933/5601423/2356401 v26230/4601532/2365041 v26930/5601423/2356401 v26247/460\
    3215/2543061 v26939/5602314/2534601 v30377/5601423/2356401 v30839/5601423/2356401;v18270/36024\
    15/2530461 v18699/3602415/2530461 v19181/4601523/2356041 v19703/4601523/2356041 v19180/4602315\
    /2534061 v19702/4602315/2534061 v20872/5602413/2536401 v21013/5602413/2536401 v25714/5602314/2\
    534601 v25942/5602314/2534601 v26258/4601532/2365041 v26952/5601423/2356401 v26257/4603215/254\
    3061 v26950/5602314/2534601 v30383/5602413/2536401 v30847/5602413/2536401"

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
    ";;;;;;;;;;;;;v18253/3601524/2350641 v18679/3601524/2350641 v19144/4601523/2356041 v19661/46015\
    23/2356041 v19144/4602315/2534061 v19661/4602315/2534061 v20858/5601324/2354601 v20996/5601324\
    /2354601 v25696/5601423/2356401 v25921/5601423/2356401 v26218/4601532/2365041 v26906/5601423/2\
    356401 v26218/4603215/2543061 v26906/5602314/2534601 v30367/5601324/2354601 v30828/5601324/235\
    4601;v18254/3601524/2350641 v18680/3601524/2350641 v19145/4601523/2356041 v19662/4601523/23560\
    41 v19155/4602315/2534061 v19673/4602315/2534061 v20859/5601423/2356401 v20997/5601423/235640\
    1 v25697/5601423/2356401 v25922/5601423/2356401 v26217/4601532/2365041 v26907/5601423/2356401 \
    v26238/4603215/2543061 v26919/5602314/2534601 v30368/5601423/2356401 v30829/5601423/2356401;v1\
    8260/3601524/2350641 v18687/3601524/2350641 v19151/4601523/2356041 v19669/4601523/2356041 v191\
    59/4602315/2534061 v19678/4602315/2534061 v20863/5601423/2356401 v21002/5601423/2356401 v25702\
    /5601423/2356401 v25928/5601423/2356401 v26224/4601532/2365041 v26914/5601423/2356401 v26242/4\
    603215/2543061 v26923/5602314/2534601 v30372/5601423/2356401 v30834/5601423/2356401"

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

end EN.Certificate.ReplayGluingRows.Block095.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block095.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v18262 v18689 v19163 v19682 v19163 v19682 v20866 v21005 v25706 v25932 v26229 v26\
    929 v26229 v26929 v30376 v30838;v18265 v18693 v19175 v19696 v19167 v19687 v20869 v21009 v2570\
    8 v25935 v26251 v26944 v26233 v26933 v30379 v30842"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v18262/3601524/2350641 v18689/3601524/2350641 v19163/4601523/2356041 v19682/4601\
    523/2356041 v19163/4602315/2534061 v19682/4602315/2534061 v20866/5601324/2354601 v21005/560132\
    4/2354601 v25706/5601423/2356401 v25932/5601423/2356401 v26229/4601532/2365041 v26929/5601423/\
    2356401 v26229/4603215/2543061 v26929/5602314/2534601 v30376/5601324/2354601 v30838/5601324/23\
    54601;v18265/3602415/2530461 v18693/3602415/2530461 v19175/4601523/2356041 v19696/4601523/2356\
    041 v19167/4602315/2534061 v19687/4602315/2534061 v20869/5602314/2534601 v21009/5602314/253460\
    1 v25708/5602314/2534601 v25935/5602314/2534601 v26251/4601532/2365041 v26944/5601423/2356401 \
    v26233/4603215/2543061 v26933/5602314/2534601 v30379/5602314/2534601 v30842/5602314/2534601"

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
    ";;;;;;;;;;;;;;;v18276/3601524/2350641 v18708/3601524/2350641 v19193/4601523/2356041 v19721/460\
    1523/2356041 v19193/4602315/2534061 v19721/4602315/2534061 v20878/5601324/2354601 v21022/56013\
    24/2354601 v25719/5601423/2356401 v25951/5601423/2356401 v26273/4601532/2365041 v26970/5601423\
    /2356401 v26273/4603215/2543061 v26970/5602314/2534601 v30390/5601324/2354601 v30858/5601324/2\
    354601"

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

end EN.Certificate.ReplayGluingRows.Block095.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block095 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block095



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block095.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block095.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row015From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block095.Rows008From000.Row015From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block095.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block095.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block095.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block095.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block095
end
end
