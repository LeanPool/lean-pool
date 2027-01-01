/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block039.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block033Matrix

/-! Check gluing witnesses and row contributions for certificate block 39. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block039



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v20430 v20457 v20578 v20636 v20578 v20636 v20774 v20801 v23974 v24007 v240\
    35 v24080 v24035 v24080 v24108 v24127;v20425 v20452 v20577 v20635 v20571 v20629 v20769 v20796 \
    v23968 v24001 v24034 v24079 v24029 v24074 v24103 v24122;v24911 v24966 v25005 v25043 v25435 v25\
    464 v25508 v25566 v27949 v28005 v28000 v28058 v29380 v29458 v29536 v29627;v24915 v24970 v2500\
    7 v25045 v25446 v25475 v25510 v25568 v27948 v28008 v27999 v28057 v29383 v29461 v29539 v29630;v\
    24913 v24968 v25006 v25044 v25445 v25474 v25509 v25567 v27950 v28006 v28001 v28059 v29381 v294\
    59 v29537 v29628;v24912 v24967 v25005 v25043 v25441 v25470 v25507 v25565 v27946 v28004 v27997 \
    v28055 v29378 v29456 v29534 v29625;v24898 v24999 v24953 v25037 v27947 v28007 v27998 v28056 v25\
    432 v25502 v25461 v25560 v29372 v29528 v29450 v29619"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v20430/2650413/3506421 v20457/2650413/3506421 v20578/2650413/3506421 v2063\
    6/2650413/3506421 v20578/2651304/5304621 v20636/2651304/5304621 v20774/2650314/3504621 v20801/\
    2650314/3504621 v23974/2650413/3506421 v24007/2650413/3506421 v24035/2650413/3506421 v24080/26\
    50413/3506421 v24035/2651304/5304621 v24080/2651304/5304621 v24108/2650314/3504621 v24127/2650\
    314/3504621;v20425/2651304/5304621 v20452/2651304/5304621 v20577/2650413/3506421 v20635/265041\
    3/3506421 v20571/2651304/5304621 v20629/2651304/5304621 v20769/2651403/5306421 v20796/2651403/\
    5306421 v23968/2651304/5304621 v24001/2651304/5304621 v24034/3650412/3560421 v24079/3650412/35\
    60421 v24029/2651304/5304621 v24074/2651304/5304621 v24103/3651402/5360421 v24122/3651402/5360\
    421;v24911/2460513/3506142 v24966/2460513/3506142 v25005/2460513/3506142 v25043/2460513/350614\
    2 v25435/3261405/5310462 v25464/3261405/5310462 v25508/3560412/3560412 v25566/3560412/3560412 \
    v27949/3650421/3650421 v28005/4560312/3564012 v28000/3650421/3650421 v28058/3650421/3650421 v2\
    9380/4560312/3564012 v29458/4560312/3564012 v29536/4560312/3564012 v29627/4560312/3564012;v249\
    15/2460513/3506142 v24970/2460513/3506142 v25007/3560412/3560412 v25045/3560412/3560412 v25446\
    /3560412/3560412 v25475/3560412/3560412 v25510/3560412/3560412 v25568/3560412/3560412 v27948/3\
    650421/3650421 v28008/4560312/3564012 v27999/3650421/3650421 v28057/3650421/3650421 v29383/456\
    0312/3564012 v29461/4560312/3564012 v29539/4560312/3564012 v29630/4560312/3564012;v24913/24605\
    13/3506142 v24968/2460513/3506142 v25006/2460513/3506142 v25044/2460513/3506142 v25445/3560412\
    /3560412 v25474/3560412/3560412 v25509/3560412/3560412 v25567/3560412/3560412 v27950/3650421/3\
    650421 v28006/4560312/3564012 v28001/3650421/3650421 v28059/3650421/3650421 v29381/4560312/356\
    4012 v29459/4560312/3564012 v29537/4560312/3564012 v29628/4560312/3564012;v24912/2460513/35061\
    42 v24967/2460513/3506142 v25005/3560412/3560412 v25043/3560412/3560412 v25441/3261405/531046\
    2 v25470/3261405/5310462 v25507/3560412/3560412 v25565/3560412/3560412 v27946/3650421/3650421 \
    v28004/4560312/3564012 v27997/3650421/3650421 v28055/3650421/3650421 v29378/4560312/3564012 v2\
    9456/4560312/3564012 v29534/4560312/3564012 v29625/4560312/3564012;v24898/2640531/3605241 v249\
    99/2640531/3605241 v24953/2640531/3605241 v25037/2640531/3605241 v27947/4650321/3654021 v28007\
    /3560412/3560412 v27998/4650321/3654021 v28056/4650321/3654021 v25432/3621450/6320451 v25502/3\
    650421/3650421 v25461/3621450/6320451 v25560/3650421/3650421 v29372/4650321/3654021 v29528/465\
    0321/3654021 v29450/4650321/3654021 v29619/4650321/3654021"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 27) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 27) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1 = true

theorem Row020From000Tail : ∀ j : Fin 7, Row020From000Claim (indexAfter (n := 27) 20 j) := by
  decide +kernel

theorem Row020From000Check : ∀ j : Fin 27, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 27) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block039

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block039



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v20424 v20451 v20570 v20628 v20570 v20628 v20768 v20795 v23967 v24000 v24\
    028 v24073 v24028 v24073 v24102 v24121;v24905 v24960 v25000 v25038 v25434 v25463 v25495 v2555\
    3 v27939 v27981 v27992 v28048 v29353 v29431 v29509 v29600;v24909 v24964 v25002 v25040 v25436 v\
    25465 v25497 v25555 v27942 v27984 v27991 v28051 v29356 v29434 v29512 v29603;v24907 v24962 v250\
    01 v25039 v25435 v25464 v25496 v25554 v27940 v27982 v27993 v28049 v29354 v29432 v29510 v29601;\
    v24906 v24961 v24999 v25037 v25432 v25461 v25493 v25551 v27938 v27980 v27989 v28047 v29351 v29\
    429 v29507 v29598;v24905 v25000 v24960 v25038 v27939 v27992 v27981 v28048 v25434 v25495 v2546\
    3 v25553 v29353 v29509 v29431 v29600"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v20424/2560413/3506412 v20451/2560413/3506412 v20570/2560413/3506412 v206\
    28/2560413/3506412 v20570/2561304/5304612 v20628/2561304/5304612 v20768/2560314/3504612 v20795\
    /2560314/3504612 v23967/2560413/3506412 v24000/2560413/3506412 v24028/3560412/3560412 v24073/3\
    560412/3560412 v24028/3561204/5340612 v24073/3561204/5340612 v24102/4560213/3546012 v24121/456\
    0213/3546012;v24905/2460513/3506142 v24960/2460513/3506142 v25000/3560412/3560412 v25038/35604\
    12/3560412 v25434/4560312/3564012 v25463/4560312/3564012 v25495/4560312/3564012 v25553/4560312\
    /3564012 v27939/4560312/3564012 v27981/4560312/3564012 v27992/3650421/3650421 v28048/4560312/3\
    564012 v29353/4560312/3564012 v29431/4560312/3564012 v29509/4560312/3564012 v29600/4560312/356\
    4012;v24909/2460513/3506142 v24964/2460513/3506142 v25002/3560412/3560412 v25040/3560412/35604\
    12 v25436/4560312/3564012 v25465/4560312/3564012 v25497/4560312/3564012 v25555/4560312/356401\
    2 v27942/4560312/3564012 v27984/4560312/3564012 v27991/3650421/3650421 v28051/4560312/3564012 \
    v29356/4560312/3564012 v29434/4560312/3564012 v29512/4560312/3564012 v29603/4560312/3564012;v2\
    4907/2460513/3506142 v24962/2460513/3506142 v25001/3560412/3560412 v25039/3560412/3560412 v254\
    35/4560312/3564012 v25464/4560312/3564012 v25496/4560312/3564012 v25554/4560312/3564012 v27940\
    /4560312/3564012 v27982/4560312/3564012 v27993/3650421/3650421 v28049/4560312/3564012 v29354/4\
    560312/3564012 v29432/4560312/3564012 v29510/4560312/3564012 v29601/4560312/3564012;v24906/246\
    0513/3506142 v24961/2460513/3506142 v24999/3560412/3560412 v25037/3560412/3560412 v25432/45603\
    12/3564012 v25461/4560312/3564012 v25493/4560312/3564012 v25551/4560312/3564012 v27938/4560312\
    /3564012 v27980/4560312/3564012 v27989/3650421/3650421 v28047/4560312/3564012 v29351/4560312/3\
    564012 v29429/4560312/3564012 v29507/4560312/3564012 v29598/4560312/3564012;v24905/2640531/360\
    5241 v25000/3650421/3650421 v24960/2640531/3605241 v25038/3650421/3650421 v27939/4650321/36540\
    21 v27992/3560412/3560412 v27981/4650321/3654021 v28048/4650321/3654021 v25434/4650321/365402\
    1 v25495/4650321/3654021 v25463/4650321/3654021 v25553/4650321/3654021 v29353/4650321/3654021 \
    v29509/4650321/3654021 v29431/4650321/3654021 v29600/4650321/3654021"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 27) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 27) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1 = true

theorem Row021From000Tail : ∀ j : Fin 6, Row021From000Claim (indexAfter (n := 27) 21 j) := by
  decide +kernel

theorem Row021From000Check : ∀ j : Fin 27, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 27) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block039

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block039



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v20111 v20129 v20221 v20260 v20221 v20260 v20666 v20685 v23657 v23680 v2\
    3707 v23755 v23707 v23755 v23924 v23948;v20113 v20131 v20223 v20262 v20232 v20271 v20668 v2068\
    7 v23660 v23683 v23710 v23758 v23721 v23769 v23927 v23951;v20112 v20130 v20222 v20261 v20222 v\
    20261 v20667 v20686 v23658 v23681 v23708 v23756 v23708 v23756 v23925 v23949;v20106 v20124 v202\
    20 v20259 v20215 v20254 v20661 v20680 v23651 v23674 v23706 v23754 v23700 v23748 v23918 v23942;\
    v24865 v24913 v24882 v24968 v27774 v27843 v27805 v27909 v24913 v25387 v24968 v25423 v27843 v29\
    031 v27909 v29074"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v20111/5260413/3516402 v20129/5260413/3516402 v20221/5260413/3516402 v20\
    260/5260413/3516402 v20221/5261304/5314602 v20260/5261304/5314602 v20666/5260314/3514602 v2068\
    5/5260314/3514602 v23657/5460312/3564102 v23680/5460312/3564102 v23707/5460312/3564102 v23755/\
    5460312/3564102 v23707/5461203/5346102 v23755/5461203/5346102 v23924/5460213/3546102 v23948/54\
    60213/3546102;v20113/5260413/3516402 v20131/5260413/3516402 v20223/5260413/3516402 v20262/5260\
    413/3516402 v20232/5261304/5314602 v20271/5261304/5314602 v20668/5260413/3516402 v20687/526041\
    3/3516402 v23660/5460312/3564102 v23683/5460312/3564102 v23710/5460312/3564102 v23758/5460312/\
    3564102 v23721/5461203/5346102 v23769/5461203/5346102 v23927/5460312/3564102 v23951/5460312/35\
    64102;v20112/5260413/3516402 v20130/5260413/3516402 v20222/5260413/3516402 v20261/5260413/3516\
    402 v20222/6251304/5314620 v20261/6251304/5314620 v20667/5260314/3514602 v20686/5260314/351460\
    2 v23658/5460312/3564102 v23681/5460312/3564102 v23708/5460312/3564102 v23756/5460312/3564102 \
    v23708/6451203/5346120 v23756/6451203/5346120 v23925/5460213/3546102 v23949/5460213/3546102;v2\
    0106/5261304/5314602 v20124/5261304/5314602 v20220/5260413/3516402 v20259/5260413/3516402 v202\
    15/5261304/5314602 v20254/5261304/5314602 v20661/5261403/5316402 v20680/5261403/5316402 v23651\
    /5461203/5346102 v23674/5461203/5346102 v23706/5460312/3564102 v23754/5460312/3564102 v23700/5\
    461203/5346102 v23748/5461203/5346102 v23918/5461302/5364102 v23942/5461302/5364102;v24865/635\
    0421/3651420 v24913/6350421/3651420 v24882/6350421/3651420 v24968/6350421/3651420 v27774/64503\
    21/3654120 v27843/6450321/3654120 v27805/6450321/3654120 v27909/6450321/3654120 v24913/6531240\
    /6342510 v25387/6450321/3654120 v24968/6531240/6342510 v25423/6450321/3654120 v27843/6541230/6\
    345210 v29031/6450321/3654120 v27909/6541230/6345210 v29074/6450321/3654120"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 27) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 27) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1 = true

theorem Row022From000Tail : ∀ j : Fin 5, Row022From000Claim (indexAfter (n := 27) 22 j) := by
  decide +kernel

theorem Row022From000Check : ∀ j : Fin 27, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 27) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block039

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block039



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v20116 v20134 v20234 v20273 v20234 v20273 v20670 v20689 v23665 v23688 v\
    23726 v23774 v23726 v23774 v23931 v23955;v20113 v20131 v20232 v20271 v20223 v20262 v20668 v206\
    87 v23660 v23683 v23721 v23769 v23710 v23758 v23927 v23951;v20107 v20125 v20228 v20267 v20216 \
    v20255 v20663 v20682 v23653 v23676 v23716 v23764 v23702 v23750 v23921 v23945;v24866 v24927 v24\
    883 v24982 v27776 v27861 v27807 v27927 v24914 v25388 v24969 v25424 v27845 v29033 v27911 v29076"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v20116/5260413/3516402 v20134/5260413/3516402 v20234/5260413/3516402 v2\
    0273/5260413/3516402 v20234/5261304/5314602 v20273/5261304/5314602 v20670/5260314/3514602 v206\
    89/5260314/3514602 v23665/5460312/3564102 v23688/5460312/3564102 v23726/5460312/3564102 v23774\
    /5460312/3564102 v23726/5461203/5346102 v23774/5461203/5346102 v23931/5460213/3546102 v23955/5\
    460213/3546102;v20113/6251304/5314620 v20131/6251304/5314620 v20232/6250413/3516420 v20271/625\
    0413/3516420 v20223/6251304/5314620 v20262/6251304/5314620 v20668/6251304/5314620 v20687/62513\
    04/5314620 v23660/6451203/5346120 v23683/6451203/5346120 v23721/6450312/3564120 v23769/6450312\
    /3564120 v23710/6451203/5346120 v23758/6451203/5346120 v23927/6451203/5346120 v23951/6451203/5\
    346120;v20107/5261304/5314602 v20125/5261304/5314602 v20228/5260413/3516402 v20267/5260413/351\
    6402 v20216/5261304/5314602 v20255/5261304/5314602 v20663/5261403/5316402 v20682/5261403/53164\
    02 v23653/5461203/5346102 v23676/5461203/5346102 v23716/5460312/3564102 v23764/5460312/356410\
    2 v23702/5461203/5346102 v23750/5461203/5346102 v23921/5461302/5364102 v23945/5461302/5364102;\
    v24866/6531240/6342510 v24927/6350421/3651420 v24883/6531240/6342510 v24982/6350421/3651420 v2\
    7776/6541230/6345210 v27861/6450321/3654120 v27807/6541230/6345210 v27927/6450321/3654120 v249\
    14/6531240/6342510 v25388/6541230/6345210 v24969/6531240/6342510 v25424/6541230/6345210 v27845\
    /6541230/6345210 v29033/6541230/6345210 v27911/6541230/6345210 v29076/6541230/6345210"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 27) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 27) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1 = true

theorem Row023From000Tail : ∀ j : Fin 4, Row023From000Claim (indexAfter (n := 27) 23 j) := by
  decide +kernel

theorem Row023From000Check : ∀ j : Fin 27, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 27) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block039

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block039



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v20111 v20129 v20221 v20260 v20221 v20260 v20666 v20685 v23657 v23680 \
    v23707 v23755 v23707 v23755 v23924 v23948;v20106 v20124 v20220 v20259 v20215 v20254 v20661 v20\
    680 v23651 v23674 v23706 v23754 v23700 v23748 v23918 v23942;v24861 v24907 v24878 v24962 v2776\
    9 v27836 v27800 v27902 v24912 v25383 v24967 v25419 v27842 v29026 v27908 v29069"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v20111/6250413/3516420 v20129/6250413/3516420 v20221/6250413/3516420 v\
    20260/6250413/3516420 v20221/6251304/5314620 v20260/6251304/5314620 v20666/6250314/3514620 v20\
    685/6250314/3514620 v23657/6450312/3564120 v23680/6450312/3564120 v23707/6450312/3564120 v2375\
    5/6450312/3564120 v23707/6451203/5346120 v23755/6451203/5346120 v23924/6450213/3546120 v23948/\
    6450213/3546120;v20106/6251304/5314620 v20124/6251304/5314620 v20220/6250413/3516420 v20259/62\
    50413/3516420 v20215/6251304/5314620 v20254/6251304/5314620 v20661/6251403/5316420 v20680/6251\
    403/5316420 v23651/6451203/5346120 v23674/6451203/5346120 v23706/6450312/3564120 v23754/645031\
    2/3564120 v23700/6451203/5346120 v23748/6451203/5346120 v23918/6451302/5364120 v23942/6451302/\
    5364120;v24861/6240531/3615240 v24907/6350421/3651420 v24878/6240531/3615240 v24962/6350421/36\
    51420 v27769/6450321/3654120 v27836/6450321/3654120 v27800/6450321/3654120 v27902/6450321/3654\
    120 v24912/6531240/6342510 v25383/6450321/3654120 v24967/6531240/6342510 v25419/6450321/365412\
    0 v27842/6541230/6345210 v29026/6450321/3654120 v27908/6541230/6345210 v29069/6450321/3654120"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 27) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 27) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1 = true

theorem Row024From000Tail : ∀ j : Fin 3, Row024From000Claim (indexAfter (n := 27) 24 j) := by
  decide +kernel

theorem Row024From000Check : ∀ j : Fin 27, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 27) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block039

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block039



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v20105 v20123 v20214 v20253 v20214 v20253 v20660 v20679 v23650 v2367\
    3 v23699 v23747 v23699 v23747 v23917 v23941;v24861 v24900 v24878 v24955 v27762 v27828 v27793 v\
    27894 v24911 v25377 v24966 v25413 v27841 v29019 v27907 v29062"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v20105/5260413/3516402 v20123/5260413/3516402 v20214/5260413/3516402 \
    v20253/5260413/3516402 v20214/5261304/5314602 v20253/5261304/5314602 v20660/5260314/3514602 v2\
    0679/5260314/3514602 v23650/5460312/3564102 v23673/5460312/3564102 v23699/5460312/3564102 v237\
    47/5460312/3564102 v23699/5461203/5346102 v23747/5461203/5346102 v23917/5460213/3546102 v23941\
    /5460213/3546102;v24861/6350421/3651420 v24900/6350421/3651420 v24878/6350421/3651420 v24955/6\
    350421/3651420 v27762/6450321/3654120 v27828/6450321/3654120 v27793/6450321/3654120 v27894/645\
    0321/3654120 v24911/6531240/6342510 v25377/6450321/3654120 v24966/6531240/6342510 v25413/64503\
    21/3654120 v27841/6541230/6345210 v29019/6450321/3654120 v27907/6541230/6345210 v29062/6450321\
    /3654120"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 27) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 27) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1 = true

theorem Row025From000Tail : ∀ j : Fin 2, Row025From000Claim (indexAfter (n := 27) 25 j) := by
  decide +kernel

theorem Row025From000Check : ∀ j : Fin 27, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 27) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block039

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block039



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v20111 v23657 v20221 v23707 v20221 v23707 v20666 v23924 v20129 v2368\
    0 v20260 v23755 v20260 v23755 v20685 v23948"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v20111/5624031/4625301 v23657/5643021/4653201 v20221/5623140/642350\
    1 v23707/5642130/6435201 v20221/5624031/4625301 v23707/5643021/4653201 v20666/5623041/4623501 \
    v23924/5642031/4635201 v20129/5624031/4625301 v23680/5643021/4653201 v20260/5623140/6423501 v2\
    3755/5642130/6435201 v20260/5624031/4625301 v23755/5643021/4653201 v20685/5623041/4623501 v239\
    48/5642031/4635201"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 27) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 27) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1 = true

theorem Row026From000Tail : ∀ j : Fin 1, Row026From000Claim (indexAfter (n := 27) 26 j) := by
  decide +kernel

theorem Row026From000Check : ∀ j : Fin 27, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 27) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block039

end
