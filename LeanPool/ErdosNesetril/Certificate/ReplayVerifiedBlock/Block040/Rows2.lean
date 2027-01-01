/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block040.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block040Matrix

/-! Check gluing witnesses and row contributions for certificate block 40. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block040



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v37052 v37080 v37117 v37172 v37117 v37172 v37509 v37536 v37090 v38744 v3720\
    1 v38786 v37201 v38786 v37544 v39822;v37042 v37066 v37104 v37170 v37102 v37155 v37501 v37524 v\
    37068 v38734 v37157 v38773 v37183 v38771 v37528 v39814;v28564 v28817 v32875 v32991 v28630 v288\
    95 v32933 v33060 v30017 v30114 v34065 v34247 v30060 v30205 v34156 v34352;v28549 v28802 v32868 \
    v32984 v28615 v28880 v32926 v33053 v30012 v30106 v34056 v34238 v30055 v30197 v34147 v34343;v28\
    540 v28783 v32859 v32975 v28606 v28861 v32917 v33044 v29996 v30087 v34046 v34228 v30039 v3017\
    8 v34137 v34333;v28583 v28836 v32896 v33012 v28649 v28914 v32954 v33081 v30021 v30141 v34100 v\
    34282 v30064 v30232 v34191 v34387;v28557 v28810 v32860 v32976 v28623 v28888 v32918 v33045 v300\
    05 v30097 v34035 v34217 v30048 v30188 v34126 v34322;v37218 v38899 v37285 v38993 v37304 v39015 \
    v37566 v39848 v37243 v38942 v37363 v39084 v37382 v39106 v37597 v39885"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v37052/5461203/5346102 v37080/5460312/3564102 v37117/5460312/3564102 v37172\
    /5460312/3564102 v37117/5461203/5346102 v37172/5461203/5346102 v37509/5460213/3546102 v37536/5\
    460213/3546102 v37090/6453021/4653120 v38744/5461203/5346102 v37201/6452130/6435120 v38786/546\
    0312/3564102 v37201/6453021/4653120 v38786/5461203/5346102 v37544/6452031/4635120 v39822/54602\
    13/3546102;v37042/5461203/5346102 v37066/5461203/5346102 v37104/6452130/6435120 v37170/5460312\
    /3564102 v37102/5461203/5346102 v37155/5461203/5346102 v37501/5461302/5364102 v37524/5461302/5\
    364102 v37068/6452130/6435120 v38734/5461203/5346102 v37157/6452130/6435120 v38773/6452130/643\
    5120 v37183/6453021/4653120 v38771/5461203/5346102 v37528/6453120/6453120 v39814/5461302/53641\
    02;v28564/6423105/5423160 v28817/6423105/5423160 v32875/6532104/5432610 v32991/6532104/543261\
    0 v28630/6423105/5423160 v28895/6423105/5423160 v32933/6532104/5432610 v33060/6532104/5432610 \
    v30017/6532104/5432610 v30114/6532104/5432610 v34065/6542103/5436210 v34247/6542103/5436210 v3\
    0060/6532104/5432610 v30205/6532104/5432610 v34156/6542103/5436210 v34352/6542103/5436210;v285\
    49/6423105/5423160 v28802/6423105/5423160 v32868/6532104/5432610 v32984/6532104/5432610 v28615\
    /6423105/5423160 v28880/6423105/5423160 v32926/6532104/5432610 v33053/6532104/5432610 v30012/6\
    532104/5432610 v30106/6532104/5432610 v34056/6542103/5436210 v34238/6542103/5436210 v30055/653\
    2104/5432610 v30197/6532104/5432610 v34147/6542103/5436210 v34343/6542103/5436210;v28540/64231\
    05/5423160 v28783/6423105/5423160 v32859/6532104/5432610 v32975/6532104/5432610 v28606/6423105\
    /5423160 v28861/6423105/5423160 v32917/6532104/5432610 v33044/6532104/5432610 v29996/6532104/5\
    432610 v30087/6532104/5432610 v34046/6542103/5436210 v34228/6542103/5436210 v30039/6532104/543\
    2610 v30178/6532104/5432610 v34137/6542103/5436210 v34333/6542103/5436210;v28583/6423105/54231\
    60 v28836/6423105/5423160 v32896/6532104/5432610 v33012/6532104/5432610 v28649/6423105/542316\
    0 v28914/6423105/5423160 v32954/6532104/5432610 v33081/6532104/5432610 v30021/6423015/4523160 \
    v30141/6532104/5432610 v34100/6542103/5436210 v34282/6542103/5436210 v30064/6423015/4523160 v3\
    0232/6532104/5432610 v34191/6542103/5436210 v34387/6542103/5436210;v28557/6423105/5423160 v288\
    10/6423105/5423160 v32860/6542103/5436210 v32976/6542103/5436210 v28623/6423105/5423160 v28888\
    /6423105/5423160 v32918/6542103/5436210 v33045/6542103/5436210 v30005/6532104/5432610 v30097/6\
    532104/5432610 v34035/6542103/5436210 v34217/6542103/5436210 v30048/6532104/5432610 v30188/653\
    2104/5432610 v34126/6542103/5436210 v34322/6542103/5436210;v37218/6452130/6435120 v38899/64521\
    30/6435120 v37285/6452130/6435120 v38993/6452130/6435120 v37304/6543021/4653210 v39015/6543021\
    /4653210 v37566/6452130/6435120 v39848/6452130/6435120 v37243/6452130/6435120 v38942/6452130/6\
    435120 v37363/6452130/6435120 v39084/6452130/6435120 v37382/6543021/4653210 v39106/6543021/465\
    3210 v37597/6452130/6435120 v39885/6452130/6435120"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 27) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 27) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1 = true

theorem Row019From000Tail : ∀ j : Fin 8, Row019From000Claim (indexAfter (n := 27) 19 j) := by
  decide +kernel

theorem Row019From000Check : ∀ j : Fin 27, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 27) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block040

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block040



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v37040 v37064 v37100 v37153 v37100 v37153 v37499 v37522 v37064 v38732 v371\
    53 v38769 v37153 v38769 v37522 v39812;v28561 v28814 v32872 v32988 v28627 v28892 v32930 v33057 \
    v29995 v30110 v34060 v34242 v30038 v30201 v34151 v34347;v28546 v28799 v32865 v32981 v28612 v28\
    877 v32923 v33050 v29993 v30102 v34051 v34233 v30036 v30193 v34142 v34338;v28537 v28780 v3285\
    6 v32972 v28603 v28858 v32914 v33041 v29992 v30083 v34041 v34223 v30035 v30174 v34132 v34328;v\
    28571 v28824 v32883 v32999 v28637 v28902 v32941 v33068 v29997 v30123 v34075 v34257 v30040 v302\
    14 v34166 v34362;v28554 v28807 v32856 v32972 v28620 v28885 v32914 v33041 v29994 v30093 v34030 \
    v34212 v30037 v30184 v34121 v34317;v37210 v38880 v37281 v38988 v37266 v38971 v37552 v39831 v37\
    235 v38923 v37359 v39079 v37344 v39062 v37583 v39868"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v37040/5461203/5346102 v37064/5460312/3564102 v37100/6452130/6435120 v3715\
    3/5460312/3564102 v37100/5461203/5346102 v37153/5461203/5346102 v37499/5460213/3546102 v37522/\
    5460213/3546102 v37064/6453021/4653120 v38732/5461203/5346102 v37153/6452130/6435120 v38769/64\
    52130/6435120 v37153/6453021/4653120 v38769/5461203/5346102 v37522/6452031/4635120 v39812/5460\
    213/3546102;v28561/6423105/5423160 v28814/6423105/5423160 v32872/6532104/5432610 v32988/653210\
    4/5432610 v28627/6423105/5423160 v28892/6423105/5423160 v32930/6532104/5432610 v33057/6532104/\
    5432610 v29995/6423015/4523160 v30110/6532104/5432610 v34060/6542103/5436210 v34242/6542103/54\
    36210 v30038/6423015/4523160 v30201/6532104/5432610 v34151/6542103/5436210 v34347/6542103/5436\
    210;v28546/6423105/5423160 v28799/6423105/5423160 v32865/6532104/5432610 v32981/6532104/543261\
    0 v28612/6423105/5423160 v28877/6423105/5423160 v32923/6532104/5432610 v33050/6532104/5432610 \
    v29993/6423015/4523160 v30102/6532104/5432610 v34051/6542103/5436210 v34233/6542103/5436210 v3\
    0036/6423015/4523160 v30193/6532104/5432610 v34142/6542103/5436210 v34338/6542103/5436210;v285\
    37/6423105/5423160 v28780/6423105/5423160 v32856/6532104/5432610 v32972/6532104/5432610 v28603\
    /6423105/5423160 v28858/6423105/5423160 v32914/6532104/5432610 v33041/6532104/5432610 v29992/6\
    532104/5432610 v30083/6532104/5432610 v34041/6542103/5436210 v34223/6542103/5436210 v30035/653\
    2104/5432610 v30174/6532104/5432610 v34132/6542103/5436210 v34328/6542103/5436210;v28571/64231\
    05/5423160 v28824/6423105/5423160 v32883/6532104/5432610 v32999/6532104/5432610 v28637/6423105\
    /5423160 v28902/6423105/5423160 v32941/6532104/5432610 v33068/6532104/5432610 v29997/6423015/4\
    523160 v30123/6532104/5432610 v34075/6542103/5436210 v34257/6542103/5436210 v30040/6423015/452\
    3160 v30214/6532104/5432610 v34166/6542103/5436210 v34362/6542103/5436210;v28554/6423105/54231\
    60 v28807/6423105/5423160 v32856/6542103/5436210 v32972/6542103/5436210 v28620/6423105/542316\
    0 v28885/6423105/5423160 v32914/6542103/5436210 v33041/6542103/5436210 v29994/6423015/4523160 \
    v30093/6532104/5432610 v34030/6542103/5436210 v34212/6542103/5436210 v30037/6423015/4523160 v3\
    0184/6532104/5432610 v34121/6542103/5436210 v34317/6542103/5436210;v37210/6543021/4653210 v388\
    80/6543021/4653210 v37281/6452130/6435120 v38988/6452130/6435120 v37266/6543021/4653210 v38971\
    /6543021/4653210 v37552/6542031/4635210 v39831/6542031/4635210 v37235/6543021/4653210 v38923/6\
    543021/4653210 v37359/6452130/6435120 v39079/6452130/6435120 v37344/6543021/4653210 v39062/654\
    3021/4653210 v37583/6542031/4635210 v39868/6542031/4635210"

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

end EN.Certificate.ReplayGluingRows.Block040

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block040



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v20430 v20457 v20578 v20636 v20578 v20636 v20774 v20801 v23974 v24007 v24\
    035 v24080 v24035 v24080 v24108 v24127;v20431 v20458 v20579 v20637 v20579 v20637 v20775 v2080\
    2 v23975 v24008 v24036 v24081 v24036 v24081 v24109 v24128;v20419 v20446 v20576 v20634 v20556 v\
    20614 v20762 v20789 v23961 v23994 v24034 v24079 v24022 v24067 v24103 v24122;v20432 v20459 v205\
    80 v20638 v20594 v20652 v20776 v20803 v23976 v24009 v24037 v24082 v24048 v24093 v24110 v24129;\
    v20425 v20452 v20577 v20635 v20571 v20629 v20769 v20796 v23968 v24001 v24034 v24079 v24029 v24\
    074 v24103 v24122;v27317 v27352 v27359 v27387 v29375 v29453 v29531 v29622 v29381 v29537 v2945\
    9 v29628 v31912 v31957 v31962 v32015"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v20430/5620413/3526401 v20457/5620413/3526401 v20578/5620413/3526401 v206\
    36/5620413/3526401 v20578/5621304/5324601 v20636/5621304/5324601 v20774/5620314/3524601 v20801\
    /5620314/3524601 v23974/5620413/3526401 v24007/5620413/3526401 v24035/5620413/3526401 v24080/5\
    620413/3526401 v24035/5621304/5324601 v24080/5621304/5324601 v24108/5620314/3524601 v24127/562\
    0314/3524601;v20431/5620413/3526401 v20458/5620413/3526401 v20579/5620413/3526401 v20637/56204\
    13/3526401 v20579/6521304/5324610 v20637/6521304/5324610 v20775/5620314/3524601 v20802/5620314\
    /3524601 v23975/5620413/3526401 v24008/5620413/3526401 v24036/5620413/3526401 v24081/5620413/3\
    526401 v24036/6521304/5324610 v24081/6521304/5324610 v24109/5620314/3524601 v24128/5620314/352\
    4601;v20419/5621304/5324601 v20446/5621304/5324601 v20576/5620413/3526401 v20634/5620413/35264\
    01 v20556/5621304/5324601 v20614/5621304/5324601 v20762/5621304/5324601 v20789/5621304/532460\
    1 v23961/5621304/5324601 v23994/5621304/5324601 v24034/5620413/3526401 v24079/5620413/3526401 \
    v24022/5621304/5324601 v24067/5621304/5324601 v24103/5621304/5324601 v24122/5621304/5324601;v2\
    0432/5620413/3526401 v20459/5620413/3526401 v20580/5620413/3526401 v20638/5620413/3526401 v205\
    94/5621304/5324601 v20652/5621304/5324601 v20776/5620413/3526401 v20803/5620413/3526401 v23976\
    /5620413/3526401 v24009/5620413/3526401 v24037/5620413/3526401 v24082/5620413/3526401 v24048/5\
    621304/5324601 v24093/5621304/5324601 v24110/5620413/3526401 v24129/5620413/3526401;v20425/562\
    1304/5324601 v20452/5621304/5324601 v20577/5620413/3526401 v20635/5620413/3526401 v20571/56213\
    04/5324601 v20629/5621304/5324601 v20769/5621403/5326401 v20796/5621403/5326401 v23968/5621304\
    /5324601 v24001/5621304/5324601 v24034/5630412/3562401 v24079/5630412/3562401 v24029/5621304/5\
    324601 v24074/5621304/5324601 v24103/5631402/5362401 v24122/5631402/5362401;v27317/4510623/325\
    6014 v27352/4510623/3256014 v27359/5410632/3265104 v27387/4510623/3256014 v29375/5630412/35624\
    01 v29453/5630412/3562401 v29531/5630412/3562401 v29622/5630412/3562401 v29381/6530421/365241\
    0 v29537/6530421/3652410 v29459/6530421/3652410 v29628/6530421/3652410 v31912/5630412/3562401 \
    v31957/5630412/3562401 v31962/6530421/3652410 v32015/5630412/3562401"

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

end EN.Certificate.ReplayGluingRows.Block040

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block040



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v20430 v20457 v20578 v20636 v20578 v20636 v20774 v20801 v23974 v24007 v2\
    4035 v24080 v24035 v24080 v24108 v24127;v20419 v20446 v20576 v20634 v20556 v20614 v20762 v2078\
    9 v23961 v23994 v24034 v24079 v24022 v24067 v24103 v24122;v20432 v20459 v20580 v20638 v20594 v\
    20652 v20776 v20803 v23976 v24009 v24037 v24082 v24048 v24093 v24110 v24129;v20425 v20452 v205\
    77 v20635 v20571 v20629 v20769 v20796 v23968 v24001 v24034 v24079 v24029 v24074 v24103 v24122;\
    v27316 v27360 v27351 v27386 v29383 v29461 v29539 v29630 v29373 v29529 v29451 v29620 v31910 v31\
    964 v31955 v32013"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v20430/6520413/3526410 v20457/6520413/3526410 v20578/6520413/3526410 v20\
    636/6520413/3526410 v20578/6521304/5324610 v20636/6521304/5324610 v20774/6520314/3524610 v2080\
    1/6520314/3524610 v23974/6520413/3526410 v24007/6520413/3526410 v24035/6520413/3526410 v24080/\
    6520413/3526410 v24035/6521304/5324610 v24080/6521304/5324610 v24108/6520314/3524610 v24127/65\
    20314/3524610;v20419/6521304/5324610 v20446/6521304/5324610 v20576/6520413/3526410 v20634/6520\
    413/3526410 v20556/6521304/5324610 v20614/6521304/5324610 v20762/6521304/5324610 v20789/652130\
    4/5324610 v23961/6521304/5324610 v23994/6521304/5324610 v24034/6520413/3526410 v24079/6520413/\
    3526410 v24022/6521304/5324610 v24067/6521304/5324610 v24103/6521304/5324610 v24122/6521304/53\
    24610;v20432/6520413/3526410 v20459/6520413/3526410 v20580/6520413/3526410 v20638/6520413/3526\
    410 v20594/6521304/5324610 v20652/6521304/5324610 v20776/6520413/3526410 v20803/6520413/352641\
    0 v23976/6520413/3526410 v24009/6520413/3526410 v24037/6520413/3526410 v24082/6520413/3526410 \
    v24048/6521304/5324610 v24093/6521304/5324610 v24110/6520413/3526410 v24129/6520413/3526410;v2\
    0425/6521304/5324610 v20452/6521304/5324610 v20577/6520413/3526410 v20635/6520413/3526410 v205\
    71/6521304/5324610 v20629/6521304/5324610 v20769/6521403/5326410 v20796/6521403/5326410 v23968\
    /6521304/5324610 v24001/6521304/5324610 v24034/6530412/3562410 v24079/6530412/3562410 v24029/6\
    521304/5324610 v24074/6521304/5324610 v24103/6531402/5362410 v24122/6531402/5362410;v27316/541\
    0632/3265104 v27360/4510623/3256014 v27351/6420531/3625140 v27386/6420531/3625140 v29383/56304\
    12/3562401 v29461/5630412/3562401 v29539/5630412/3562401 v29630/5630412/3562401 v29373/6530421\
    /3652410 v29529/6530421/3652410 v29451/6530421/3652410 v29620/6530421/3652410 v31910/6530421/3\
    652410 v31964/5630412/3562401 v31955/6530421/3652410 v32013/6530421/3652410"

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

end EN.Certificate.ReplayGluingRows.Block040

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block040



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v20417 v20444 v20554 v20612 v20554 v20612 v20760 v20787 v23959 v23992 v\
    24020 v24065 v24020 v24065 v24101 v24120;v20420 v20447 v20557 v20615 v20586 v20644 v20763 v207\
    90 v23962 v23995 v24023 v24068 v24043 v24088 v24104 v24123;v20418 v20445 v20555 v20613 v20569 \
    v20627 v20761 v20788 v23960 v23993 v24021 v24066 v24028 v24073 v24102 v24121;v27308 v27346 v27\
    345 v27381 v29356 v29434 v29512 v29603 v29354 v29510 v29432 v29601 v31904 v31949 v31946 v32007"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v20417/5620413/3526401 v20444/5620413/3526401 v20554/5620413/3526401 v2\
    0612/5620413/3526401 v20554/5621304/5324601 v20612/5621304/5324601 v20760/5620314/3524601 v207\
    87/5620314/3524601 v23959/5620413/3526401 v23992/5620413/3526401 v24020/5620413/3526401 v24065\
    /5620413/3526401 v24020/5621304/5324601 v24065/5621304/5324601 v24101/5620314/3524601 v24120/5\
    620314/3524601;v20420/5620413/3526401 v20447/5620413/3526401 v20557/5620413/3526401 v20615/562\
    0413/3526401 v20586/5621304/5324601 v20644/5621304/5324601 v20763/5620413/3526401 v20790/56204\
    13/3526401 v23962/5620413/3526401 v23995/5620413/3526401 v24023/5620413/3526401 v24068/5620413\
    /3526401 v24043/5621304/5324601 v24088/5621304/5324601 v24104/5620413/3526401 v24123/5620413/3\
    526401;v20418/5620413/3526401 v20445/5620413/3526401 v20555/5620413/3526401 v20613/5620413/352\
    6401 v20569/5621304/5324601 v20627/5621304/5324601 v20761/5620413/3526401 v20788/5620413/35264\
    01 v23960/5620413/3526401 v23993/5620413/3526401 v24021/5620413/3526401 v24066/5620413/352640\
    1 v24028/5621304/5324601 v24073/5621304/5324601 v24102/5620413/3526401 v24121/5620413/3526401;\
    v27308/5410632/3265104 v27346/4510623/3256014 v27345/5410632/3265104 v27381/5410632/3265104 v2\
    9356/5630412/3562401 v29434/5630412/3562401 v29512/5630412/3562401 v29603/5630412/3562401 v293\
    54/6530421/3652410 v29510/6530421/3652410 v29432/6530421/3652410 v29601/6530421/3652410 v31904\
    /6530421/3652410 v31949/5630412/3562401 v31946/6530421/3652410 v32007/6530421/3652410"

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

end EN.Certificate.ReplayGluingRows.Block040

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block040



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v20435 v20462 v20596 v20654 v20596 v20654 v20778 v20805 v23980 v24013 \
    v24050 v24095 v24050 v24095 v24112 v24131;v20426 v20453 v20590 v20648 v20572 v20630 v20771 v20\
    798 v23969 v24002 v24044 v24089 v24030 v24075 v24105 v24124;v27331 v27372 v27371 v27393 v2941\
    1 v29489 v29567 v29658 v29406 v29562 v29484 v29653 v31927 v31988 v31982 v32030"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v20435/5620413/3526401 v20462/5620413/3526401 v20596/5620413/3526401 v\
    20654/5620413/3526401 v20596/5621304/5324601 v20654/5621304/5324601 v20778/5620314/3524601 v20\
    805/5620314/3524601 v23980/5620413/3526401 v24013/5620413/3526401 v24050/5620413/3526401 v2409\
    5/5620413/3526401 v24050/5621304/5324601 v24095/5621304/5324601 v24112/5620314/3524601 v24131/\
    5620314/3524601;v20426/5621304/5324601 v20453/5621304/5324601 v20590/5620413/3526401 v20648/56\
    20413/3526401 v20572/5621304/5324601 v20630/5621304/5324601 v20771/5621403/5326401 v20798/5621\
    403/5326401 v23969/5621304/5324601 v24002/5621304/5324601 v24044/5630412/3562401 v24089/563041\
    2/3562401 v24030/5621304/5324601 v24075/5621304/5324601 v24105/5631402/5362401 v24124/5631402/\
    5362401;v27331/5410632/3265104 v27372/4510623/3256014 v27371/5410632/3265104 v27393/5410632/32\
    65104 v29411/5630412/3562401 v29489/5630412/3562401 v29567/5630412/3562401 v29658/5630412/3562\
    401 v29406/6530421/3652410 v29562/6530421/3652410 v29484/6530421/3652410 v29653/6530421/365241\
    0 v31927/6530421/3652410 v31988/5630412/3562401 v31982/6530421/3652410 v32030/6530421/3652410"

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

end EN.Certificate.ReplayGluingRows.Block040

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block040



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v20424 v20451 v20570 v20628 v20570 v20628 v20768 v20795 v23967 v2400\
    0 v24028 v24073 v24028 v24073 v24102 v24121;v27322 v27360 v27357 v27386 v29366 v29444 v29522 v\
    29613 v29364 v29520 v29442 v29611 v31904 v31949 v31946 v32007"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v20424/5620413/3526401 v20451/5620413/3526401 v20570/5620413/3526401 \
    v20628/5620413/3526401 v20570/5621304/5324601 v20628/5621304/5324601 v20768/5620314/3524601 v2\
    0795/5620314/3524601 v23967/5620413/3526401 v24000/5620413/3526401 v24028/5630412/3562401 v240\
    73/5630412/3562401 v24028/5631204/5342601 v24073/5631204/5342601 v24102/5640213/3546201 v24121\
    /5640213/3546201;v27322/5410632/3265104 v27360/4620513/3526041 v27357/6420531/3625140 v27386/6\
    530421/3652410 v29366/5630412/3562401 v29444/5630412/3562401 v29522/5630412/3562401 v29613/563\
    0412/3562401 v29364/6530421/3652410 v29520/6530421/3652410 v29442/6530421/3652410 v29611/65304\
    21/3652410 v31904/6540321/3654210 v31949/5640312/3564201 v31946/6540321/3654210 v32007/6540321\
    /3654210"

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

end EN.Certificate.ReplayGluingRows.Block040

end
