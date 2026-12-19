/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block033Matrix

/-! Check a tranche of the gluing rows for certificate block 38. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block038



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v20665 v23923 v29925 v33854 v29925 v33854 v37568 v37599 v35456 v40363 v40\
    407 v40462 v40407 v40462 v40654 v40691;v21177 v31527 v33550 v39302 v33535 v39295 v41574 v4162\
    3 v36146 v42078 v42117 v42200 v42099 v42183 v42485 v42542;v21175 v31525 v33554 v39307 v33532 v\
    39292 v41580 v41629 v36144 v42076 v42122 v42206 v42093 v42174 v42492 v42549;v21176 v31526 v335\
    53 v39308 v33534 v39294 v41585 v41634 v36143 v42086 v42119 v42218 v42095 v42216 v42500 v42557;\
    v21169 v31518 v33540 v39281 v33519 v39269 v41566 v41615 v36142 v42069 v42108 v42193 v42090 v42\
    164 v42476 v42533;v21174 v31524 v33531 v39291 v33531 v39291 v41584 v41633 v36141 v42085 v4209\
    2 v42215 v42092 v42215 v42499 v42556"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v20665/1203546/2013546 v23923/1402536/2035146 v29925/1302645/2031564 v338\
    54/1402635/2035164 v29925/1304526/2051346 v33854/1403526/2053146 v37568/3621504/5320641 v37599\
    /3621504/5320641 v35456/1205364/2014635 v40363/5640213/3546201 v40407/5640312/3564201 v40462/5\
    640312/3564201 v40407/5641203/5346201 v40462/5641203/5346201 v40654/5641302/5364201 v40691/564\
    1302/5364201;v21177/2104536/2105346 v31527/2104536/2105346 v33550/1203654/2013654 v39302/13026\
    45/2031564 v33535/2105436/2105436 v39295/3104526/2150346 v41574/5641302/5364201 v41623/5641302\
    /5364201 v36146/2106354/2104653 v42078/5641302/5364201 v42117/1304652/2061354 v42200/5640312/3\
    564201 v42099/3105246/2140536 v42183/6541203/5346210 v42485/5641302/5364201 v42542/5641302/536\
    4201;v21175/2104536/2105346 v31525/2104536/2105346 v33554/1203654/2013654 v39307/1302645/20315\
    64 v33532/2105436/2105436 v39292/3104526/2150346 v41580/5641302/5364201 v41629/5641302/536420\
    1 v36144/2106354/2104653 v42076/6541203/5346210 v42122/1304652/2061354 v42206/5640312/3564201 \
    v42093/3105246/2140536 v42174/6541203/5346210 v42492/5641302/5364201 v42549/5641302/5364201;v2\
    1176/2103546/2103546 v31526/2103546/2103546 v33553/1203654/2013654 v39308/1302645/2031564 v335\
    34/2105436/2105436 v39294/3104526/2150346 v41585/6540213/3546210 v41634/6540213/3546210 v36143\
    /2105364/2104635 v42086/6540213/3546210 v42119/1304652/2061354 v42218/5640312/3564201 v42095/3\
    105246/2140536 v42216/6541203/5346210 v42500/6540213/3546210 v42557/6540213/3546210;v21169/210\
    4536/2105346 v31518/2104536/2105346 v33540/1203654/2013654 v39281/1302645/2031564 v33519/21054\
    36/2105436 v39269/3104526/2150346 v41566/5641302/5364201 v41615/5641302/5364201 v36142/2106354\
    /2104653 v42069/6541203/5346210 v42108/1304652/2061354 v42193/5640312/3564201 v42090/3105246/2\
    140536 v42164/6541203/5346210 v42476/5641302/5364201 v42533/5641302/5364201;v21174/1203645/201\
    3564 v31524/1203645/2013564 v33531/1203654/2013654 v39291/1302645/2031564 v33531/2105436/21054\
    36 v39291/3104526/2150346 v41584/5641302/5364201 v41633/5641302/5364201 v36141/1205463/201643\
    5 v42085/6540213/3546210 v42092/1304652/2061354 v42215/5640312/3564201 v42092/3105246/2140536 \
    v42215/6541203/5346210 v42499/5641302/5364201 v42556/5641302/5364201"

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

end EN.Certificate.ReplayGluingRows.Block038

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block038



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v20670 v23931 v29938 v33873 v29938 v33873 v37564 v37595 v35471 v40356 v4\
    0386 v40441 v40386 v40441 v40646 v40683;v20663 v23921 v29921 v33850 v29914 v33842 v37552 v3758\
    3 v35468 v40351 v40385 v40440 v40378 v40433 v40639 v40676;v20668 v23927 v29928 v33858 v29935 v\
    33866 v37566 v37597 v35461 v40358 v40388 v40443 v40401 v40456 v40649 v40686;v20663 v23921 v299\
    21 v33850 v29914 v33842 v37552 v37583 v35468 v40351 v40385 v40440 v40378 v40433 v40639 v40676;\
    v20668 v23927 v29928 v33858 v29935 v33866 v37566 v37597 v35461 v40358 v40388 v40443 v40401 v40\
    456 v40649 v40686"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v20670/2013546/1203546 v23931/4012536/1235046 v29938/3012645/1230564 v33\
    873/4012635/1235064 v29938/3014526/1250346 v33873/4013526/1253046 v37564/6231504/5312640 v3759\
    5/6231504/5312640 v35471/2015364/1204635 v40356/6450213/3546120 v40386/6450312/3564120 v40441/\
    6450312/3564120 v40386/6451203/5346120 v40441/6451203/5346120 v40646/6451302/5364120 v40683/64\
    51302/5364120;v20663/2014536/1205346 v23921/4013526/1253046 v29921/3012645/1230564 v33850/4012\
    635/1235064 v29914/3014526/1250346 v33842/4013526/1253046 v37552/6231504/5312640 v37583/623150\
    4/5312640 v35468/2016354/1204653 v40351/6451203/5346120 v40385/6450312/3564120 v40440/6450312/\
    3564120 v40378/6451203/5346120 v40433/6451203/5346120 v40639/6451302/5364120 v40676/6451302/53\
    64120;v20668/2013645/1203564 v23927/4012635/1235064 v29928/3012645/1230564 v33858/4012635/1235\
    064 v29935/3014526/1250346 v33866/4013526/1253046 v37566/6230415/3512460 v37597/6230415/351246\
    0 v35461/2015463/1206435 v40358/6450312/3564120 v40388/6450312/3564120 v40443/6450312/3564120 \
    v40401/6451203/5346120 v40456/6451203/5346120 v40649/6450213/3546120 v40686/6450213/3546120;v2\
    0663/2104536/2105346 v23921/4103526/2153046 v29921/3102645/2130564 v33850/4102635/2135064 v299\
    14/3104526/2150346 v33842/4103526/2153046 v37552/6321504/5321640 v37583/6321504/5321640 v35468\
    /2106354/2104653 v40351/6541203/5346210 v40385/6540312/3564210 v40440/6540312/3564210 v40378/6\
    541203/5346210 v40433/6541203/5346210 v40639/6541302/5364210 v40676/6541302/5364210;v20668/210\
    3645/2103564 v23927/4102635/2135064 v29928/3102645/2130564 v33858/4102635/2135064 v29935/31045\
    26/2150346 v33866/4103526/2153046 v37566/6320415/3521460 v37597/6320415/3521460 v35461/2105463\
    /2106435 v40358/6540312/3564210 v40388/6540312/3564210 v40443/6540312/3564210 v40401/6541203/5\
    346210 v40456/6541203/5346210 v40649/6540213/3546210 v40686/6540213/3546210"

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

end EN.Certificate.ReplayGluingRows.Block038

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block038



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v20657 v23914 v29905 v33832 v29905 v33832 v37549 v37580 v35464 v40349 v\
    40376 v40431 v40376 v40431 v40637 v40674;v20658 v23915 v29906 v33833 v29917 v33845 v37554 v375\
    85 v35457 v40353 v40380 v40435 v40396 v40451 v40643 v40680;v20660 v23917 v29909 v33836 v29909 \
    v33836 v37550 v37581 v35466 v40350 v40377 v40432 v40377 v40432 v40638 v40675;v20661 v23918 v29\
    910 v33837 v29920 v33848 v37556 v37587 v35460 v40354 v40381 v40436 v40397 v40452 v40644 v40681"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v20657/2013546/1203546 v23914/4012536/1235046 v29905/3012645/1230564 v3\
    3832/4012635/1235064 v29905/3014526/1250346 v33832/4013526/1253046 v37549/6231504/5312640 v375\
    80/6231504/5312640 v35464/2015364/1204635 v40349/6450213/3546120 v40376/6450312/3564120 v40431\
    /6450312/3564120 v40376/6451203/5346120 v40431/6451203/5346120 v40637/6451302/5364120 v40674/6\
    451302/5364120;v20658/2013645/1203564 v23915/4012635/1235064 v29906/3012645/1230564 v33833/401\
    2635/1235064 v29917/3014526/1250346 v33845/4013526/1253046 v37554/6230415/3512460 v37585/62304\
    15/3512460 v35457/2015463/1206435 v40353/6450312/3564120 v40380/6450312/3564120 v40435/6450312\
    /3564120 v40396/6451203/5346120 v40451/6451203/5346120 v40643/6450213/3546120 v40680/6450213/3\
    546120;v20660/2013546/1203546 v23917/4012536/1235046 v29909/3012645/1230564 v33836/4012635/123\
    5064 v29909/3104526/2150346 v33836/4103526/2153046 v37550/6321504/5321640 v37581/6321504/53216\
    40 v35466/2015364/1204635 v40350/6450213/3546120 v40377/6450312/3564120 v40432/6450312/356412\
    0 v40377/6541203/5346210 v40432/6541203/5346210 v40638/6541302/5364210 v40675/6541302/5364210;\
    v20661/2013645/1203564 v23918/4012635/1235064 v29910/3012645/1230564 v33837/4012635/1235064 v2\
    9920/3014526/1250346 v33848/4013526/1253046 v37556/6230415/3512460 v37587/6230415/3512460 v354\
    60/2105463/2106435 v40354/6450312/3564120 v40381/6450312/3564120 v40436/6450312/3564120 v40397\
    /6451203/5346120 v40452/6451203/5346120 v40644/6450213/3546120 v40681/6450213/3546120"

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

end EN.Certificate.ReplayGluingRows.Block038

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block038



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v20665 v23923 v29925 v33854 v29925 v33854 v37568 v37599 v35456 v40363 \
    v40407 v40462 v40407 v40462 v40654 v40691;v20661 v23918 v29920 v33848 v29910 v33837 v37556 v37\
    587 v35460 v40354 v40397 v40452 v40381 v40436 v40644 v40681;v20667 v23925 v29927 v33856 v2992\
    7 v33856 v37570 v37601 v35459 v40364 v40408 v40463 v40408 v40463 v40655 v40692"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v20665/2013546/1203546 v23923/4012536/1235046 v29925/3012645/1230564 v\
    33854/4012635/1235064 v29925/3014526/1250346 v33854/4013526/1253046 v37568/6231504/5312640 v37\
    599/6231504/5312640 v35456/2015364/1204635 v40363/6450213/3546120 v40407/6450312/3564120 v4046\
    2/6450312/3564120 v40407/6451203/5346120 v40462/6451203/5346120 v40654/6451302/5364120 v40691/\
    6451302/5364120;v20661/2104536/2105346 v23918/4103526/2153046 v29920/3102645/2130564 v33848/41\
    02635/2135064 v29910/3104526/2150346 v33837/4103526/2153046 v37556/6321504/5321640 v37587/6321\
    504/5321640 v35460/2016354/1204653 v40354/6541203/5346210 v40397/6540312/3564210 v40452/654031\
    2/3564210 v40381/6541203/5346210 v40436/6541203/5346210 v40644/6541302/5364210 v40681/6541302/\
    5364210;v20667/2013546/1203546 v23925/4012536/1235046 v29927/3102645/2130564 v33856/4102635/21\
    35064 v29927/3014526/1250346 v33856/4013526/1253046 v37570/6321504/5321640 v37601/6321504/5321\
    640 v35459/2015364/1204635 v40364/6450213/3546120 v40408/6540312/3564210 v40463/6540312/356421\
    0 v40408/6451203/5346120 v40463/6451203/5346120 v40655/6541302/5364210 v40692/6541302/5364210"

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

end EN.Certificate.ReplayGluingRows.Block038

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block038



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v20657 v23914 v29905 v33832 v29905 v33832 v37549 v37580 v35464 v4034\
    9 v40376 v40431 v40376 v40431 v40637 v40674;v20658 v23915 v29906 v33833 v29917 v33845 v37554 v\
    37585 v35457 v40353 v40380 v40435 v40396 v40451 v40643 v40680"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v20657/2103546/2103546 v23914/4102536/2135046 v29905/3102645/2130564 \
    v33832/4102635/2135064 v29905/3104526/2150346 v33832/4103526/2153046 v37549/6321504/5321640 v3\
    7580/6321504/5321640 v35464/2105364/2104635 v40349/6540213/3546210 v40376/6540312/3564210 v404\
    31/6540312/3564210 v40376/6541203/5346210 v40431/6541203/5346210 v40637/6541302/5364210 v40674\
    /6541302/5364210;v20658/2103645/2103564 v23915/4102635/2135064 v29906/3102645/2130564 v33833/4\
    102635/2135064 v29917/3104526/2150346 v33845/4103526/2153046 v37554/6320415/3521460 v37585/632\
    0415/3521460 v35457/2105463/2106435 v40353/6540312/3564210 v40380/6540312/3564210 v40435/65403\
    12/3564210 v40396/6541203/5346210 v40451/6541203/5346210 v40643/6540213/3546210 v40680/6540213\
    /3546210"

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

end EN.Certificate.ReplayGluingRows.Block038

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block038



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v20665 v23923 v29925 v33854 v29925 v33854 v37568 v37599 v35456 v4036\
    3 v40407 v40462 v40407 v40462 v40654 v40691"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v20665/2103546/2103546 v23923/4102536/2135046 v29925/3102645/213056\
    4 v33854/4102635/2135064 v29925/3104526/2150346 v33854/4103526/2153046 v37568/6321504/5321640 \
    v37599/6321504/5321640 v35456/2105364/2104635 v40363/6540213/3546210 v40407/6540312/3564210 v4\
    0462/6540312/3564210 v40407/6541203/5346210 v40462/6541203/5346210 v40654/6541302/5364210 v406\
    91/6541302/5364210"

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

end EN.Certificate.ReplayGluingRows.Block038

end
