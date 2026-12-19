/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block009Matrix

/-! Check gluing witnesses and assemble the verified table for block 011. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Targets -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block011.Rows000From000


end EN.Certificate.ReplayGluingRows.Block011.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block011.Rows008From000


end EN.Certificate.ReplayGluingRows.Block011.Rows008From000
end
end

/- ENReplay.Batches.GluingBlock011.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block011.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00062 v00106;v00066 v00110;v00157 v00324 v00358 v00570;v00062 v00106;v00062 v00106;v00063 v00\
    107;v00210 v00379 v00509 v00641;v00262 v00429 v00515 v00660;v00358 v00570 v00630 v00713;v0044\
    2 v00670 v00670 v00719"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v00062/012/012 v00106/012/012;v00066/012/012 v00110/012/012;v00157/0123/0123 v00324/0123/0123 \
    v00358/0132/0132 v00570/0123/0123;v00062/012/012 v00106/012/012;v00062/012/012 v00106/012/012;\
    v00063/012/012 v00107/012/012;v00210/0312/0231 v00379/1203/2013 v00509/0231/0312 v00641/2013/1\
    203;v00262/1203/2013 v00429/2103/2103 v00515/3102/2130 v00660/3102/2130;v00358/0312/0231 v0057\
    0/0213/0213 v00630/0231/0312 v00713/0123/0123;v00442/0312/0231 v00670/1302/2031 v00670/1320/30\
    21 v00719/3210/3210"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true

theorem Row000From000Tail : ∀ j : Fin 10, Row000From000Claim j := by
  decide +kernel

theorem Row000From000Check : ∀ j : Fin 10, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 10) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v00068 v00112;v00160 v00327 v00362 v00574;v00066 v00110;v00066 v00110;v00067 v00111;v00214 v0\
    0382 v00512 v00643;v00265 v00431 v00516 v00661;v00362 v00574 v00633 v00716;v00445 v00673 v0067\
    3 v00720"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v00068/012/012 v00112/012/012;v00160/0123/0123 v00327/0123/0123 v00362/0132/0132 v00574/\
      0123/0123;v00066/012/012 v00110/012/012;v00066/012/012 v00110/012/012;v00067/012/012 v00\
      111/012/012;v00214/0312/0231 v00382/1203/2013 v00512/0231/0312 v00643/2013/1203;v00265/1\
      203/2013 v00431/2103/2103 v00516/3102/2130 v00661/3102/2130;v00362/0312/0231 v00574/0213\
      /0213 v00633/0231/0312 v00716/0123/0123;v00445/0312/0231 v00673/1302/2031 v00673/1320/30\
      21 v00720/3210/3210"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Tail : ∀ j : Fin 9, Row001From000Claim (indexAfter (n := 10) 1 j) := by
  decide +kernel

theorem Row001From000Check : ∀ j : Fin 10, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 10) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block011.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block011.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00748 v00903 v00924 v01482 v00924 v01482 v02448 v02818 v00968 v02460 v01577 v02860 v01577 v\
    02860 v02957 v03560;v00157 v00324 v00358 v00570;v00157 v00324 v00358 v00570;v00159 v00326 v003\
    61 v00573;v00785 v01140 v01308 v02064 v01161 v01513 v02585 v02875 v01329 v02606 v01725 v03125 \
    v02085 v02896 v03146 v03575;v00859 v01237 v01371 v02148 v01270 v01650 v02673 v02972 v01408 v02\
    689 v01749 v03174 v02201 v02993 v03190 v03591;v00924 v01482 v01556 v02307 v01498 v01774 v0283\
    9 v03306 v01577 v02860 v01806 v03371 v02323 v03322 v03392 v03685;v00984 v01619 v01619 v02360 v\
    01656 v01830 v02978 v03420 v01656 v02978 v01830 v03420 v02387 v03436 v03436 v03695"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v00748/01324/01324 v00903/01324/01324 v00924/01432/01432 v01482/01423/01342 v00924/03214/032\
    14 v01482/02314/03124 v02448/01324/01324 v02818/02413/03142 v00968/03142/02413 v02460/01243/01\
    243 v01577/02341/04123 v02860/01342/01423 v01577/04123/02341 v02860/04213/03241 v02957/03142/0\
    2413 v03560/01234/01234;v00157/0132/0132 v00324/0132/0132 v00358/0321/0321 v00570/0231/0312;v0\
    0157/0132/0132 v00324/0132/0132 v00358/0321/0321 v00570/0231/0312;v00159/0132/0132 v00326/0132\
    /0132 v00361/0321/0321 v00573/0231/0312;v00785/03412/03412 v01140/02413/03142 v01308/02431/041\
    32 v02064/01423/01342 v01161/04213/03241 v01513/12304/30124 v02585/03412/03412 v02875/12403/30\
    142 v01329/04321/04321 v02606/04312/03421 v01725/02431/04132 v03125/02431/04132 v02085/04213/0\
    3241 v02896/14203/30241 v03146/04321/04321 v03575/13402/30412;v00859/03412/03412 v01237/02413/\
    03142 v01371/02431/04132 v02148/01423/01342 v01270/13204/30214 v01650/12304/30124 v02673/12403\
    /30142 v02972/12403/30142 v01408/04321/04321 v02689/14203/30241 v01749/13420/40312 v03174/1342\
    0/40312 v02201/04213/03241 v02993/14203/30241 v03190/14320/40321 v03591/23401/34012;v00924/034\
    12/03412 v01482/02413/03142 v01556/02431/04132 v02307/01423/01342 v01498/04213/03241 v01774/02\
    314/03124 v02839/03412/03412 v03306/02413/03142 v01577/04321/04321 v02860/04312/03421 v01806/0\
    2431/04132 v03371/02431/04132 v02323/04213/03241 v03322/04213/03241 v03392/04321/04321 v03685/\
    03412/03412;v00984/03412/03412 v01619/02413/03142 v01619/02431/04132 v02360/01423/01342 v01656\
    /04312/03421 v01830/13402/30412 v02978/03412/03412 v03420/13402/30412 v01656/04321/04321 v0297\
    8/03421/04312 v01830/13420/40312 v03420/13420/40312 v02387/04321/04321 v03436/14302/30421 v034\
    36/14320/40321 v03695/23410/43012"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Tail : ∀ j : Fin 8, Row002From000Claim (indexAfter (n := 10) 2 j) := by
  decide +kernel

theorem Row002From000Check : ∀ j : Fin 10, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 10) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v00062 v00106;v00062 v00106;v00063 v00107;v00210 v00379 v00509 v00641;v00262 v00429 v00515 \
    v00660;v00358 v00570 v00630 v00713;v00442 v00670 v00670 v00719"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v00062/012/012 v00106/012/012;v00062/012/012 v00106/012/012;v00063/012/012 v00107/012/012;v\
    00210/0312/0231 v00379/1203/2013 v00509/0231/0312 v00641/2013/1203;v00262/1203/2013 v00429/210\
    3/2103 v00515/3102/2130 v00660/3102/2130;v00358/0312/0231 v00570/0213/0213 v00630/0231/0312 v0\
    0713/0123/0123;v00442/0312/0231 v00670/1302/2031 v00670/1320/3021 v00719/3210/3210"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Tail : ∀ j : Fin 7, Row003From000Claim (indexAfter (n := 10) 3 j) := by
  decide +kernel

theorem Row003From000Check : ∀ j : Fin 10, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 10) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block011.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block011.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00062 v00106;v00063 v00107;v00210 v00379 v00509 v00641;v00262 v00429 v00515 v00660;v0035\
    8 v00570 v00630 v00713;v00442 v00670 v00670 v00719"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v00062/012/012 v00106/012/012;v00063/012/012 v00107/012/012;v00210/0312/0231 v00379/1203/2\
    013 v00509/0231/0312 v00641/2013/1203;v00262/1203/2013 v00429/2103/2103 v00515/3102/2130 v0066\
    0/3102/2130;v00358/0312/0231 v00570/0213/0213 v00630/0231/0312 v00713/0123/0123;v00442/0312/02\
    31 v00670/1302/2031 v00670/1320/3021 v00719/3210/3210"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Tail : ∀ j : Fin 6, Row004From000Claim (indexAfter (n := 10) 4 j) := by
  decide +kernel

theorem Row004From000Check : ∀ j : Fin 10, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 10) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v00065 v00109;v00211 v00381 v00510 v00649;v00264 v00434 v00520 v00666;v00359 v00572 v0063\
    1 v00715;v00443 v00671 v00671 v00722"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v00065/012/012 v00109/012/012;v00211/0312/0231 v00381/1203/2013 v00510/0321/0321 v00649/2\
    103/2103;v00264/1203/2013 v00434/2103/2103 v00520/3102/2130 v00666/3102/2130;v00359/0312/0231 \
    v00572/0213/0213 v00631/0321/0321 v00715/0213/0213;v00443/0312/0231 v00671/1302/2031 v00671/13\
    20/3021 v00722/3210/3210"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Tail : ∀ j : Fin 5, Row005From000Claim (indexAfter (n := 10) 5 j) := by
  decide +kernel

theorem Row005From000Check : ∀ j : Fin 10, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 10) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block011.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block011.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v01045 v01210 v01339 v01587 v01339 v01587 v01732 v01813 v02538 v02740 v02701 v03005 v027\
    01 v03005 v03236 v03482;v01061 v01226 v01360 v01608 v01397 v01645 v01743 v01824 v02544 v02677 \
    v02667 v02963 v02756 v02981 v03178 v03424;v01878 v02100 v02121 v02338 v02585 v02875 v03156 v03\
    402 v02661 v03206 v03048 v03452 v03146 v03575 v03626 v03735;v01895 v02142 v02142 v02355 v0269\
    5 v02967 v03168 v03414 v02695 v03168 v02967 v03414 v03261 v03587 v03587 v03691"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v01045/20413/13042 v01210/20413/13042 v01339/20413/13042 v01587/20413/13042 v01339/21304\
    /31024 v01587/21304/31024 v01732/20314/13024 v01813/20314/13024 v02538/04132/02431 v02740/4031\
    2/13420 v02701/30421/14302 v03005/30421/14302 v02701/32104/32104 v03005/32104/32104 v03236/402\
    13/13240 v03482/40213/13240;v01061/20413/13042 v01226/20413/13042 v01360/20413/13042 v01608/20\
    413/13042 v01397/21304/31024 v01645/21304/31024 v01743/31402/31402 v01824/31402/31402 v02544/3\
    0421/14302 v02677/41203/31240 v02667/30421/14302 v02963/30421/14302 v02756/32104/32104 v02981/\
    41203/31240 v03178/41302/31420 v03424/41302/31420;v01878/10423/10342 v02100/10423/10342 v02121\
    /10432/10432 v02338/10423/10342 v02585/03214/03214 v02875/12304/30124 v03156/20413/13042 v0340\
    2/20413/13042 v02661/03241/04213 v03206/20431/14032 v03048/12340/40123 v03452/20431/14032 v031\
    46/04123/02341 v03575/13204/30214 v03626/13240/40213 v03735/30412/13402;v01895/10423/10342 v02\
    142/10423/10342 v02142/10432/10432 v02355/10423/10342 v02695/03214/03214 v02967/21403/31042 v0\
    3168/31402/31402 v03414/31402/31402 v02695/03241/04213 v03168/31420/41302 v02967/21430/41032 v\
    03414/31420/41302 v03261/04123/02341 v03587/32401/34102 v03587/32410/43102 v03691/32410/43102"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Tail : ∀ j : Fin 4, Row006From000Claim (indexAfter (n := 10) 6 j) := by
  decide +kernel

theorem Row006From000Check : ∀ j : Fin 10, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 10) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v01100 v01265 v01393 v01641 v01393 v01641 v01740 v01821 v02541 v02664 v02684 v02960 v02\
    684 v02960 v03165 v03411;v01931 v02174 v02195 v02381 v02618 v02917 v03185 v03431 v02771 v0325\
    1 v03083 v03497 v03196 v03596 v03634 v03748;v01948 v02190 v02190 v02377 v02765 v02988 v03181 v\
    03427 v02765 v03181 v02988 v03427 v03256 v03584 v03584 v03688"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v01100/20413/13042 v01265/20413/13042 v01393/30412/13402 v01641/30412/13402 v01393/3120\
    4/31204 v01641/31204/31204 v01740/40213/13240 v01821/40213/13240 v02541/41203/31240 v02664/403\
    12/13420 v02684/21430/41032 v02960/40312/13420 v02684/23014/23014 v02960/41203/31240 v03165/40\
    213/13240 v03411/40213/13240;v01931/10423/10342 v02174/20413/13042 v02195/10432/10432 v02381/2\
    0413/13042 v02618/12304/30124 v02917/12304/30124 v03185/21403/31042 v03431/21403/31042 v02771/\
    03241/04213 v03251/30421/14302 v03083/21430/41032 v03497/30421/14302 v03196/04123/02341 v03596\
    /13204/30214 v03634/41320/41320 v03748/40312/13420;v01948/10423/10342 v02190/20413/13042 v0219\
    0/20431/14032 v02377/30421/14302 v02765/12304/30124 v02988/21403/31042 v03181/31402/31402 v034\
    27/31402/31402 v02765/12340/40123 v03181/31420/41302 v02988/21430/41032 v03427/31420/41302 v03\
    256/14023/20341 v03584/42301/34120 v03584/42310/43120 v03688/42310/43120"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Tail : ∀ j : Fin 3, Row007From000Claim (indexAfter (n := 10) 7 j) := by
  decide +kernel

theorem Row007From000Check : ∀ j : Fin 10, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 10) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block011.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block011.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v02448 v02818 v02839 v03306 v02839 v03306 v03547 v03664 v02957 v03560 v03392 v03685 v0\
    3392 v03685 v03729 v03778;v02492 v02923 v02923 v03333 v02999 v03442 v03602 v03700 v02999 v0360\
    2 v03442 v03700 v03507 v03757 v03757 v03784"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v02448/02314/03124 v02818/01423/01342 v02839/01432/01432 v03306/01423/01342 v02839/032\
    14/03214 v03306/02314/03124 v03547/01324/01324 v03664/01324/01324 v02957/04132/02431 v03560/03\
    214/03214 v03392/02341/04123 v03685/01432/01432 v03392/04123/02341 v03685/03214/03214 v03729/0\
    3142/02413 v03778/01324/01324;v02492/01423/01342 v02923/01423/01342 v02923/01432/01432 v03333/\
    10423/10342 v02999/03214/03214 v03442/02314/03124 v03602/01423/01342 v03700/10423/10342 v02999\
    /03241/04213 v03602/01432/01432 v03442/02341/04123 v03700/10432/10432 v03507/04123/02341 v0375\
    7/14203/30241 v03757/14230/40231 v03784/32401/34102"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Tail : ∀ j : Fin 2, Row008From000Claim (indexAfter (n := 10) 8 j) := by
  decide +kernel

theorem Row008From000Check : ∀ j : Fin 10, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 10) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v02512 v03088 v03088 v03502 v03088 v03502 v03640 v03752 v03088 v03640 v03502 v03752 v\
    03502 v03752 v03752 v03781"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v02512/02314/03124 v03088/01423/01342 v03088/01432/01432 v03502/10423/10342 v03088/04\
    123/02341 v03502/12304/30124 v03640/01324/01324 v03752/21403/31042 v03088/04132/02431 v03640/0\
    3124/02314 v03502/12340/40123 v03752/21430/41032 v03502/14023/20341 v03752/24103/32041 v03752/\
    24130/42031 v03781/41032/21430"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 10) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Tail : ∀ j : Fin 1, Row009From000Claim (indexAfter (n := 10) 9 j) := by
  decide +kernel

theorem Row009From000Check : ∀ j : Fin 10, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 10) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block011.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block011 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block011



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block011.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block011.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block011.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block011.Rows008From000.Row009From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block011.Rows008From000.Row009From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block011.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block011.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block011.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block011.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block011
end
end
