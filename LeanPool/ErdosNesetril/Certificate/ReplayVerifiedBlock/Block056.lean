/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P022
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block055Matrix

/-! Check gluing witnesses and assemble the verified table for block 056. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock056.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows024From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v18201 v18613 v19018 v19506 v19018 v19506 v20807 v20932 v25621 v25839 \
    v25983 v26719 v25983 v26719 v30303 v30749;v18203 v18616 v19031 v19521 v19021 v19510 v20811 v20\
    937 v25623 v25843 v25998 v26735 v25988 v26724 v30307 v30754;v18204 v18617 v19030 v19520 v1902\
    2 v19511 v20810 v20936 v25627 v25842 v25994 v26734 v25989 v26723 v30306 v30753;v18226 v18644 v\
    19116 v19625 v19064 v19562 v20832 v20963 v25671 v25877 v26181 v26861 v26030 v26786 v30334 v307\
    87;v18217 v18634 v19100 v19607 v19054 v19551 v20824 v20954 v25669 v25866 v26172 v26841 v26028 \
    v26774 v30325 v30777;v18225 v18643 v19108 v19616 v19063 v19561 v20831 v20962 v25670 v25876 v26\
    163 v26851 v26029 v26785 v30333 v30786;v18227 v18646 v19121 v19631 v19066 v19565 v20835 v2096\
    7 v25674 v25880 v26187 v26867 v26034 v26790 v30337 v30791;v18228 v18647 v19120 v19630 v19067 v\
    19566 v20834 v20966 v25676 v25879 v26185 v26866 v26035 v26789 v30336 v30790;v09499 v09611 v097\
    88 v10043;v18211 v18250 v20116 v20134 v18293 v18341 v20234 v20273 v24863 v24924 v28473 v28528 \
    v24880 v24979 v28704 v28770"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v18201/m9208 v18613/m9217 v19018/m9227 v19506/m9235 v19018/m9244 v1950\
    6/m9255 v20807/m9270 v20932/m9291 v25621/m9309 v25839/m9319 v25983/m9329 v26719/m9336 v25983/m\
    9344 v26719/m9352 v30303/m9362 v30749/m9377;v18203/m9209 v18616/m9218 v19031/m9227 v19521/m923\
    5 v19021/m9244 v19510/m9255 v20811/m9272 v20937/m9293 v25623/m9309 v25843/m9320 v25998/m9329 v\
    26735/m9336 v25988/m9344 v26724/m9352 v30307/m9364 v30754/m9379;v18204/m9209 v18617/m9218 v190\
    30/m9227 v19520/m9235 v19022/m9244 v19511/m9255 v20810/m9272 v20936/m9293 v25627/m9309 v25842/\
    m9320 v25994/m9329 v26734/m9336 v25989/m9344 v26723/m9352 v30306/m9364 v30753/m9379;v18226/m92\
    11 v18644/m9221 v19116/m9229 v19625/m9237 v19064/m9247 v19562/m9258 v20832/m9278 v20963/m9299 \
    v25671/m9425 v25877/m9322 v26181/m9331 v26861/m9339 v26030/m9346 v26786/m9354 v30334/m9368 v30\
    787/m9383;v18217/m9211 v18634/m9221 v19100/m9229 v19607/m9237 v19054/m9247 v19551/m9258 v20824\
    /m9278 v20954/m9299 v25669/m9312 v25866/m9322 v26172/m9331 v26841/m9339 v26028/m9346 v26774/m9\
    354 v30325/m9368 v30777/m9383;v18225/m9211 v18643/m9221 v19108/m9229 v19616/m9237 v19063/m924\
    7 v19561/m9258 v20831/m9278 v20962/m9299 v25670/m9425 v25876/m9322 v26163/m9331 v26851/m9339 v\
    26029/m9346 v26785/m9354 v30333/m9368 v30786/m9383;v18227/m9211 v18646/m9221 v19121/m9229 v196\
    31/m9237 v19066/m9247 v19565/m9258 v20835/m9278 v20967/m9299 v25674/m9425 v25880/m9322 v26187/\
    m9331 v26867/m9339 v26034/m9346 v26790/m9354 v30337/m9368 v30791/m9383;v18228/m9211 v18647/m92\
    21 v19120/m9229 v19630/m9237 v19067/m9247 v19566/m9258 v20834/m9278 v20966/m9299 v25676/m9425 \
    v25879/m9322 v26185/m9331 v26866/m9339 v26035/m9346 v26789/m9354 v30336/m9368 v30790/m9383;v09\
    499/m9387 v09611/m9191 v09788/m9393 v10043/m9203;v18211/m9213 v18250/m9223 v20116/m9231 v20134\
    /m9239 v18293/m9250 v18341/m9261 v20234/m9282 v20273/m9303 v24863/m9428 v24924/m9325 v28473/m9\
    333 v28528/m9341 v24880/m9441 v24979/m9356 v28704/m9371 v28770/m9386"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 34) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 10, Row024From000Claim (indexAfter (n := 34) 24 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row024From000Test (indexAfter (n := 34) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 34, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 34) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v18212 v18629 v19046 v19543 v19046 v19543 v20822 v20952 v25633 v2586\
    2 v26023 v26765 v26023 v26765 v30321 v30773;v18213 v18630 v19045 v19542 v19049 v19546 v20820 v\
    20950 v25635 v25859 v26014 v26764 v26025 v26761 v30318 v30770;v18240 v18661 v19124 v19635 v190\
    82 v19583 v20843 v20976 v25685 v25897 v26190 v26873 v26047 v26809 v30346 v30801;v18222 v18640 \
    v19103 v19611 v19061 v19559 v20829 v20960 v25675 v25873 v26175 v26846 v26036 v26782 v30330 v30\
    783;v18235 v18655 v19111 v19620 v19076 v19576 v20838 v20970 v25681 v25890 v26166 v26856 v2604\
    2 v26801 v30340 v30794;v18244 v18670 v19136 v19653 v19091 v19598 v20852 v20990 v25693 v25912 v\
    26205 v26897 v26056 v26831 v30357 v30818;v18247 v18673 v19135 v19652 v19094 v19601 v20849 v209\
    87 v25689 v25908 v26203 v26896 v26059 v26827 v30353 v30814;v09502 v09591 v09798 v10029;v18215 \
    v18248 v20113 v20131 v18297 v18339 v20232 v20271 v24868 v24929 v28470 v28525 v24885 v24984 v28\
    701 v28767"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v18212/m9208 v18629/m9217 v19046/m9227 v19543/m9235 v19046/m9244 v195\
    43/m9255 v20822/m9270 v20952/m9291 v25633/m9309 v25862/m9319 v26023/m9329 v26765/m9336 v26023/\
    m9344 v26765/m9352 v30321/m9362 v30773/m9377;v18213/m9208 v18630/m9217 v19045/m9227 v19542/m92\
    35 v19049/m9244 v19546/m9255 v20820/m9273 v20950/m9294 v25635/m9308 v25859/m9320 v26014/m9329 \
    v26764/m9336 v26025/m9344 v26761/m9352 v30318/m9365 v30770/m9380;v18240/m9211 v18661/m9221 v19\
    124/m9229 v19635/m9237 v19082/m9247 v19583/m9258 v20843/m9278 v20976/m9299 v25685/m9312 v25897\
    /m9322 v26190/m9331 v26873/m9339 v26047/m9346 v26809/m9354 v30346/m9368 v30801/m9383;v18222/m9\
    211 v18640/m9221 v19103/m9229 v19611/m9237 v19061/m9247 v19559/m9258 v20829/m9278 v20960/m929\
    9 v25675/m9312 v25873/m9322 v26175/m9331 v26846/m9339 v26036/m9347 v26782/m9354 v30330/m9368 v\
    30783/m9383;v18235/m9211 v18655/m9221 v19111/m9229 v19620/m9237 v19076/m9247 v19576/m9258 v208\
    38/m9279 v20970/m9300 v25681/m9312 v25890/m9322 v26166/m9331 v26856/m9339 v26042/m9346 v26801/\
    m9354 v30340/m9369 v30794/m9384;v18244/m9211 v18670/m9221 v19136/m9229 v19653/m9237 v19091/m92\
    47 v19598/m9258 v20852/m9278 v20990/m9299 v25693/m9312 v25912/m9322 v26205/m9331 v26897/m9339 \
    v26056/m9347 v26831/m9354 v30357/m9368 v30818/m9383;v18247/m9211 v18673/m9221 v19135/m9229 v19\
    652/m9237 v19094/m9247 v19601/m9258 v20849/m9279 v20987/m9300 v25689/m9312 v25908/m9322 v26203\
    /m9331 v26896/m9339 v26059/m9347 v26827/m9354 v30353/m9369 v30814/m9384;v09502/m9388 v09591/m9\
    191 v09798/m9393 v10029/m9203;v18215/m9213 v18248/m9223 v20113/m9231 v20131/m9239 v18297/m925\
    0 v18339/m9261 v20232/m9282 v20271/m9303 v24868/m9428 v24929/m9325 v28470/m9333 v28525/m9341 v\
    24885/m9349 v24984/m9356 v28701/m9371 v28767/m9386"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 34) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 9, Row025From000Claim (indexAfter (n := 34) 25 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row025From000Test (indexAfter (n := 34) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 34, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 34) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows024From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v18215 v18632 v19048 v19545 v19048 v19545 v20819 v20949 v25640 v2585\
    8 v26015 v26760 v26015 v26760 v30317 v30769;v18241 v18662 v19125 v19636 v19081 v19582 v20842 v\
    20975 v25684 v25896 v26191 v26872 v26045 v26808 v30345 v30800;v18223 v18641 v19104 v19612 v190\
    60 v19558 v20828 v20959 v25674 v25872 v26176 v26845 v26034 v26781 v30329 v30782;v18236 v18656 \
    v19112 v19621 v19075 v19575 v20837 v20969 v25680 v25889 v26167 v26855 v26040 v26800 v30339 v30\
    793;v18245 v18671 v19139 v19656 v19090 v19597 v20851 v20989 v25692 v25911 v26209 v26893 v2605\
    4 v26830 v30356 v30817;v18248 v18674 v19138 v19655 v19093 v19600 v20848 v20986 v25688 v25907 v\
    26207 v26892 v26055 v26826 v30352 v30813;v09507 v09565 v09777 v10008;v18213 v18245 v20107 v201\
    25 v18295 v18336 v20228 v20267 v24862 v24920 v28461 v28516 v24879 v24975 v28692 v28758"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v18215/m9208 v18632/m9217 v19048/m9227 v19545/m9235 v19048/m9244 v19\
    545/m9255 v20819/m9270 v20949/m9291 v25640/m9309 v25858/m9319 v26015/m9329 v26760/m9336 v26015\
    /m9344 v26760/m9352 v30317/m9362 v30769/m9377;v18241/m9211 v18662/m9221 v19125/m9229 v19636/m9\
    237 v19081/m9247 v19582/m9258 v20842/m9278 v20975/m9299 v25684/m9425 v25896/m9322 v26191/m933\
    1 v26872/m9339 v26045/m9346 v26808/m9354 v30345/m9368 v30800/m9383;v18223/m9211 v18641/m9221 v\
    19104/m9229 v19612/m9237 v19060/m9247 v19558/m9258 v20828/m9278 v20959/m9299 v25674/m9312 v258\
    72/m9322 v26176/m9331 v26845/m9339 v26034/m9347 v26781/m9354 v30329/m9368 v30782/m9383;v18236/\
    m9211 v18656/m9221 v19112/m9229 v19621/m9237 v19075/m9247 v19575/m9258 v20837/m9279 v20969/m93\
    00 v25680/m9425 v25889/m9322 v26167/m9331 v26855/m9339 v26040/m9346 v26800/m9354 v30339/m9369 \
    v30793/m9384;v18245/m9211 v18671/m9221 v19139/m9229 v19656/m9237 v19090/m9247 v19597/m9258 v20\
    851/m9278 v20989/m9299 v25692/m9312 v25911/m9322 v26209/m9331 v26893/m9339 v26054/m9346 v26830\
    /m9354 v30356/m9368 v30817/m9383;v18248/m9211 v18674/m9221 v19138/m9229 v19655/m9237 v19093/m9\
    247 v19600/m9258 v20848/m9279 v20986/m9300 v25688/m9312 v25907/m9322 v26207/m9331 v26892/m933\
    9 v26055/m9346 v26826/m9354 v30352/m9369 v30813/m9384;v09507/m9389 v09565/m9191 v09777/m9196 v\
    10008/m9203;v18213/m9399 v18245/m9223 v20107/m9231 v20125/m9239 v18295/m9410 v18336/m9261 v202\
    28/m9282 v20267/m9303 v24862/m9315 v24920/m9325 v28461/m9333 v28516/m9341 v24879/m9442 v24975/\
    m9356 v28692/m9371 v28758/m9386"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 34) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 8, Row026From000Claim (indexAfter (n := 34) 26 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row026From000Test (indexAfter (n := 34) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 34, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 34) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v18268 v18696 v19177 v19698 v19177 v19698 v20871 v21011 v25713 v259\
    40 v26254 v26947 v26254 v26947 v30382 v30845;v18256 v18682 v19156 v19674 v19147 v19664 v20860 \
    v20998 v25699 v25924 v26239 v26920 v26220 v26909 v30369 v30830;v18263 v18690 v19164 v19683 v19\
    171 v19691 v20867 v21006 v25707 v25933 v26230 v26930 v26247 v26939 v30377 v30839;v18269 v1869\
    8 v19182 v19704 v19179 v19701 v20873 v21014 v25715 v25943 v26260 v26953 v26256 v26951 v30384 v\
    30848;v18270 v18699 v19181 v19703 v19180 v19702 v20872 v21013 v25714 v25942 v26258 v26952 v262\
    57 v26950 v30383 v30847;v09538 v09710 v10405 v10725;v18631 v18677 v20163 v20202 v18734 v18790 \
    v20501 v20549 v27300 v27334 v29134 v29200 v27334 v27373 v29410 v29488"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v18268/m9397 v18696/m9402 v19177/m9405 v19698/m9407 v19177/m9409 v1\
    9698/m9413 v20871/m9415 v21011/m9420 v25713/m9426 v25940/m9432 v26254/m9436 v26947/m9438 v2625\
    4/m9440 v26947/m9445 v30382/m9448 v30845/m9453;v18256/m9398 v18682/m9403 v19156/m9405 v19674/m\
    9407 v19147/m9409 v19664/m9413 v20860/m9417 v20998/m9422 v25699/m9427 v25924/m9433 v26239/m943\
    6 v26920/m9438 v26220/m9440 v26909/m9445 v30369/m9450 v30830/m9455;v18263/m9397 v18690/m9402 v\
    19164/m9405 v19683/m9407 v19171/m9409 v19691/m9413 v20867/m9416 v21006/m9421 v25707/m9426 v259\
    33/m9432 v26230/m9436 v26930/m9438 v26247/m9440 v26939/m9445 v30377/m9449 v30839/m9454;v18269/\
    m9398 v18698/m9403 v19182/m9405 v19704/m9407 v19179/m9409 v19701/m9413 v20873/m9417 v21014/m94\
    22 v25715/m9427 v25943/m9433 v26260/m9436 v26953/m9438 v26256/m9440 v26951/m9445 v30384/m9450 \
    v30848/m9455;v18270/m9398 v18699/m9403 v19181/m9405 v19703/m9407 v19180/m9409 v19702/m9413 v20\
    872/m9418 v21013/m9423 v25714/m9427 v25942/m9433 v26258/m9436 v26952/m9438 v26257/m9440 v26950\
    /m9445 v30383/m9451 v30847/m9456;v09538/m9390 v09710/m9391 v10405/m9394 v10725/m9396;v18631/m9\
    400 v18677/m9404 v20163/m9406 v20202/m9408 v18734/m9411 v18790/m9414 v20501/m9419 v20549/m942\
    4 v27300/m9430 v27334/m9434 v29134/m9437 v29200/m9439 v27334/m9443 v27373/m9447 v29410/m9452 v\
    29488/m9457"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 34) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 7, Row027From000Claim (indexAfter (n := 34) 27 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row027From000Test (indexAfter (n := 34) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 34, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 34) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows024From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v18253 v18679 v19144 v19661 v19144 v19661 v20858 v20996 v25696 v25\
    921 v26218 v26906 v26218 v26906 v30367 v30828;v18254 v18680 v19145 v19662 v19155 v19673 v2085\
    9 v20997 v25697 v25922 v26217 v26907 v26238 v26919 v30368 v30829;v18259 v18686 v19152 v19670 v\
    19158 v19677 v20864 v21003 v25703 v25929 v26226 v26915 v26241 v26924 v30373 v30835;v18260 v186\
    87 v19151 v19669 v19159 v19678 v20863 v21002 v25702 v25928 v26224 v26914 v26242 v26923 v30372 \
    v30834;v09517 v09642 v10372 v10655;v18626 v18667 v20140 v20179 v18729 v18780 v20490 v20538 v27\
    298 v27327 v29114 v29180 v27333 v27369 v29390 v29468"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v18253/m9397 v18679/m9402 v19144/m9405 v19661/m9407 v19144/m9409 v\
    19661/m9413 v20858/m9415 v20996/m9420 v25696/m9426 v25921/m9432 v26218/m9436 v26906/m9438 v262\
    18/m9440 v26906/m9445 v30367/m9448 v30828/m9453;v18254/m9397 v18680/m9402 v19145/m9405 v19662/\
    m9407 v19155/m9409 v19673/m9413 v20859/m9416 v20997/m9421 v25697/m9426 v25922/m9432 v26217/m94\
    36 v26907/m9438 v26238/m9440 v26919/m9445 v30368/m9449 v30829/m9454;v18259/m9397 v18686/m9402 \
    v19152/m9405 v19670/m9407 v19158/m9409 v19677/m9413 v20864/m9415 v21003/m9420 v25703/m9426 v25\
    929/m9432 v26226/m9436 v26915/m9438 v26241/m9440 v26924/m9445 v30373/m9448 v30835/m9453;v18260\
    /m9397 v18687/m9402 v19151/m9405 v19669/m9407 v19159/m9409 v19678/m9413 v20863/m9416 v21002/m9\
    421 v25702/m9426 v25928/m9432 v26224/m9436 v26914/m9438 v26242/m9440 v26923/m9445 v30372/m944\
    9 v30834/m9454;v09517/m9390 v09642/m9391 v10372/m9394 v10655/m9396;v18626/m9400 v18667/m9404 v\
    20140/m9406 v20179/m9408 v18729/m9411 v18780/m9414 v20490/m9419 v20538/m9424 v27298/m9430 v273\
    27/m9434 v29114/m9437 v29180/m9439 v27333/m9443 v27369/m9447 v29390/m9452 v29468/m9457"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 34) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 6, Row028From000Claim (indexAfter (n := 34) 28 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row028From000Test (indexAfter (n := 34) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 34, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 34) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18262 v18689 v19163 v19682 v19163 v19682 v20866 v21005 v25706 v2\
    5932 v26229 v26929 v26229 v26929 v30376 v30838;v18264 v18692 v19176 v19697 v19166 v19686 v2087\
    0 v21010 v25709 v25936 v26253 v26945 v26232 v26934 v30380 v30843;v18265 v18693 v19175 v19696 v\
    19167 v19687 v20869 v21009 v25708 v25935 v26251 v26944 v26233 v26933 v30379 v30842;v09545 v097\
    17 v10386 v10718;v18628 v18676 v20164 v20203 v18731 v18789 v20500 v20548 v27298 v27333 v29132 \
    v29198 v27327 v27369 v29408 v29486"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18262/m9397 v18689/m9402 v19163/m9405 v19682/m9407 v19163/m9409 \
    v19682/m9413 v20866/m9415 v21005/m9420 v25706/m9426 v25932/m9432 v26229/m9436 v26929/m9438 v26\
    229/m9440 v26929/m9445 v30376/m9448 v30838/m9453;v18264/m9398 v18692/m9403 v19176/m9405 v19697\
    /m9407 v19166/m9409 v19686/m9413 v20870/m9417 v21010/m9422 v25709/m9427 v25936/m9433 v26253/m9\
    436 v26945/m9438 v26232/m9440 v26934/m9445 v30380/m9450 v30843/m9455;v18265/m9398 v18693/m940\
    3 v19175/m9405 v19696/m9407 v19167/m9409 v19687/m9413 v20869/m9417 v21009/m9422 v25708/m9427 v\
    25935/m9433 v26251/m9436 v26944/m9438 v26233/m9440 v26933/m9445 v30379/m9450 v30842/m9455;v095\
    45/m9390 v09717/m9391 v10386/m9394 v10718/m9396;v18628/m9400 v18676/m9404 v20164/m9406 v20203/\
    m9408 v18731/m9411 v18789/m9414 v20500/m9419 v20548/m9424 v27298/m9429 v27333/m9434 v29132/m94\
    37 v29198/m9439 v27327/m9443 v27369/m9446 v29408/m9452 v29486/m9457"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 34) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 5, Row029From000Claim (indexAfter (n := 34) 29 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row029From000Test (indexAfter (n := 34) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 34, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 34) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows024From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18273 v18705 v19191 v19719 v19191 v19719 v20881 v21025 v25723 v\
    25955 v26271 v26975 v26271 v26975 v30394 v30862;v18274 v18706 v19190 v19718 v19194 v19722 v208\
    79 v21023 v25720 v25952 v26269 v26974 v26275 v26971 v30391 v30859;v09551 v09682 v10410 v10704;\
    v18632 v18674 v20153 v20192 v18735 v18787 v20498 v20546 v27301 v27331 v29129 v29195 v27335 v27\
    372 v29405 v29483"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18273/m9397 v18705/m9402 v19191/m9405 v19719/m9407 v19191/m940\
    9 v19719/m9413 v20881/m9415 v21025/m9420 v25723/m9426 v25955/m9432 v26271/m9436 v26975/m9438 v\
    26271/m9440 v26975/m9445 v30394/m9448 v30862/m9453;v18274/m9397 v18706/m9402 v19190/m9405 v197\
    18/m9407 v19194/m9409 v19722/m9413 v20879/m9418 v21023/m9423 v25720/m9427 v25952/m9433 v26269/\
    m9436 v26974/m9438 v26275/m9440 v26971/m9445 v30391/m9451 v30859/m9456;v09551/m9390 v09682/m93\
    91 v10410/m9394 v10704/m9396;v18632/m9400 v18674/m9404 v20153/m9406 v20192/m9408 v18735/m9411 \
    v18787/m9414 v20498/m9419 v20546/m9424 v27301/m9430 v27331/m9434 v29129/m9437 v29195/m9439 v27\
    335/m9443 v27372/m9447 v29405/m9452 v29483/m9457"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 34) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 4, Row030From000Claim (indexAfter (n := 34) 30 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row030From000Test (indexAfter (n := 34) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 34, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 34) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18276 v18708 v19193 v19721 v19193 v19721 v20878 v21022 v25719 \
    v25951 v26273 v26970 v26273 v26970 v30390 v30858;v09557 v09697 v10398 v10683;v18630 v18671 v20\
    146 v20185 v18733 v18784 v20494 v20542 v27299 v27328 v29120 v29186 v27328 v27364 v29396 v29474"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18276/m9397 v18708/m9402 v19193/m9405 v19721/m9407 v19193/m940\
    9 v19721/m9413 v20878/m9415 v21022/m9420 v25719/m9426 v25951/m9432 v26273/m9436 v26970/m9438 v\
    26273/m9440 v26970/m9445 v30390/m9448 v30858/m9453;v09557/m9390 v09697/m9392 v10398/m9395 v106\
    83/m9396;v18630/m9401 v18671/m9404 v20146/m9406 v20185/m9408 v18733/m9412 v18784/m9414 v20494/\
    m9419 v20542/m9424 v27299/m9431 v27328/m9435 v29120/m9437 v29186/m9439 v27328/m9444 v27364/m94\
    47 v29396/m9452 v29474/m9457"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 34) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 3, Row031From000Claim (indexAfter (n := 34) 31 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row031From000Test (indexAfter (n := 34) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 34, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 34) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows032From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01378 v02159;v05047 v05392 v07473 v07563"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01378/40123/12340 v02159/40312/13420;v05047/502314/142350 v05\
    392/413205/413205 v07473/324105/431025 v07563/324105/431025"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 34) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 34) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 2, Row032From000Claim (indexAfter (n := 34) 32 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row032From000Test (indexAfter (n := 34) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 34, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 34) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16874 v16895 v17079 v17110 v17079 v17110 v17526 v17541 v2464\
    5 v24672 v24798 v24853 v24798 v24853 v25330 v25359"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16874/3240615/3510264 v16895/3240615/3510264 v17079/3240615/\
    3510264 v17110/3240615/3510264 v17079/3241506/5310246 v17110/3241506/5310246 v17526/3240516/35\
    10246 v17541/3240516/3510246 v24645/5260413/3516402 v24672/5260413/3516402 v24798/5260413/3516\
    402 v24853/5260413/3516402 v24798/5261304/5314602 v24853/5261304/5314602 v25330/5260314/351460\
    2 v25359/5260314/3514602"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 34) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 34) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 1, Row033From000Claim (indexAfter (n := 34) 33 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row033From000Test (indexAfter (n := 34) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 34, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 34) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows032From000
end
end
end

/- ENReplay.Batches.GluingBlock056.B0000 -/
section
/- ENReplay.Batches.GluingBlock056.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows000From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02526 v02696;v02539 v02751;v0271\
      7 v03055;v02586 v02882;v02738 v03000;v02675 v02979;v10354 v13519 v14649 v14869;v10359 v1\
      3552 v14654 v14819;v10359 v13465 v14654 v14773;v10366 v13526 v14659 v14862;v10288 v1348\
      4 v14670 v14851;v10319 v13538 v14666 v14876;v01375 v02155;v05044 v05388 v07469 v07559;v0\
      1315 v02075;v05001 v05248 v07432 v07522;v01394 v02191;v05030 v05325 v07462 v07552;v0505\
      1 v05353 v07462 v07552;v05449 v06298 v08274 v08761;v05421 v06263 v08239 v08719;v05454 v0\
      6312 v08291 v08796;v05459 v06319 v08284 v08789;v05616 v06550 v08418 v09002;v05511 v0642\
      4 v08357 v08928;v05588 v06515 v08398 v08976;v05623 v06564 v08431 v09021;v05630 v06571 v0\
      8424 v09014;v02514 v02779;v05478 v05679 v07623 v07707"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01372/m8852 v02149/m8879;v01309/m8853 v02065/m8880;v01388/m8853 v02181/m8880;v02513/m886\
      6 v02772/m8885;v02526/m8866 v02696/m8884;v02539/m8864 v02751/m8884;v02717/m8869 v03055/m\
      8886;v02586/m8869 v02882/m8886;v02738/m8869 v03000/m8887;v02675/m8870 v02979/m8886;v1035\
      4/m8897 v13519/m8904 v14649/m8912 v14869/m8919;v10359/m8897 v13552/m8904 v14654/m8908 v1\
      4819/m8918;v10359/m8898 v13465/m8904 v14654/m8912 v14773/m8918;v10366/m8898 v13526/m890\
      4 v14659/m8912 v14862/m8919;v10288/m8897 v13484/m8903 v14670/m8912 v14851/m8918;v10319/m\
      8897 v13538/m8904 v14666/m8910 v14876/m8918;v01375/m8852 v02155/m8879;v05044/m8924 v0538\
      8/m8949 v07469/m8967 v07559/m8992;v01315/m8853 v02075/m8880;v05001/m8924 v05248/m8949 v0\
      7432/m8968 v07522/m8993;v01394/m8853 v02191/m8880;v05030/m8925 v05325/m8949 v07462/m896\
      8 v07552/m8993;v05051/m8924 v05353/m8949 v07462/m8970 v07552/m8995;v05449/m8926 v06298/m\
      8950 v08274/m8972 v08761/m8996;v05421/m8926 v06263/m8950 v08239/m8971 v08719/m8996;v0545\
      4/m8926 v06312/m8950 v08291/m8972 v08796/m8996;v05459/m8927 v06319/m8950 v08284/m8971 v0\
      8789/m8996;v05616/m8928 v06550/m8951 v08418/m8973 v09002/m8997;v05511/m8928 v06424/m895\
      1 v08357/m8974 v08928/m8998;v05588/m8928 v06515/m8951 v08398/m8973 v08976/m8997;v05623/m\
      8928 v06564/m8951 v08431/m8974 v09021/m8998;v05630/m8928 v06571/m8951 v08424/m8974 v0901\
      4/m8998;v02514/m8866 v02779/m8885;v05478/m8946 v05679/m8964 v07623/m8989 v07707/m9011"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 000 from column 000. -/
def Row000From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 34) : Prop := Row000From000Test j = true

theorem Row000From000Tail : ∀ j : Fin 34, Row000From000Claim j := by
  exact RowCheck000325.sound (fun j : Fin 34 => Row000From000Test j) (by checked_rfl)

theorem Row000From000Check : ∀ j : Fin 34, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 34) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02662;v02539 v02675;v02641 v03034;v02565 v0\
    2861;v02675 v02958;v02662 v02958;v10366 v13559 v14659 v14844;v10380 v13611 v14659 v14794;v1039\
    2 v13512 v14670 v14745;v10406 v13592 v14681 v14837;v10300 v13512 v14681 v14833;v10333 v13592 v\
    14670 v14851;v01312 v02071;v05019 v05374 v07432 v07522;v01296 v02055;v04994 v05241 v07420 v075\
    10;v01354 v02134;v05026 v05318 v07425 v07515;v05030 v05346 v07425 v07515;v05421 v06221 v08239 \
    v08670;v05416 v06214 v08234 v08663;v05428 v06235 v08267 v08705;v05435 v06242 v08260 v08698;v05\
    553 v06473 v08357 v08928;v05497 v06410 v08344 v08915;v05546 v06466 v08350 v08921;v05560 v0648\
    7 v08385 v08963;v05567 v06494 v08378 v08956;v02530 v02706;v05471 v05658 v07588 v07672"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01293/m8852 v02049/m8879;v01351/m8852 v02128/m8879;v02526/m8862 v02696/m8885;v02539/m8867 v0\
    2662/m8885;v02539/m8863 v02675/m8885;v02641/m8869 v03034/m8886;v02565/m8869 v02861/m8886;v0267\
    5/m8869 v02958/m8887;v02662/m8869 v02958/m8886;v10366/m8897 v13559/m8904 v14659/m8908 v14844/m\
    8919;v10380/m8897 v13611/m8903 v14659/m8909 v14794/m8918;v10392/m8898 v13512/m8904 v14670/m891\
    3 v14745/m8918;v10406/m8897 v13592/m8904 v14681/m8913 v14837/m8919;v10300/m8897 v13512/m8903 v\
    14681/m8910 v14833/m8918;v10333/m8897 v13592/m8903 v14670/m8910 v14851/m8919;v01312/m8852 v020\
    71/m8879;v05019/m8924 v05374/m8949 v07432/m8967 v07522/m8992;v01296/m8852 v02055/m8879;v04994/\
    m8924 v05241/m8949 v07420/m8967 v07510/m8992;v01354/m8852 v02134/m8879;v05026/m8924 v05318/m89\
    49 v07425/m8967 v07515/m8992;v05030/m8924 v05346/m8949 v07425/m8969 v07515/m8994;v05421/m8927 \
    v06221/m8950 v08239/m8972 v08670/m8996;v05416/m8926 v06214/m8950 v08234/m8972 v08663/m8996;v05\
    428/m8927 v06235/m8950 v08267/m8972 v08705/m8996;v05435/m8927 v06242/m8950 v08260/m8972 v08698\
    /m8996;v05553/m8928 v06473/m8951 v08357/m8973 v08928/m8997;v05497/m8928 v06410/m8951 v08344/m8\
    973 v08915/m8997;v05546/m8928 v06466/m8951 v08350/m8973 v08921/m8997;v05560/m8928 v06487/m895\
    1 v08385/m8973 v08963/m8997;v05567/m8928 v06494/m8951 v08378/m8973 v08956/m8997;v02530/m8862 v\
    02706/m8885;v05471/m8946 v05658/m8964 v07588/m8989 v07672/m9011"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 001 from column 000. -/
def Row001From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 34) : Prop := Row001From000Test j = true

theorem Row001From000Tail : ∀ j : Fin 33, Row001From000Claim (indexAfter (n := 34) 1 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row001From000Test (indexAfter (n := 34) 1 j))
    (by checked_rfl)

theorem Row001From000Check : ∀ j : Fin 34, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 34) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows000From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02539 v02675;v02526 v02738;v02751 v03076;v02607 v02903;v02751 v\
    02979;v02696 v03000;v10319 v13533 v14666 v14812;v10340 v13545 v14675 v14801;v10326 v13484 v146\
    66 v14752;v10333 v13538 v14670 v14805;v10281 v13465 v14659 v14794;v10314 v13526 v14654 v14819;\
    v01391 v02187;v05055 v05395 v07462 v07552;v01357 v02138;v05008 v05255 v07425 v07515;v01433 v02\
    266;v05037 v05332 v07451 v07541;v05055 v05360 v07457 v07547;v05459 v06326 v08284 v08782;v0543\
    5 v06291 v08260 v08740;v05471 v06375 v08325 v08880;v05485 v06389 v08320 v08873;v05637 v06578 v\
    08431 v09021;v05532 v06452 v08385 v08963;v05609 v06543 v08411 v08995;v05658 v06627 v08472 v090\
    82;v05672 v06641 v08458 v09068;v02540 v02761;v05485 v05672 v07616 v07700"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01430/m8852 v02260/m8879;v02539/m8865 v02751/m8885;v02539/m8868 v02675/m8884;v02526/m8865 v\
    02738/m8885;v02751/m8869 v03076/m8886;v02607/m8869 v02903/m8886;v02751/m8870 v02979/m8887;v026\
    96/m8870 v03000/m8886;v10319/m8898 v13533/m8903 v14666/m8912 v14812/m8919;v10340/m8898 v13545/\
    m8903 v14675/m8911 v14801/m8918;v10326/m8898 v13484/m8904 v14666/m8913 v14752/m8918;v10333/m88\
    98 v13538/m8903 v14670/m8911 v14805/m8919;v10281/m8898 v13465/m8903 v14659/m8911 v14794/m8919;\
    v10314/m8897 v13526/m8903 v14654/m8911 v14819/m8919;v01391/m8852 v02187/m8879;v05055/m8924 v05\
    395/m8949 v07462/m8967 v07552/m8992;v01357/m8853 v02138/m8880;v05008/m8924 v05255/m8949 v07425\
    /m8968 v07515/m8993;v01433/m8852 v02266/m8879;v05037/m8925 v05332/m8949 v07451/m8967 v07541/m8\
    992;v05055/m8925 v05360/m8949 v07457/m8967 v07547/m8992;v05459/m8926 v06326/m8950 v08284/m897\
    2 v08782/m8996;v05435/m8926 v06291/m8950 v08260/m8971 v08740/m8996;v05471/m8926 v06375/m8950 v\
    08325/m8972 v08880/m8996;v05485/m8926 v06389/m8950 v08320/m8972 v08873/m8996;v05637/m8928 v065\
    78/m8951 v08431/m8973 v09021/m8997;v05532/m8928 v06452/m8951 v08385/m8974 v08963/m8998;v05609/\
    m8928 v06543/m8951 v08411/m8973 v08995/m8997;v05658/m8928 v06627/m8951 v08472/m8973 v09082/m89\
    97;v05672/m8928 v06641/m8951 v08458/m8974 v09068/m8998;v02540/m8865 v02761/m8885;v05485/m8946 \
    v05672/m8964 v07616/m8989 v07700/m9011"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 002 from column 000. -/
def Row002From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 34) : Prop := Row002From000Test j = true

theorem Row002From000Tail : ∀ j : Fin 32, Row002From000Claim (indexAfter (n := 34) 2 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row002From000Test (indexAfter (n := 34) 2 j))
    (by checked_rfl)

theorem Row002From000Check : ∀ j : Fin 34, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 34) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v01372 v02149;v01309 v02065;v01388 v02181;v02717 v03055;v02738 v03000;v02586 v02882;v0\
      2675 v02979;v07749 v10579 v12929 v13769;v07775 v10600 v12941 v13776;v07717 v10432 v1284\
      3 v13642;v07755 v10537 v12887 v13729;v07762 v10586 v12935 v13741;v07768 v10614 v12947 v1\
      3795;v02514 v02779;v05478 v05679 v07623 v07707;v02527 v02711;v05442 v05574 v07588 v07672\
      \x3bv02542 v02766;v05435 v05609 v07616 v07700;v05459 v05637 v07616 v07700;v09492 v09600 \
      v09792 v10044;v09496 v09607 v09785 v10037;v09501 v09586 v09796 v10023;v09504 v09560 v097\
      74 v10002;v09534 v09706 v10399 v10719;v09513 v09638 v10366 v10649;v09541 v09713 v10380 v\
      10712;v09548 v09678 v10406 v10698;v09553 v09692 v10392 v10677;v01375 v02155;v05044 v0538\
      8 v07469 v07559"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01372/m8871 v02149/m8888;v01309/m8872 v02065/m8889;v01388/m8872 v02181/m8889;v02717/m8874 \
    v03055/m8893;v02738/m8874 v03000/m8892;v02586/m8874 v02882/m8893;v02675/m8875 v02979/m8893;v07\
    749/m8899 v10579/m8905 v12929/m8914 v13769/m8920;v07775/m8899 v10600/m8905 v12941/m8914 v13776\
    /m8921;v07717/m8899 v10432/m8905 v12843/m8914 v13642/m8920;v07755/m8900 v10537/m8905 v12887/m8\
    915 v13729/m8920;v07762/m8899 v10586/m8905 v12935/m8914 v13741/m8921;v07768/m8900 v10614/m890\
    5 v12947/m8915 v13795/m8920;v02514/m8854 v02779/m8881;v05478/m8930 v05679/m8952 v07623/m8975 v\
    07707/m8999;v02527/m8854 v02711/m8882;v05442/m8929 v05574/m8952 v07588/m8977 v07672/m9001;v025\
    42/m8857 v02766/m8882;v05435/m8930 v05609/m8952 v07616/m8977 v07700/m9001;v05459/m8930 v05637/\
    m8952 v07616/m8978 v07700/m9002;v09492/m8932 v09600/m8954 v09792/m8984 v10044/m9005;v09496/m89\
    32 v09607/m8955 v09785/m8983 v10037/m9005;v09501/m8934 v09586/m8954 v09796/m8984 v10023/m9005;\
    v09504/m8932 v09560/m8954 v09774/m8984 v10002/m9005;v09534/m8942 v09706/m8958 v10399/m8986 v10\
    719/m9008;v09513/m8942 v09638/m8958 v10366/m8986 v10649/m9008;v09541/m8942 v09713/m8958 v10380\
    /m8986 v10712/m9008;v09548/m8942 v09678/m8958 v10406/m8986 v10698/m9008;v09553/m8942 v09692/m8\
    959 v10392/m8987 v10677/m9008;v01375/m8871 v02155/m8888;v05044/m8947 v05388/m8965 v07469/m899\
    0 v07559/m9012"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 003 from column 000. -/
def Row003From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 34) : Prop := Row003From000Test j = true

theorem Row003From000Tail : ∀ j : Fin 31, Row003From000Claim (indexAfter (n := 34) 3 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row003From000Test (indexAfter (n := 34) 3 j))
    (by checked_rfl)

theorem Row003From000Check : ∀ j : Fin 34, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 34) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows000From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01293 v02049;v01351 v02128;v02641 v03034;v02675 v02958;v02565 v02861;v02662 v02958;v0775\
    5 v10488 v12887 v13675;v07815 v10509 v12901 v13694;v07723 v10418 v12836 v13628;v07788 v10481 v\
    12881 v13668;v07794 v10495 v12894 v13687;v07808 v10523 v12915 v13715;v02530 v02706;v05471 v056\
    58 v07588 v07672;v02546 v02669;v05428 v05560 v07577 v07661;v02546 v02685;v05428 v05595 v07581 \
    v07665;v05454 v05623 v07581 v07665;v09496 v09567 v09785 v09939;v09504 v09560 v09781 v09932;v09\
    504 v09553 v09774 v09925;v09501 v09548 v09770 v09918;v09567 v09720 v10347 v10572;v09527 v0965\
    2 v10319 v10544;v09593 v09725 v10340 v10565;v09560 v09692 v10333 v10558;v09586 v09678 v10326 v\
    10551;v01312 v02071;v05019 v05374 v07432 v07522"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01293/m8871 v02049/m8888;v01351/m8871 v02128/m8888;v02641/m8874 v03034/m8893;v02675/m887\
    4 v02958/m8892;v02565/m8874 v02861/m8893;v02662/m8874 v02958/m8893;v07755/m8899 v10488/m8905 v\
    12887/m8914 v13675/m8920;v07815/m8899 v10509/m8905 v12901/m8914 v13694/m8920;v07723/m8899 v104\
    18/m8905 v12836/m8914 v13628/m8920;v07788/m8899 v10481/m8905 v12881/m8914 v13668/m8920;v07794/\
    m8899 v10495/m8905 v12894/m8914 v13687/m8920;v07808/m8899 v10523/m8905 v12915/m8914 v13715/m89\
    20;v02530/m8859 v02706/m8881;v05471/m8930 v05658/m8952 v07588/m8975 v07672/m8999;v02546/m8858 \
    v02669/m8881;v05428/m8929 v05560/m8952 v07577/m8975 v07661/m8999;v02546/m8860 v02685/m8881;v05\
    428/m8930 v05595/m8952 v07581/m8975 v07665/m8999;v05454/m8930 v05623/m8952 v07581/m8976 v07665\
    /m9000;v09496/m8939 v09567/m8955 v09785/m8982 v09939/m9005;v09504/m8933 v09560/m8955 v09781/m8\
    983 v09932/m9005;v09504/m8937 v09553/m8955 v09774/m8982 v09925/m9005;v09501/m8936 v09548/m895\
    5 v09770/m8984 v09918/m9005;v09567/m8942 v09720/m8959 v10347/m8987 v10572/m9008;v09527/m8943 v\
    09652/m8958 v10319/m8987 v10544/m9008;v09593/m8942 v09725/m8959 v10340/m8987 v10565/m9008;v095\
    60/m8943 v09692/m8958 v10333/m8987 v10558/m9008;v09586/m8943 v09678/m8959 v10326/m8987 v10551/\
    m9008;v01312/m8871 v02071/m8888;v05019/m8947 v05374/m8965 v07432/m8990 v07522/m9012"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 004 from column 000. -/
def Row004From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 34) : Prop := Row004From000Test j = true

theorem Row004From000Tail : ∀ j : Fin 30, Row004From000Claim (indexAfter (n := 34) 4 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row004From000Test (indexAfter (n := 34) 4 j))
    (by checked_rfl)

theorem Row004From000Check : ∀ j : Fin 34, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 34) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v01430 v02260;v02751 v03076;v02751 v02979;v02607 v02903;v02696 v03000;v07768 v10607 \
      v12947 v13781;v07854 v10691 v12991 v13788;v07736 v10460 v12861 v13649;v07808 v10565 v129\
      15 v13748;v07828 v10642 v12972 v13755;v07848 v10712 v13011 v13814;v02540 v02761;v05485 v\
      05672 v07616 v07700;v02542 v02690;v05435 v05567 v07581 v07665;v02527 v02745;v05442 v0560\
      2 v07607 v07691;v05459 v05630 v07612 v07696;v09504 v09593 v09774 v09974;v09501 v09586 v0\
      9770 v09967;v09496 v09581 v09785 v09960;v09504 v09553 v09781 v09953;v09560 v09725 v1033\
      3 v10614;v09527 v09659 v10319 v10586;v09586 v09739 v10326 v10607;v09567 v09699 v10347 v1\
      0600;v09593 v09685 v10340 v10593;v01391 v02187;v05055 v05395 v07462 v07552"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01430/m8871 v02260/m8888;v02751/m8874 v03076/m8893;v02751/m8875 v02979/m8892;v02607\
      /m8874 v02903/m8893;v02696/m8875 v03000/m8893;v07768/m8899 v10607/m8905 v12947/m8914 v13\
      781/m8920;v07854/m8899 v10691/m8905 v12991/m8914 v13788/m8921;v07736/m8899 v10460/m8905 \
      v12861/m8914 v13649/m8920;v07808/m8900 v10565/m8905 v12915/m8915 v13748/m8920;v07828/m88\
      99 v10642/m8905 v12972/m8914 v13755/m8921;v07848/m8899 v10712/m8905 v13011/m8914 v13814/\
      m8920;v02540/m8856 v02761/m8881;v05485/m8930 v05672/m8952 v07616/m8975 v07700/m8999;v025\
      42/m8855 v02690/m8882;v05435/m8929 v05567/m8952 v07581/m8977 v07665/m9001;v02527/m8856 v\
      02745/m8881;v05442/m8930 v05602/m8952 v07607/m8975 v07691/m8999;v05459/m8929 v05630/m895\
      2 v07612/m8975 v07696/m8999;v09504/m8935 v09593/m8955 v09774/m8981 v09974/m9005;v09501/m\
      8935 v09586/m8955 v09770/m8983 v09967/m9005;v09496/m8938 v09581/m8955 v09785/m8981 v0996\
      0/m9005;v09504/m8936 v09553/m8954 v09781/m8984 v09953/m9005;v09560/m8942 v09725/m8958 v1\
      0333/m8986 v10614/m9008;v09527/m8942 v09659/m8958 v10319/m8986 v10586/m9008;v09586/m894\
      2 v09739/m8959 v10326/m8986 v10607/m9008;v09567/m8943 v09699/m8958 v10347/m8986 v10600/m\
      9008;v09593/m8943 v09685/m8959 v10340/m8986 v10593/m9008;v01391/m8871 v02187/m8888;v0505\
      5/m8947 v05395/m8965 v07462/m8990 v07552/m9012"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 005 from column 000. -/
def Row005From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 34) : Prop := Row005From000Test j = true

theorem Row005From000Tail : ∀ j : Fin 29, Row005From000Claim (indexAfter (n := 34) 5 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row005From000Test (indexAfter (n := 34) 5 j))
    (by checked_rfl)

theorem Row005From000Check : ∀ j : Fin 34, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 34) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows000From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v03246 v03492;v11076 v13895 v14780 v15102;v111\
    08 v13926 v14819 v15109;v11082 v13839 v14727 v15057;v11089 v13901 v14787 v15076;v11095 v13907 \
    v14805 v15088;v11102 v13914 v14812 v15114;v02720 v03061;v06396 v06648 v07861 v08061;v02644 v03\
    040;v06249 v06501 v07835 v08035;v02754 v03080;v06291 v06543 v07854 v08054;v06326 v06578 v0785\
    4 v08054;v09574 v09732 v10009 v10204;v09541 v09713 v09988 v10185;v09586 v09739 v10023 v10211;v\
    09593 v09725 v10016 v10197;v09666 v10247 v10684 v10917;v09624 v10226 v10635 v10884;v09673 v102\
    54 v10663 v10898;v09678 v10259 v10698 v10924;v09685 v10264 v10691 v10910;v02720 v03061;v06396 \
    v06648 v07861 v08061"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03262/m8876 v03508/m8894;v03197/m8877 v03443/m8895;v03197/m8878 v03443/m8896;v03246/m88\
    77 v03492/m8895;v11076/m8901 v13895/m8906 v14780/m8916 v15102/m8922;v11108/m8902 v13926/m8907 \
    v14819/m8916 v15109/m8923;v11082/m8902 v13839/m8907 v14727/m8916 v15057/m8922;v11089/m8901 v13\
    901/m8906 v14787/m8916 v15076/m8922;v11095/m8902 v13907/m8907 v14805/m8916 v15088/m8923;v11102\
    /m8901 v13914/m8906 v14812/m8916 v15114/m8922;v02720/m8861 v03061/m8883;v06396/m8931 v06648/m8\
    953 v07861/m8979 v08061/m9003;v02644/m8861 v03040/m8883;v06249/m8931 v06501/m8953 v07835/m897\
    9 v08035/m9003;v02754/m8861 v03080/m8883;v06291/m8931 v06543/m8953 v07854/m8979 v08054/m9003;v\
    06326/m8931 v06578/m8953 v07854/m8980 v08054/m9004;v09574/m8940 v09732/m8956 v10009/m8985 v102\
    04/m9006;v09541/m8940 v09713/m8956 v09988/m8985 v10185/m9006;v09586/m8940 v09739/m8956 v10023/\
    m8985 v10211/m9006;v09593/m8940 v09725/m8957 v10016/m8985 v10197/m9007;v09666/m8944 v10247/m89\
    60 v10684/m8988 v10917/m9009;v09624/m8944 v10226/m8960 v10635/m8988 v10884/m9009;v09673/m8945 \
    v10254/m8961 v10663/m8988 v10898/m9009;v09678/m8944 v10259/m8962 v10698/m8988 v10924/m9009;v09\
    685/m8944 v10264/m8960 v10691/m8988 v10910/m9010;v02720/m8873 v03061/m8891;v06396/m8948 v06648\
    /m8966 v07861/m8991 v08061/m9013"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 006 from column 000. -/
def Row006From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 34) : Prop := Row006From000Test j = true

theorem Row006From000Tail : ∀ j : Fin 28, Row006From000Claim (indexAfter (n := 34) 6 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row006From000Test (indexAfter (n := 34) 6 j))
    (by checked_rfl)

theorem Row006From000Check : ∀ j : Fin 34, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 34) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v03147 v03393;v03163 v03409;v03176 v03422;v11108 v13926 v14794 v15033;v11250 v1404\
      5 v14844 v15033;v11163 v13888 v14745 v15021;v11189 v13958 v14833 v15026;v11223 v13999 v1\
      4837 v15026;v11236 v14018 v14851 v15040;v02589 v02888;v06354 v06606 v07743 v07943;v0256\
      8 v02867;v06228 v06480 v07730 v07930;v02610 v02909;v06270 v06522 v07736 v07936;v06305 v0\
      6557 v07736 v07936;v09520 v09645 v09834 v10091;v09513 v09638 v09827 v10084;v09527 v0965\
      9 v09848 v10105;v09527 v09652 v09841 v10098;v09631 v10233 v10453 v10773;v09619 v10221 v1\
      0439 v10759;v09624 v10226 v10446 v10766;v09652 v10240 v10467 v10787;v09659 v10240 v1046\
      0 v10780;v02741 v03010;v06375 v06627 v07775 v07975"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03147/m8876 v03393/m8894;v03163/m8876 v03409/m8894;v03176/m8876 v03422/m8894;v111\
      08/m8901 v13926/m8906 v14794/m8916 v15033/m8922;v11250/m8901 v14045/m8906 v14844/m8917 v\
      15033/m8923;v11163/m8902 v13888/m8907 v14745/m8916 v15021/m8923;v11189/m8901 v13958/m890\
      6 v14833/m8917 v15026/m8922;v11223/m8902 v13999/m8907 v14837/m8917 v15026/m8923;v11236/m\
      8901 v14018/m8906 v14851/m8917 v15040/m8923;v02589/m8861 v02888/m8883;v06354/m8931 v0660\
      6/m8953 v07743/m8979 v07943/m9003;v02568/m8861 v02867/m8883;v06228/m8931 v06480/m8953 v0\
      7730/m8979 v07930/m9003;v02610/m8861 v02909/m8883;v06270/m8931 v06522/m8953 v07736/m897\
      9 v07936/m9003;v06305/m8931 v06557/m8953 v07736/m8980 v07936/m9004;v09520/m8940 v09645/m\
      8956 v09834/m8985 v10091/m9006;v09513/m8940 v09638/m8956 v09827/m8985 v10084/m9006;v0952\
      7/m8940 v09659/m8956 v09848/m8985 v10105/m9006;v09527/m8941 v09652/m8956 v09841/m8985 v1\
      0098/m9006;v09631/m8945 v10233/m8961 v10453/m8988 v10773/m9009;v09619/m8945 v10221/m896\
      1 v10439/m8988 v10759/m9009;v09624/m8945 v10226/m8961 v10446/m8988 v10766/m9009;v09652/m\
      8945 v10240/m8961 v10467/m8988 v10787/m9009;v09659/m8945 v10240/m8963 v10460/m8988 v1078\
      0/m9009;v02741/m8873 v03010/m8890;v06375/m8948 v06627/m8966 v07775/m8991 v07975/m9013"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 007 from column 000. -/
def Row007From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 34) : Prop := Row007From000Test j = true

theorem Row007From000Tail : ∀ j : Fin 27, Row007From000Claim (indexAfter (n := 34) 7 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row007From000Test (indexAfter (n := 34) 7 j))
    (by checked_rfl)

theorem Row007From000Check : ∀ j : Fin 34, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 34) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows008From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03176 v03422;v11082 v13839 v14695 v14927;v11163 v13888 v14713 v14941;v1\
    1122 v13833 v14688 v14913;v11128 v13846 v14702 v14920;v11142 v13860 v14709 v14934;v11149 v1386\
    7 v14713 v14948;v02741 v03010;v06375 v06627 v07775 v07975;v02678 v02968;v06235 v06487 v07762 v\
    07962;v02757 v02989;v06277 v06529 v07768 v07968;v06312 v06564 v07768 v07968;v09581 v09699 v099\
    60 v10171;v09553 v09692 v09953 v10164;v09593 v09685 v09974 v10157;v09586 v09678 v09967 v10150;\
    v09699 v10271 v10600 v10865;v09659 v10240 v10586 v10837;v09685 v10264 v10593 v10858;v09725 v10\
    264 v10614 v10851;v09739 v10259 v10607 v10844;v02589 v02888;v06354 v06606 v07743 v07943"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03147/m9016 v03393/m9018;v03176/m9016 v03422/m9018;v11082/m8901 v13839/m8906 v14695/m\
    8916 v14927/m8922;v11163/m8901 v13888/m8906 v14713/m8917 v14941/m8922;v11122/m8901 v13833/m890\
    6 v14688/m8916 v14913/m8922;v11128/m8901 v13846/m8906 v14702/m8916 v14920/m8922;v11142/m8901 v\
    13860/m8906 v14709/m8917 v14934/m8922;v11149/m8901 v13867/m8906 v14713/m8916 v14948/m8922;v027\
    41/m8861 v03010/m9017;v06375/m8931 v06627/m8953 v07775/m8979 v07975/m9003;v02678/m8861 v02968/\
    m9017;v06235/m8931 v06487/m8953 v07762/m8979 v07962/m9003;v02757/m9014 v02989/m9017;v06277/m89\
    31 v06529/m8953 v07768/m8979 v07968/m9003;v06312/m8931 v06564/m8953 v07768/m8980 v07968/m9004;\
    v09581/m8941 v09699/m8957 v09960/m8985 v10171/m9007;v09553/m8940 v09692/m8957 v09953/m8985 v10\
    164/m9007;v09593/m8941 v09685/m8957 v09974/m8985 v10157/m9007;v09586/m8941 v09678/m8957 v09967\
    /m8985 v10150/m9007;v09699/m8944 v10271/m9035 v10600/m8988 v10865/m9010;v09659/m8944 v10240/m8\
    962 v10586/m8988 v10837/m9010;v09685/m8945 v10264/m8961 v10593/m8988 v10858/m9010;v09725/m894\
    4 v10264/m9035 v10614/m8988 v10851/m9010;v09739/m8945 v10259/m9035 v10607/m8988 v10844/m9010;v\
    02589/m8873 v02888/m8891;v06354/m8948 v06606/m8966 v07743/m8991 v07943/m9013"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 008 from column 000. -/
def Row008From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 34) : Prop := Row008From000Test j = true

theorem Row008From000Tail : ∀ j : Fin 26, Row008From000Claim (indexAfter (n := 34) 8 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row008From000Test (indexAfter (n := 34) 8 j))
    (by checked_rfl)

theorem Row008From000Check : ∀ j : Fin 34, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 34) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v03234 v03480;v11095 v13907 v14752 v14988;v11223 v13999 v14766 v15002;v11142 v13860 v\
    14741 v14974;v11176 v13939 v14745 v14981;v11203 v13972 v14759 v14995;v11209 v13978 v14773 v150\
    09;v02681 v02985;v06389 v06641 v07815 v08015;v02665 v02964;v06242 v06494 v07794 v07994;v02702 \
    v03006;v06284 v06536 v07801 v08001;v06319 v06571 v07808 v08008;v09553 v09685 v09925 v10157;v09\
    548 v09678 v09918 v10150;v09567 v09699 v09939 v10171;v09560 v09692 v09932 v10164;v09692 v1026\
    4 v10558 v10851;v09652 v10240 v10544 v10837;v09678 v10259 v10551 v10844;v09720 v10271 v10572 v\
    10865;v09725 v10264 v10565 v10858;v02681 v02985;v06389 v06641 v07815 v08015"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03234/m8876 v03480/m8894;v11095/m8901 v13907/m8906 v14752/m8917 v14988/m8922;v11223/\
    m8901 v13999/m8906 v14766/m8917 v15002/m8922;v11142/m8902 v13860/m8907 v14741/m8917 v14974/m89\
    22;v11176/m8901 v13939/m8906 v14745/m8917 v14981/m8922;v11203/m8901 v13972/m8906 v14759/m8917 \
    v14995/m8922;v11209/m8901 v13978/m8906 v14773/m8917 v15009/m8922;v02681/m9014 v02985/m8883;v06\
    389/m8931 v06641/m8953 v07815/m8979 v08015/m9003;v02665/m8861 v02964/m8883;v06242/m8931 v06494\
    /m8953 v07794/m8979 v07994/m9003;v02702/m9014 v03006/m8883;v06284/m8931 v06536/m8953 v07801/m8\
    979 v08001/m9003;v06319/m8931 v06571/m8953 v07808/m8979 v08008/m9003;v09553/m8941 v09685/m895\
    6 v09925/m8985 v10157/m9006;v09548/m8941 v09678/m8956 v09918/m8985 v10150/m9006;v09567/m8941 v\
    09699/m8956 v09939/m8985 v10171/m9006;v09560/m8941 v09692/m8956 v09932/m8985 v10164/m9006;v096\
    92/m8944 v10264/m8963 v10558/m8988 v10851/m9009;v09652/m8944 v10240/m8960 v10544/m8988 v10837/\
    m9009;v09678/m8945 v10259/m8963 v10551/m8988 v10844/m9009;v09720/m8945 v10271/m8963 v10572/m89\
    88 v10865/m9009;v09725/m8945 v10264/m9034 v10565/m8988 v10858/m9009;v02681/m9015 v02985/m8891;\
    v06389/m8948 v06641/m8966 v07815/m8991 v08015/m9013"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 009 from column 000. -/
def Row009From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 34) : Prop := Row009From000Test j = true

theorem Row009From000Tail : ∀ j : Fin 25, Row009From000Claim (indexAfter (n := 34) 9 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row009From000Test (indexAfter (n := 34) 9 j))
    (by checked_rfl)

theorem Row009From000Check : ∀ j : Fin 34, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 34) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows008From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v20690 v24026 v30079 v34220 v30079 v34220 v41368 v42001 v35498 v44986 v41650 v45506 \
    v41650 v45506 v46420 v46594;v20695 v24031 v30089 v34230 v30087 v34228 v41372 v42005 v35503 v44\
    991 v41661 v45512 v41660 v45510 v46423 v46595;v20691 v24018 v30080 v34209 v30068 v34197 v4135\
    7 v41979 v35500 v44978 v41652 v45473 v41651 v45460 v46398 v46578;v20692 v24027 v30081 v34221 v\
    30082 v34222 v41369 v41991 v35499 v44968 v41638 v45485 v41653 v45496 v46410 v46585;v20693 v240\
    28 v30084 v34224 v30083 v34223 v41370 v42003 v35502 v44988 v41656 v45511 v41655 v45508 v46421 \
    v46588;v20694 v24029 v30085 v34225 v30086 v34226 v41371 v42006 v35501 v44987 v41654 v45513 v41\
    657 v45514 v46424 v46596;v10355 v13522 v14650 v14875;v26096 v26206 v29751 v29817 v26312 v2637\
    9 v30022 v30065 v33335 v33439 v36164 v36215 v33373 v33517 v36281 v36342;v10367 v13562 v14660 v\
    14850;v26074 v26184 v29742 v29808 v26296 v26352 v30013 v30056 v33314 v33394 v36158 v36202 v333\
    52 v33472 v36275 v36329;v10321 v13535 v14668 v14818;v26066 v26176 v29737 v29803 v26288 v26344 \
    v30006 v30049 v33322 v33403 v36163 v36208 v33360 v33481 v36280 v36335;v26081 v26191 v29746 v29\
    812 v26301 v26359 v30018 v30061 v33328 v33411 v36163 v36208 v33366 v33489 v36280 v36335;v2845\
    7 v37037 v31398 v38807 v37205 v37295 v40990 v41067 v33329 v41141 v33578 v41184 v40986 v41263 v\
    41586 v41727;v28460 v37039 v31400 v38815 v37207 v37296 v40991 v41068 v33312 v41134 v33536 v411\
    65 v40981 v41262 v41583 v41726;v28444 v37040 v31385 v38809 v37208 v37274 v40988 v41058 v33325 \
    v41142 v33571 v41185 v40988 v41260 v41587 v41724;v28461 v37042 v31401 v38814 v37210 v37282 v40\
    984 v41053 v33326 v41132 v33553 v41163 v40989 v41257 v41585 v41721;v32614 v37061 v39153 v4094\
    2 v37230 v37373 v41254 v41345 v41135 v41919 v42130 v42272 v41243 v41969 v42501 v42664;v32617 v\
    37056 v39158 v40939 v37226 v37322 v41232 v41323 v41137 v41916 v42131 v42267 v41230 v41955 v424\
    96 v42654;v32618 v37063 v39156 v40943 v37232 v37374 v41255 v41346 v41136 v41920 v42096 v42269 \
    v41244 v41970 v42498 v42663;v32590 v37064 v39136 v40944 v37233 v37352 v41245 v41336 v41127 v41\
    921 v42127 v42273 v41245 v41962 v42502 v42661;v32620 v37066 v39160 v40945 v37235 v37360 v4125\
    0 v41341 v41140 v41922 v42119 v42271 v41246 v41964 v42500 v42658;v07750 v10582 v12931 v13773;v\
    24773 v25828 v27804 v27924 v25910 v25954 v29266 v29344 v33118 v33226 v35761 v35824 v33160 v333\
    04 v36032 v36093"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v20690/m9040 v24026/m9043 v30079/m9046 v34220/m9047 v30079/m9048 v34220/m9049 v41368\
    /m9051 v42001/m9053 v35498/m9054 v44986/m9057 v41650/m9060 v45506/m9061 v41650/m9062 v45506/m9\
    063 v46420/m9065 v46594/m9067;v20695/m9042 v24031/m9045 v30089/m9046 v34230/m9047 v30087/m904\
    8 v34228/m9049 v41372/m9051 v42005/m9053 v35503/m9056 v44991/m9059 v41661/m9060 v45512/m9061 v\
    41660/m9062 v45510/m9063 v46423/m9065 v46595/m9069;v20691/m9042 v24018/m9045 v30080/m9046 v342\
    09/m9047 v30068/m9048 v34197/m9049 v41357/m9051 v41979/m9053 v35500/m9056 v44978/m9059 v41652/\
    m9060 v45473/m9061 v41651/m9062 v45460/m9063 v46398/m9065 v46578/m9067;v20692/m9041 v24027/m90\
    44 v30081/m9046 v34221/m9047 v30082/m9048 v34222/m9049 v41369/m9051 v41991/m9053 v35499/m9055 \
    v44968/m9058 v41638/m9060 v45485/m9061 v41653/m9062 v45496/m9063 v46410/m9065 v46585/m9067;v20\
    693/m9042 v24028/m9045 v30084/m9046 v34224/m9047 v30083/m9048 v34223/m9049 v41370/m9051 v42003\
    /m9053 v35502/m9056 v44988/m9059 v41656/m9060 v45511/m9061 v41655/m9062 v45508/m9063 v46421/m9\
    065 v46588/m9069;v20694/m9041 v24029/m9044 v30085/m9046 v34225/m9047 v30086/m9048 v34226/m904\
    9 v41371/m9051 v42006/m9053 v35501/m9055 v44987/m9058 v41654/m9060 v45513/m9061 v41657/m9062 v\
    45514/m9063 v46424/m9065 v46596/m9067;v10355/m9019 v13522/m9023 v14650/m9025 v14875/m9037;v260\
    96/m9072 v26206/m9076 v29751/m9084 v29817/m9090 v26312/m9096 v26379/m9107 v30022/m9113 v30065/\
    m9119 v33335/m9124 v33439/m9132 v36164/m9146 v36215/m9153 v33373/m9160 v33517/m9166 v36281/m91\
    71 v36342/m9180;v10367/m9019 v13562/m9023 v14660/m9025 v14850/m9037;v26074/m9072 v26184/m9076 \
    v29742/m9084 v29808/m9090 v26296/m9096 v26352/m9107 v30013/m9113 v30056/m9119 v33314/m9124 v33\
    394/m9132 v36158/m9146 v36202/m9153 v33352/m9161 v33472/m9166 v36275/m9173 v36329/m9180;v10321\
    /m9020 v13535/m9022 v14668/m9029 v14818/m9037;v26066/m9072 v26176/m9076 v29737/m9084 v29803/m9\
    090 v26288/m9096 v26344/m9107 v30006/m9113 v30049/m9119 v33322/m9124 v33403/m9132 v36163/m914\
    6 v36208/m9153 v33360/m9161 v33481/m9166 v36280/m9173 v36335/m9180;v26081/m9072 v26191/m9076 v\
    29746/m9084 v29812/m9090 v26301/m9096 v26359/m9107 v30018/m9113 v30061/m9119 v33328/m9124 v334\
    11/m9132 v36163/m9147 v36208/m9154 v33366/m9161 v33489/m9166 v36280/m9174 v36335/m9181;v28457/\
    m9073 v37037/m9080 v31398/m9085 v38807/m9092 v37205/m9098 v37295/m9108 v40990/m9114 v41067/m91\
    20 v33329/m9125 v41141/m9136 v33578/m9148 v41184/m9156 v40986/m9162 v41263/m9167 v41586/m9175 \
    v41727/m9182;v28460/m9073 v37039/m9077 v31400/m9085 v38815/m9092 v37207/m9098 v37296/m9108 v40\
    991/m9115 v41068/m9120 v33312/m9126 v41134/m9135 v33536/m9148 v41165/m9155 v40981/m9162 v41262\
    /m9167 v41583/m9175 v41726/m9182;v28444/m9073 v37040/m9080 v31385/m9085 v38809/m9092 v37208/m9\
    100 v37274/m9108 v40988/m9114 v41058/m9120 v33325/m9125 v41142/m9136 v33571/m9148 v41185/m915\
    6 v40988/m9162 v41260/m9167 v41587/m9176 v41724/m9182;v28461/m9073 v37042/m9077 v31401/m9085 v\
    38814/m9092 v37210/m9098 v37282/m9108 v40984/m9114 v41053/m9120 v33326/m9126 v41132/m9136 v335\
    53/m9148 v41163/m9156 v40989/m9162 v41257/m9167 v41585/m9176 v41721/m9182;v32614/m9074 v37061/\
    m9081 v39153/m9087 v40942/m9093 v37230/m9102 v37373/m9109 v41254/m9116 v41345/m9121 v41135/m91\
    27 v41919/m9137 v42130/m9149 v42272/m9157 v41243/m9164 v41969/m9168 v42501/m9177 v42664/m9183;\
    v32617/m9074 v37056/m9081 v39158/m9087 v40939/m9093 v37226/m9102 v37322/m9109 v41232/m9116 v41\
    323/m9121 v41137/m9129 v41916/m9137 v42131/m9149 v42267/m9157 v41230/m9164 v41955/m9168 v42496\
    /m9177 v42654/m9183;v32618/m9074 v37063/m9081 v39156/m9087 v40943/m9093 v37232/m9102 v37374/m9\
    109 v41255/m9116 v41346/m9121 v41136/m9127 v41920/m9138 v42096/m9149 v42269/m9157 v41244/m916\
    4 v41970/m9168 v42498/m9177 v42663/m9183;v32590/m9074 v37064/m9082 v39136/m9087 v40944/m9094 v\
    37233/m9102 v37352/m9109 v41245/m9116 v41336/m9121 v41127/m9127 v41921/m9137 v42127/m9149 v422\
    73/m9158 v41245/m9164 v41962/m9168 v42502/m9177 v42661/m9183;v32620/m9074 v37066/m9081 v39160/\
    m9087 v40945/m9093 v37235/m9102 v37360/m9109 v41250/m9116 v41341/m9121 v41140/m9127 v41922/m91\
    37 v42119/m9149 v42271/m9158 v41246/m9164 v41964/m9169 v42500/m9178 v42658/m9183;v07750/m9021 \
    v10582/m9024 v12931/m9033 v13773/m9038;v24773/m9075 v25828/m9083 v27804/m9088 v27924/m9095 v25\
    910/m9106 v25954/m9110 v29266/m9117 v29344/m9122 v33118/m9131 v33226/m9143 v35761/m9151 v35824\
    /m9159 v33160/m9165 v33304/m9170 v36032/m9179 v36093/m9184"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 010 from column 000. -/
def Row010From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 34) : Prop := Row010From000Test j = true

theorem Row010From000Tail : ∀ j : Fin 24, Row010From000Claim (indexAfter (n := 34) 10 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row010From000Test (indexAfter (n := 34) 10 j))
    (by checked_rfl)

theorem Row010From000Check : ∀ j : Fin 34, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 34) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v20719 v24052 v30141 v34282 v30141 v34282 v41400 v42027 v35532 v45010 v41726 v4554\
    2 v41726 v45542 v46443 v46595;v20703 v24025 v30097 v34217 v30078 v34207 v41366 v41986 v35519 v\
    44985 v41681 v45477 v41672 v45466 v46404 v46580;v20709 v24038 v30106 v34238 v30116 v34249 v413\
    82 v41998 v35511 v44975 v41648 v45489 v41691 v45502 v46416 v46590;v20714 v24044 v30127 v34262 \
    v30123 v34257 v41390 v42017 v35529 v45003 v41711 v45541 v41706 v45529 v46431 v46590;v20717 v24\
    048 v30132 v34268 v30138 v34275 v41396 v42029 v35524 v44997 v41698 v45543 v41717 v45553 v4644\
    5 v46597;v10360 v13555 v14655 v14824;v26098 v26208 v29724 v29790 v26313 v26374 v30007 v30050 v\
    33332 v33436 v36147 v36188 v33370 v33514 v36259 v36308;v10381 v13613 v14660 v14799;v26076 v261\
    86 v29721 v29787 v26296 v26350 v30002 v30045 v33312 v33392 v36145 v36184 v33350 v33470 v36257 \
    v36304;v10342 v13547 v14676 v14804;v26068 v26178 v29720 v29786 v26290 v26342 v30003 v30046 v33\
    320 v33401 v36146 v36185 v33358 v33479 v36258 v36305;v26083 v26193 v29722 v29788 v26301 v2635\
    7 v30004 v30047 v33326 v33409 v36146 v36185 v33364 v33487 v36258 v36305;v28462 v37038 v31402 v\
    38813 v37206 v37289 v40960 v41013 v33332 v41139 v33580 v41179 v40978 v41242 v41557 v41661;v284\
    74 v37044 v31402 v38828 v37207 v37290 v40960 v41014 v33314 v41129 v33538 v41160 v40977 v41241 \
    v41556 v41660;v28449 v37041 v31390 v38812 v37209 v37273 v40959 v41010 v33328 v41140 v33573 v41\
    177 v40979 v41240 v41555 v41659;v28476 v37046 v31405 v38829 v37210 v37281 v40958 v41009 v3332\
    8 v41130 v33555 v41161 v40979 v41239 v41554 v41658;v32619 v37062 v39157 v40917 v37231 v37367 v\
    41194 v41285 v41138 v41917 v42098 v42233 v41237 v41967 v42466 v42586;v32634 v37057 v39180 v409\
    16 v37226 v37321 v41190 v41281 v41136 v41915 v42096 v42231 v41229 v41954 v42462 v42582;v32637 \
    v37072 v39175 v40918 v37232 v37368 v41195 v41286 v41137 v41916 v42097 v42232 v41238 v41968 v42\
    465 v42585;v32595 v37065 v39140 v40919 v37234 v37351 v41192 v41283 v41130 v41918 v42100 v4223\
    5 v41239 v41961 v42464 v42584;v32640 v37074 v39182 v40920 v37235 v37359 v41193 v41284 v41140 v\
    41918 v42099 v42234 v41240 v41961 v42463 v42583;v07776 v10603 v12943 v13779;v24779 v25830 v278\
    05 v27909 v25912 v25955 v29231 v29309 v33115 v33223 v35765 v35797 v33157 v33301 v36010 v36059"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v20719/m9040 v24052/m9043 v30141/m9046 v34282/m9047 v30141/m9048 v34282/m9049 v4140\
    0/m9051 v42027/m9053 v35532/m9054 v45010/m9057 v41726/m9060 v45542/m9061 v41726/m9062 v45542/m\
    9063 v46443/m9065 v46595/m9071;v20703/m9042 v24025/m9045 v30097/m9046 v34217/m9047 v30078/m904\
    8 v34207/m9049 v41366/m9051 v41986/m9053 v35519/m9056 v44985/m9059 v41681/m9060 v45477/m9061 v\
    41672/m9062 v45466/m9063 v46404/m9065 v46580/m9069;v20709/m9041 v24038/m9044 v30106/m9046 v342\
    38/m9047 v30116/m9048 v34249/m9049 v41382/m9051 v41998/m9053 v35511/m9055 v44975/m9058 v41648/\
    m9060 v45489/m9061 v41691/m9062 v45502/m9063 v46416/m9065 v46590/m9067;v20714/m9042 v24044/m90\
    45 v30127/m9046 v34262/m9047 v30123/m9048 v34257/m9049 v41390/m9051 v42017/m9053 v35529/m9056 \
    v45003/m9059 v41711/m9060 v45541/m9061 v41706/m9062 v45529/m9063 v46431/m9065 v46590/m9069;v20\
    717/m9041 v24048/m9044 v30132/m9046 v34268/m9047 v30138/m9048 v34275/m9049 v41396/m9051 v42029\
    /m9052 v35524/m9055 v44997/m9058 v41698/m9060 v45543/m9061 v41717/m9062 v45553/m9063 v46445/m9\
    064 v46597/m9070;v10360/m9019 v13555/m9023 v14655/m9026 v14824/m9036;v26098/m9072 v26208/m907\
    6 v29724/m9084 v29790/m9090 v26313/m9097 v26374/m9107 v30007/m9112 v30050/m9118 v33332/m9123 v\
    33436/m9132 v36147/m9144 v36188/m9153 v33370/m9160 v33514/m9166 v36259/m9171 v36308/m9180;v103\
    81/m9019 v13613/m9022 v14660/m9026 v14799/m9036;v26076/m9072 v26186/m9076 v29721/m9084 v29787/\
    m9090 v26296/m9097 v26350/m9107 v30002/m9112 v30045/m9118 v33312/m9124 v33392/m9132 v36145/m91\
    44 v36184/m9153 v33350/m9161 v33470/m9166 v36257/m9171 v36304/m9180;v10342/m9020 v13547/m9022 \
    v14676/m9026 v14804/m9036;v26068/m9072 v26178/m9076 v29720/m9084 v29786/m9090 v26290/m9096 v26\
    342/m9107 v30003/m9112 v30046/m9118 v33320/m9124 v33401/m9132 v36146/m9144 v36185/m9153 v33358\
    /m9161 v33479/m9166 v36258/m9171 v36305/m9180;v26083/m9072 v26193/m9076 v29722/m9084 v29788/m9\
    090 v26301/m9097 v26357/m9107 v30004/m9112 v30047/m9118 v33326/m9124 v33409/m9132 v36146/m914\
    5 v36185/m9154 v33364/m9161 v33487/m9166 v36258/m9172 v36305/m9181;v28462/m9073 v37038/m9077 v\
    31402/m9085 v38813/m9092 v37206/m9099 v37289/m9108 v40960/m9114 v41013/m9120 v33332/m9125 v411\
    39/m9133 v33580/m9148 v41179/m9155 v40978/m9162 v41242/m9167 v41557/m9176 v41661/m9182;v28474/\
    m9073 v37044/m9077 v31402/m9086 v38828/m9091 v37207/m9099 v37290/m9108 v40960/m9115 v41014/m91\
    20 v33314/m9126 v41129/m9135 v33538/m9148 v41160/m9155 v40977/m9162 v41241/m9167 v41556/m9176 \
    v41660/m9182;v28449/m9073 v37041/m9078 v31390/m9085 v38812/m9091 v37209/m9100 v37273/m9108 v40\
    959/m9114 v41010/m9120 v33328/m9125 v41140/m9133 v33573/m9148 v41177/m9155 v40979/m9162 v41240\
    /m9167 v41555/m9176 v41659/m9182;v28476/m9073 v37046/m9077 v31405/m9086 v38829/m9091 v37210/m9\
    099 v37281/m9108 v40958/m9114 v41009/m9120 v33328/m9126 v41130/m9136 v33555/m9148 v41161/m915\
    6 v40979/m9163 v41239/m9167 v41554/m9176 v41658/m9182;v32619/m9074 v37062/m9081 v39157/m9087 v\
    40917/m9093 v37231/m9103 v37367/m9109 v41194/m9116 v41285/m9121 v41138/m9130 v41917/m9138 v420\
    98/m9150 v42233/m9157 v41237/m9164 v41967/m9168 v42466/m9178 v42586/m9183;v32634/m9074 v37057/\
    m9081 v39180/m9087 v40916/m9093 v37226/m9103 v37321/m9109 v41190/m9116 v41281/m9121 v41136/m91\
    29 v41915/m9138 v42096/m9150 v42231/m9157 v41229/m9164 v41954/m9168 v42462/m9178 v42582/m9183;\
    v32637/m9074 v37072/m9081 v39175/m9087 v40918/m9093 v37232/m9103 v37368/m9109 v41195/m9116 v41\
    286/m9121 v41137/m9130 v41916/m9138 v42097/m9149 v42232/m9157 v41238/m9164 v41968/m9168 v42465\
    /m9178 v42585/m9183;v32595/m9074 v37065/m9082 v39140/m9087 v40919/m9093 v37234/m9103 v37351/m9\
    109 v41192/m9116 v41283/m9121 v41130/m9127 v41918/m9138 v42100/m9150 v42235/m9157 v41239/m916\
    4 v41961/m9168 v42464/m9178 v42584/m9183;v32640/m9074 v37074/m9081 v39182/m9087 v40920/m9093 v\
    37235/m9103 v37359/m9109 v41193/m9116 v41284/m9121 v41140/m9130 v41918/m9140 v42099/m9150 v422\
    34/m9157 v41240/m9164 v41961/m9169 v42463/m9178 v42583/m9183;v07776/m9021 v10603/m9024 v12943/\
    m9033 v13779/m9039;v24779/m9075 v25830/m9083 v27805/m9088 v27909/m9095 v25912/m9106 v25955/m91\
    11 v29231/m9117 v29309/m9122 v33115/m9131 v33223/m9143 v35765/m9152 v35797/m9159 v33157/m9165 \
    v33301/m9170 v36010/m9179 v36059/m9184"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 011 from column 000. -/
def Row011From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 34) : Prop := Row011From000Test j = true

theorem Row011From000Tail : ∀ j : Fin 23, Row011From000Claim (indexAfter (n := 34) 11 j) := by
  exact RowCheck000325.sound (fun j : Fin 23 => Row011From000Test (indexAfter (n := 34) 11 j))
    (by checked_rfl)

theorem Row011From000Check : ∀ j : Fin 34, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 34) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock056.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows008From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v20697 v24017 v30069 v34196 v30069 v34196 v41356 v41976 v35514 v44977 v41663 v4545\
    7 v41663 v45457 v46395 v46575;v20698 v24019 v30070 v34198 v30092 v34211 v41359 v41978 v35507 v\
    44967 v41639 v45458 v41674 v45472 v46397 v46577;v20700 v24021 v30073 v34201 v30093 v34212 v413\
    61 v41984 v35517 v44981 v41667 v45465 v41676 v45475 v46402 v46579;v20701 v24022 v30074 v34202 \
    v30096 v34215 v41363 v41988 v35515 v44979 v41665 v45467 v41678 v45481 v46406 v46582;v10361 v13\
    468 v14657 v14778;v26087 v26197 v29707 v29773 v26305 v26365 v29998 v30041 v33332 v33433 v3614\
    7 v36181 v33370 v33511 v36259 v36300;v10394 v13515 v14674 v14750;v26072 v26182 v29704 v29770 v\
    26294 v26348 v29993 v30036 v33311 v33391 v36143 v36177 v33349 v33469 v36255 v36296;v10328 v134\
    87 v14669 v14757;v26064 v26174 v29703 v29769 v26286 v26340 v29994 v30037 v33319 v33400 v36144 \
    v36178 v33357 v33478 v36256 v36297;v26079 v26189 v29705 v29771 v26299 v26355 v29995 v30038 v33\
    325 v33408 v36144 v36178 v33363 v33486 v36256 v36297;v28458 v37038 v31392 v38797 v37214 v3729\
    7 v40969 v41023 v33330 v41139 v33575 v41171 v40987 v41248 v41575 v41682;v28465 v37050 v31395 v\
    38806 v37219 v37302 v40970 v41024 v33311 v41128 v33535 v41159 v40983 v41247 v41574 v41681;v284\
    45 v37041 v31384 v38800 v37211 v37276 v40966 v41020 v33326 v41140 v33570 v41173 v40989 v41246 \
    v41573 v41680;v28466 v37048 v31396 v38805 v37217 v37284 v40965 v41019 v33325 v41127 v33552 v41\
    158 v40988 v41245 v41572 v41679;v32615 v37069 v39154 v40929 v37239 v37375 v41205 v41296 v4113\
    9 v41923 v42120 v42252 v41248 v41971 v42486 v42609;v32623 v37059 v39165 v40926 v37228 v37324 v\
    41201 v41292 v41140 v41918 v42119 v42248 v41235 v41957 v42482 v42605;v32624 v37083 v39163 v409\
    30 v37244 v37380 v41206 v41297 v41140 v41922 v42099 v42251 v41253 v41972 v42485 v42608;v32591 \
    v37067 v39137 v40927 v37236 v37354 v41203 v41294 v41132 v41922 v42122 v42250 v41257 v41964 v42\
    484 v42607;v32626 v37081 v39167 v40928 v37242 v37362 v41204 v41295 v41142 v41921 v42121 v4224\
    9 v41260 v41962 v42483 v42606;v07718 v10435 v12845 v13646;v24766 v25819 v27785 v27875 v25901 v\
    25947 v29212 v29290 v33112 v33220 v35758 v35790 v33154 v33298 v36004 v36051"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v20697/m9040 v24017/m9043 v30069/m9046 v34196/m9047 v30069/m9048 v34196/m904\
      9 v41356/m9051 v41976/m9053 v35514/m9054 v44977/m9057 v41663/m9060 v45457/m9061 v41663/m\
      9062 v45457/m9063 v46395/m9065 v46575/m9067;v20698/m9041 v24019/m9044 v30070/m9046 v3419\
      8/m9047 v30092/m9048 v34211/m9049 v41359/m9050 v41978/m9052 v35507/m9055 v44967/m9058 v4\
      1639/m9060 v45458/m9061 v41674/m9062 v45472/m9063 v46397/m9064 v46577/m9066;v20700/m904\
      0 v24021/m9043 v30073/m9046 v34201/m9047 v30093/m9048 v34212/m9049 v41361/m9050 v41984/m\
      9052 v35517/m9054 v44981/m9057 v41667/m9060 v45465/m9061 v41676/m9062 v45475/m9063 v4640\
      2/m9064 v46579/m9066;v20701/m9041 v24022/m9044 v30074/m9046 v34202/m9047 v30096/m9048 v3\
      4215/m9049 v41363/m9050 v41988/m9052 v35515/m9055 v44979/m9058 v41665/m9060 v45467/m906\
      1 v41678/m9062 v45481/m9063 v46406/m9064 v46582/m9066;v10361/m9020 v13468/m9023 v14657/m\
      9030 v14778/m9036;v26087/m9072 v26197/m9076 v29707/m9084 v29773/m9090 v26305/m9096 v2636\
      5/m9107 v29998/m9112 v30041/m9118 v33332/m9124 v33433/m9132 v36147/m9146 v36181/m9153 v3\
      3370/m9161 v33511/m9166 v36259/m9173 v36300/m9180;v10394/m9020 v13515/m9023 v14674/m903\
      2 v14750/m9036;v26072/m9072 v26182/m9076 v29704/m9084 v29770/m9090 v26294/m9097 v26348/m\
      9107 v29993/m9112 v30036/m9118 v33311/m9124 v33391/m9132 v36143/m9146 v36177/m9153 v3334\
      9/m9161 v33469/m9166 v36255/m9173 v36296/m9180;v10328/m9020 v13487/m9023 v14669/m9031 v1\
      4757/m9036;v26064/m9072 v26174/m9076 v29703/m9084 v29769/m9090 v26286/m9096 v26340/m910\
      7 v29994/m9112 v30037/m9118 v33319/m9124 v33400/m9132 v36144/m9146 v36178/m9153 v33357/m\
      9161 v33478/m9166 v36256/m9173 v36297/m9180;v26079/m9072 v26189/m9076 v29705/m9084 v2977\
      1/m9090 v26299/m9097 v26355/m9107 v29995/m9112 v30038/m9118 v33325/m9124 v33408/m9132 v3\
      6144/m9147 v36178/m9154 v33363/m9161 v33486/m9166 v36256/m9174 v36297/m9181;v28458/m907\
      3 v37038/m9080 v31392/m9085 v38797/m9092 v37214/m9098 v37297/m9108 v40969/m9114 v41023/m\
      9120 v33330/m9125 v41139/m9136 v33575/m9148 v41171/m9156 v40987/m9163 v41248/m9167 v4157\
      5/m9176 v41682/m9182;v28465/m9073 v37050/m9080 v31395/m9085 v38806/m9092 v37219/m9099 v3\
      7302/m9108 v40970/m9114 v41024/m9120 v33311/m9126 v41128/m9135 v33535/m9148 v41159/m915\
      5 v40983/m9162 v41247/m9167 v41574/m9176 v41681/m9182;v28445/m9073 v37041/m9079 v31384/m\
      9085 v38800/m9092 v37211/m9100 v37276/m9108 v40966/m9114 v41020/m9120 v33326/m9125 v4114\
      0/m9136 v33570/m9148 v41173/m9156 v40989/m9163 v41246/m9167 v41573/m9176 v41680/m9182;v2\
      8466/m9073 v37048/m9080 v31396/m9085 v38805/m9092 v37217/m9101 v37284/m9108 v40965/m911\
      4 v41019/m9120 v33325/m9126 v41127/m9136 v33552/m9148 v41158/m9156 v40988/m9163 v41245/m\
      9167 v41572/m9176 v41679/m9182;v32615/m9074 v37069/m9081 v39154/m9087 v40929/m9094 v3723\
      9/m9102 v37375/m9109 v41205/m9116 v41296/m9121 v41139/m9127 v41923/m9142 v42120/m9150 v4\
      2252/m9158 v41248/m9164 v41971/m9169 v42486/m9178 v42609/m9183;v32623/m9074 v37059/m908\
      2 v39165/m9087 v40926/m9094 v37228/m9105 v37324/m9109 v41201/m9116 v41292/m9121 v41140/m\
      9129 v41918/m9139 v42119/m9150 v42248/m9158 v41235/m9164 v41957/m9168 v42482/m9178 v4260\
      5/m9183;v32624/m9074 v37083/m9081 v39163/m9087 v40930/m9094 v37244/m9103 v37380/m9109 v4\
      1206/m9116 v41297/m9121 v41140/m9128 v41922/m9138 v42099/m9149 v42251/m9158 v41253/m916\
      4 v41972/m9169 v42485/m9178 v42608/m9183;v32591/m9074 v37067/m9082 v39137/m9087 v40927/m\
      9094 v37236/m9104 v37354/m9109 v41203/m9116 v41294/m9121 v41132/m9127 v41922/m9142 v4212\
      2/m9150 v42250/m9158 v41257/m9164 v41964/m9168 v42484/m9178 v42607/m9183;v32626/m9074 v3\
      7081/m9082 v39167/m9087 v40928/m9094 v37242/m9105 v37362/m9109 v41204/m9116 v41295/m912\
      1 v41142/m9129 v41921/m9142 v42121/m9149 v42249/m9158 v41260/m9164 v41962/m9169 v42483/m\
      9178 v42606/m9183;v07718/m9021 v10435/m9024 v12845/m9033 v13646/m9038;v24766/m9075 v2581\
      9/m9083 v27785/m9088 v27875/m9095 v25901/m9106 v25947/m9110 v29212/m9117 v29290/m9122 v3\
      3112/m9131 v33220/m9143 v35758/m9151 v35790/m9159 v33154/m9165 v33298/m9170 v36004/m917\
      9 v36051/m9184"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 34) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 22, Row012From000Claim (indexAfter (n := 34) 12 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row012From000Test (indexAfter (n := 34) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 34, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 34) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v20705 v24033 v30101 v34232 v30101 v34232 v41375 v41990 v35506 v44969 v4164\
      1 v45484 v41641 v45484 v46409 v46584;v20706 v24034 v30111 v34243 v30102 v34233 v41377 v4\
      1996 v35510 v44971 v41686 v45501 v41643 v45487 v46414 v46587;v20708 v24036 v30112 v3424\
      4 v30105 v34236 v41379 v42000 v35509 v44972 v41684 v45503 v41645 v45493 v46418 v46592;v1\
      0368 v13529 v14663 v14868;v26092 v26202 v29749 v29815 v26308 v26377 v30021 v30064 v3331\
      4 v33418 v36158 v36211 v33352 v33496 v36275 v36338;v10407 v13595 v14682 v14843;v26073 v2\
      6183 v29741 v29807 v26295 v26351 v30012 v30055 v33308 v33388 v36156 v36200 v33346 v3346\
      6 v36273 v36327;v10335 v13540 v14673 v14811;v26065 v26175 v29736 v29802 v26287 v26343 v3\
      0005 v30048 v33309 v33397 v36157 v36205 v33347 v33475 v36274 v36332;v26080 v26190 v2974\
      5 v29811 v26300 v26358 v30017 v30060 v33310 v33405 v36157 v36205 v33348 v33483 v36274 v3\
      6332;v28459 v37039 v31399 v38808 v37213 v37299 v40985 v41062 v33331 v41134 v33579 v4118\
      1 v40974 v41218 v41579 v41712;v28469 v37054 v31401 v38822 v37218 v37304 v40984 v41063 v3\
      3313 v41133 v33537 v41164 v40973 v41217 v41578 v41711;v28446 v37042 v31386 v38810 v3721\
      2 v37278 v40983 v41056 v33327 v41132 v33572 v41183 v40975 v41216 v41581 v41710;v28470 v3\
      7053 v31404 v38821 v37218 v37286 v40982 v41051 v33327 v41131 v33554 v41162 v40975 v4121\
      5 v41580 v41709;v32616 v37070 v39155 v40947 v37238 v37377 v41256 v41347 v41129 v41912 v4\
      2128 v42264 v41213 v41937 v42491 v42643;v32628 v37060 v39171 v40941 v37229 v37326 v4123\
      4 v41325 v41127 v41909 v42127 v42260 v41211 v41934 v42489 v42639;v32629 v37084 v39169 v4\
      0951 v37243 v37382 v41259 v41350 v41130 v41913 v42100 v42263 v41214 v41938 v42490 v42642\
      \x3bv32592 v37068 v39138 v40946 v37237 v37356 v41247 v41338 v41131 v41910 v42129 v42262 \
      v41215 v41935 v42493 v42641;v32631 v37082 v39173 v40950 v37243 v37364 v41252 v41343 v411\
      32 v41910 v42122 v42261 v41216 v41935 v42492 v42640;v07756 v10540 v12889 v13733;v24774 v\
      25824 v27798 v27920 v25906 v25950 v29264 v29342 v33094 v33205 v35762 v35820 v33136 v3328\
      3 v36026 v36089"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v20705/m9040 v24033/m9043 v30101/m9046 v34232/m9047 v30101/m9048 v34232/m9049 v41\
    375/m9051 v41990/m9053 v35506/m9054 v44969/m9057 v41641/m9060 v45484/m9061 v41641/m9062 v45484\
    /m9063 v46409/m9065 v46584/m9067;v20706/m9042 v24034/m9045 v30111/m9046 v34243/m9047 v30102/m9\
    048 v34233/m9049 v41377/m9050 v41996/m9052 v35510/m9056 v44971/m9059 v41686/m9060 v45501/m906\
    1 v41643/m9062 v45487/m9063 v46414/m9064 v46587/m9069;v20708/m9040 v24036/m9043 v30112/m9046 v\
    34244/m9047 v30105/m9048 v34236/m9049 v41379/m9050 v42000/m9052 v35509/m9054 v44972/m9057 v416\
    84/m9060 v45503/m9061 v41645/m9062 v45493/m9063 v46418/m9064 v46592/m9066;v10368/m9020 v13529/\
    m9023 v14663/m9030 v14868/m9037;v26092/m9072 v26202/m9076 v29749/m9084 v29815/m9090 v26308/m90\
    96 v26377/m9107 v30021/m9113 v30064/m9119 v33314/m9123 v33418/m9132 v36158/m9144 v36211/m9153 \
    v33352/m9160 v33496/m9166 v36275/m9171 v36338/m9180;v10407/m9019 v13595/m9023 v14682/m9026 v14\
    843/m9037;v26073/m9072 v26183/m9076 v29741/m9084 v29807/m9090 v26295/m9096 v26351/m9107 v30012\
    /m9113 v30055/m9119 v33308/m9124 v33388/m9132 v36156/m9146 v36200/m9153 v33346/m9160 v33466/m9\
    166 v36273/m9171 v36327/m9180;v10335/m9020 v13540/m9022 v14673/m9029 v14811/m9037;v26065/m907\
    2 v26175/m9076 v29736/m9084 v29802/m9090 v26287/m9096 v26343/m9107 v30005/m9113 v30048/m9119 v\
    33309/m9123 v33397/m9132 v36157/m9144 v36205/m9153 v33347/m9160 v33475/m9166 v36274/m9171 v363\
    32/m9180;v26080/m9072 v26190/m9076 v29745/m9084 v29811/m9090 v26300/m9096 v26358/m9107 v30017/\
    m9113 v30060/m9119 v33310/m9123 v33405/m9132 v36157/m9145 v36205/m9154 v33348/m9160 v33483/m91\
    66 v36274/m9172 v36332/m9181;v28459/m9073 v37039/m9080 v31399/m9085 v38808/m9092 v37213/m9098 \
    v37299/m9108 v40985/m9115 v41062/m9120 v33331/m9125 v41134/m9134 v33579/m9148 v41181/m9156 v40\
    974/m9162 v41218/m9167 v41579/m9175 v41712/m9182;v28469/m9073 v37054/m9080 v31401/m9086 v38822\
    /m9092 v37218/m9099 v37304/m9108 v40984/m9115 v41063/m9120 v33313/m9126 v41133/m9135 v33537/m9\
    148 v41164/m9155 v40973/m9162 v41217/m9167 v41578/m9175 v41711/m9182;v28446/m9073 v37042/m907\
    9 v31386/m9085 v38810/m9091 v37212/m9100 v37278/m9108 v40983/m9115 v41056/m9120 v33327/m9125 v\
    41132/m9134 v33572/m9148 v41183/m9156 v40975/m9162 v41216/m9167 v41581/m9175 v41710/m9182;v284\
    70/m9073 v37053/m9080 v31404/m9085 v38821/m9092 v37218/m9100 v37286/m9108 v40982/m9115 v41051/\
    m9120 v33327/m9126 v41131/m9136 v33554/m9148 v41162/m9156 v40975/m9163 v41215/m9167 v41580/m91\
    75 v41709/m9182;v32616/m9074 v37070/m9081 v39155/m9087 v40947/m9093 v37238/m9102 v37377/m9109 \
    v41256/m9116 v41347/m9121 v41129/m9129 v41912/m9139 v42128/m9150 v42264/m9158 v41213/m9164 v41\
    937/m9168 v42491/m9177 v42643/m9183;v32628/m9074 v37060/m9082 v39171/m9087 v40941/m9094 v37229\
    /m9103 v37326/m9109 v41234/m9116 v41325/m9121 v41127/m9129 v41909/m9139 v42127/m9150 v42260/m9\
    158 v41211/m9164 v41934/m9168 v42489/m9177 v42639/m9183;v32629/m9074 v37084/m9081 v39169/m908\
    7 v40951/m9093 v37243/m9103 v37382/m9109 v41259/m9116 v41350/m9121 v41130/m9129 v41913/m9139 v\
    42100/m9149 v42263/m9158 v41214/m9164 v41938/m9168 v42490/m9177 v42642/m9183;v32592/m9074 v370\
    68/m9082 v39138/m9087 v40946/m9094 v37237/m9104 v37356/m9109 v41247/m9116 v41338/m9121 v41131/\
    m9129 v41910/m9139 v42129/m9149 v42262/m9158 v41215/m9164 v41935/m9168 v42493/m9177 v42641/m91\
    83;v32631/m9074 v37082/m9082 v39173/m9087 v40950/m9094 v37243/m9104 v37364/m9109 v41252/m9116 \
    v41343/m9121 v41132/m9129 v41910/m9141 v42122/m9149 v42261/m9158 v41216/m9164 v41935/m9169 v42\
    492/m9177 v42640/m9183;v07756/m9021 v10540/m9024 v12889/m9033 v13733/m9038;v24774/m9075 v25824\
    /m9083 v27798/m9088 v27920/m9095 v25906/m9106 v25950/m9110 v29264/m9117 v29342/m9122 v33094/m9\
    131 v33205/m9143 v35762/m9151 v35820/m9159 v33136/m9165 v33283/m9170 v36026/m9179 v36089/m9184"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 34) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 21, Row013From000Claim (indexAfter (n := 34) 13 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row013From000Test (indexAfter (n := 34) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 34, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 34) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows008From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v20711 v24040 v30118 v34251 v30118 v34251 v41385 v42015 v35527 v44999 v4170\
      1 v45528 v41701 v45528 v46429 v46589;v20712 v24041 v30119 v34252 v30126 v34260 v41387 v4\
      2019 v35523 v44993 v41693 v45530 v41708 v45549 v46433 v46593;v10289 v13486 v14671 v14856\
      \x3bv26097 v26207 v29716 v29782 v26310 v26370 v30014 v30057 v33334 v33438 v36153 v36197 \
      v33372 v33516 v36266 v36318;v10301 v13514 v14682 v14836;v26075 v26185 v29713 v29779 v262\
      95 v26349 v30010 v30053 v33313 v33393 v36150 v36191 v33351 v33471 v36263 v36312;v10283 v\
      13467 v14662 v14800;v26067 v26177 v29712 v29778 v26289 v26341 v30002 v30045 v33321 v3340\
      2 v36151 v36192 v33359 v33480 v36264 v36313;v26082 v26192 v29714 v29780 v26300 v26356 v3\
      0011 v30054 v33327 v33410 v36152 v36193 v33365 v33488 v36265 v36314;v28436 v37041 v3137\
      9 v38800 v37212 v37298 v40975 v41040 v33311 v41140 v33560 v41173 v40983 v41253 v41581 v4\
      1691;v28439 v37048 v31379 v38805 v37218 v37303 v40975 v41041 v33308 v41127 v33532 v4115\
      8 v40982 v41252 v41580 v41690;v28434 v37038 v31377 v38797 v37213 v37277 v40974 v41037 v3\
      3307 v41139 v33558 v41171 v40985 v41251 v41579 v41689;v28440 v37050 v31380 v38806 v3721\
      8 v37285 v40973 v41036 v33310 v41128 v33549 v41159 v40984 v41250 v41578 v41688;v32599 v3\
      7067 v39126 v40927 v37237 v37376 v41215 v41306 v41128 v41922 v42113 v42250 v41247 v4197\
      2 v42493 v42619;v32602 v37059 v39131 v40926 v37229 v37325 v41211 v41302 v41130 v41918 v4\
      2112 v42248 v41234 v41958 v42489 v42615;v32603 v37081 v39129 v40928 v37243 v37381 v4121\
      6 v41307 v41127 v41921 v42093 v42249 v41252 v41974 v42492 v42618;v32588 v37069 v39124 v4\
      0929 v37238 v37355 v41213 v41304 v41126 v41923 v42115 v42252 v41256 v41965 v42491 v42617\
      \x3bv32605 v37083 v39133 v40930 v37243 v37363 v41214 v41305 v41132 v41922 v42114 v42251 \
      v41259 v41963 v42490 v42616;v07763 v10589 v12937 v13745;v24776 v25829 v27793 v27894 v259\
      11 v25952 v29222 v29300 v33117 v33225 v35763 v35806 v33159 v33303 v36017 v36069"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v20711/m9040 v24040/m9043 v30118/m9046 v34251/m9047 v30118/m9048 v34251/m9049 v4\
    1385/m9051 v42015/m9053 v35527/m9054 v44999/m9057 v41701/m9060 v45528/m9061 v41701/m9062 v4552\
    8/m9063 v46429/m9065 v46589/m9069;v20712/m9041 v24041/m9044 v30119/m9046 v34252/m9047 v30126/m\
    9048 v34260/m9049 v41387/m9050 v42019/m9052 v35523/m9055 v44993/m9058 v41693/m9060 v45530/m906\
    1 v41708/m9062 v45549/m9063 v46433/m9064 v46593/m9068;v10289/m9019 v13486/m9022 v14671/m9025 v\
    14856/m9036;v26097/m9072 v26207/m9076 v29716/m9084 v29782/m9090 v26310/m9097 v26370/m9107 v300\
    14/m9112 v30057/m9118 v33334/m9124 v33438/m9132 v36153/m9146 v36197/m9153 v33372/m9160 v33516/\
    m9166 v36266/m9171 v36318/m9180;v10301/m9019 v13514/m9022 v14682/m9025 v14836/m9036;v26075/m90\
    72 v26185/m9076 v29713/m9084 v29779/m9090 v26295/m9097 v26349/m9107 v30010/m9112 v30053/m9118 \
    v33313/m9124 v33393/m9132 v36150/m9146 v36191/m9153 v33351/m9161 v33471/m9166 v36263/m9173 v36\
    312/m9180;v10283/m9020 v13467/m9022 v14662/m9029 v14800/m9037;v26067/m9072 v26177/m9076 v29712\
    /m9084 v29778/m9090 v26289/m9096 v26341/m9107 v30002/m9113 v30045/m9119 v33321/m9124 v33402/m9\
    132 v36151/m9146 v36192/m9153 v33359/m9161 v33480/m9166 v36264/m9173 v36313/m9180;v26082/m907\
    2 v26192/m9076 v29714/m9084 v29780/m9090 v26300/m9097 v26356/m9107 v30011/m9112 v30054/m9118 v\
    33327/m9124 v33410/m9132 v36152/m9146 v36193/m9153 v33365/m9161 v33488/m9166 v36265/m9173 v363\
    14/m9180;v28436/m9073 v37041/m9080 v31379/m9085 v38800/m9091 v37212/m9098 v37298/m9108 v40975/\
    m9114 v41040/m9120 v33311/m9125 v41140/m9135 v33560/m9148 v41173/m9155 v40983/m9163 v41253/m91\
    67 v41581/m9176 v41691/m9182;v28439/m9073 v37048/m9079 v31379/m9086 v38805/m9091 v37218/m9098 \
    v37303/m9108 v40975/m9115 v41041/m9120 v33308/m9125 v41127/m9135 v33532/m9148 v41158/m9155 v40\
    982/m9163 v41252/m9167 v41580/m9176 v41690/m9182;v28434/m9073 v37038/m9079 v31377/m9085 v38797\
    /m9091 v37213/m9100 v37277/m9108 v40974/m9114 v41037/m9120 v33307/m9125 v41139/m9135 v33558/m9\
    148 v41171/m9155 v40985/m9163 v41251/m9167 v41579/m9176 v41689/m9182;v28440/m9073 v37050/m907\
    9 v31380/m9086 v38806/m9091 v37218/m9101 v37285/m9108 v40973/m9114 v41036/m9120 v33310/m9125 v\
    41128/m9136 v33549/m9148 v41159/m9156 v40984/m9163 v41250/m9167 v41578/m9176 v41688/m9182;v325\
    99/m9074 v37067/m9081 v39126/m9087 v40927/m9093 v37237/m9102 v37376/m9109 v41215/m9116 v41306/\
    m9121 v41128/m9128 v41922/m9140 v42113/m9150 v42250/m9157 v41247/m9164 v41972/m9168 v42493/m91\
    78 v42619/m9183;v32602/m9074 v37059/m9081 v39131/m9087 v40926/m9093 v37229/m9102 v37325/m9109 \
    v41211/m9116 v41302/m9121 v41130/m9128 v41918/m9137 v42112/m9150 v42248/m9157 v41234/m9164 v41\
    958/m9168 v42489/m9178 v42615/m9183;v32603/m9074 v37081/m9081 v39129/m9087 v40928/m9093 v37243\
    /m9102 v37381/m9109 v41216/m9116 v41307/m9121 v41127/m9128 v41921/m9140 v42093/m9149 v42249/m9\
    157 v41252/m9164 v41974/m9169 v42492/m9178 v42618/m9183;v32588/m9074 v37069/m9082 v39124/m908\
    7 v40929/m9093 v37238/m9104 v37355/m9109 v41213/m9116 v41304/m9121 v41126/m9127 v41923/m9140 v\
    42115/m9150 v42252/m9157 v41256/m9164 v41965/m9168 v42491/m9178 v42617/m9183;v32605/m9074 v370\
    83/m9082 v39133/m9087 v40930/m9093 v37243/m9105 v37363/m9109 v41214/m9116 v41305/m9121 v41132/\
    m9128 v41922/m9141 v42114/m9150 v42251/m9157 v41259/m9164 v41963/m9169 v42490/m9178 v42616/m91\
    83;v07763/m9021 v10589/m9024 v12937/m9033 v13745/m9039;v24776/m9075 v25829/m9083 v27793/m9089 \
    v27894/m9095 v25911/m9106 v25952/m9111 v29222/m9117 v29300/m9122 v33117/m9131 v33225/m9143 v35\
    763/m9151 v35806/m9159 v33159/m9165 v33303/m9170 v36017/m9179 v36069/m9184"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 34) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 20, Row014From000Claim (indexAfter (n := 34) 14 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row014From000Test (indexAfter (n := 34) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 34, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 34) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v20716 v24046 v30131 v34266 v30131 v34266 v41393 v42031 v35522 v44994 v416\
      95 v45556 v41695 v45556 v46448 v46599;v10320 v13541 v14667 v14879;v26099 v26209 v29752 v\
      29818 v26314 v26380 v30023 v30066 v33322 v33424 v36163 v36214 v33360 v33502 v36280 v3634\
      1;v10334 v13594 v14672 v14857;v26077 v26187 v29743 v29809 v26297 v26353 v30014 v30057 v3\
      3309 v33389 v36157 v36201 v33347 v33467 v36274 v36328;v10315 v13528 v14656 v14825;v2606\
      9 v26179 v29738 v29804 v26291 v26345 v30007 v30050 v33317 v33398 v36161 v36206 v33355 v3\
      3476 v36278 v36333;v26084 v26194 v29747 v29813 v26302 v26360 v30019 v30062 v33318 v3340\
      6 v36162 v36207 v33356 v33484 v36279 v36334;v28451 v37042 v31388 v38810 v37211 v37300 v4\
      0989 v41065 v33319 v41132 v33566 v41183 v40966 v41227 v41573 v41717;v28454 v37053 v3138\
      5 v38821 v37217 v37305 v40988 v41066 v33309 v41131 v33533 v41162 v40965 v41226 v41572 v4\
      1716;v28443 v37039 v31383 v38808 v37214 v37279 v40987 v41057 v33316 v41134 v33564 v4118\
      1 v40969 v41225 v41575 v41715;v28455 v37054 v31386 v38822 v37219 v37287 v40983 v41052 v3\
      3318 v41133 v33550 v41164 v40970 v41224 v41574 v41714;v32607 v37068 v39145 v40946 v3723\
      6 v37378 v41257 v41348 v41123 v41910 v42125 v42262 v41203 v41946 v42484 v42649;v32610 v3\
      7060 v39150 v40941 v37228 v37327 v41235 v41326 v41123 v41909 v42125 v42260 v41201 v4194\
      1 v42482 v42645;v32611 v37082 v39148 v40950 v37242 v37383 v41260 v41351 v41123 v41910 v4\
      2094 v42261 v41204 v41947 v42483 v42648;v32589 v37070 v39135 v40947 v37239 v37357 v4124\
      8 v41339 v41122 v41912 v42124 v42264 v41205 v41943 v42486 v42647;v32613 v37084 v39152 v4\
      0951 v37244 v37365 v41253 v41344 v41124 v41913 v42117 v42263 v41206 v41944 v42485 v42646\
      \x3bv07769 v10617 v12949 v13799;v24777 v25831 v27807 v27927 v25913 v25956 v29267 v29345 \
      v33102 v33211 v35764 v35823 v33144 v33289 v36031 v36092"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v20716/m9040 v24046/m9043 v30131/m9046 v34266/m9047 v30131/m9048 v34266/m9049 v\
    41393/m9051 v42031/m9053 v35522/m9054 v44994/m9057 v41695/m9060 v45556/m9061 v41695/m9062 v455\
    56/m9063 v46448/m9065 v46599/m9067;v10320/m9019 v13541/m9023 v14667/m9025 v14879/m9036;v26099/\
    m9072 v26209/m9076 v29752/m9084 v29818/m9090 v26314/m9096 v26380/m9107 v30023/m9112 v30066/m91\
    18 v33322/m9123 v33424/m9132 v36163/m9144 v36214/m9153 v33360/m9160 v33502/m9166 v36280/m9171 \
    v36341/m9180;v10334/m9019 v13594/m9022 v14672/m9028 v14857/m9037;v26077/m9072 v26187/m9076 v29\
    743/m9084 v29809/m9090 v26297/m9097 v26353/m9107 v30014/m9113 v30057/m9119 v33309/m9124 v33389\
    /m9132 v36157/m9146 v36201/m9153 v33347/m9161 v33467/m9166 v36274/m9173 v36328/m9180;v10315/m9\
    019 v13528/m9022 v14656/m9027 v14825/m9037;v26069/m9072 v26179/m9076 v29738/m9084 v29804/m909\
    0 v26291/m9096 v26345/m9107 v30007/m9113 v30050/m9119 v33317/m9124 v33398/m9132 v36161/m9146 v\
    36206/m9153 v33355/m9160 v33476/m9166 v36278/m9171 v36333/m9180;v26084/m9072 v26194/m9076 v297\
    47/m9084 v29813/m9090 v26302/m9097 v26360/m9107 v30019/m9113 v30062/m9119 v33318/m9123 v33406/\
    m9132 v36162/m9147 v36207/m9154 v33356/m9160 v33484/m9166 v36279/m9171 v36334/m9181;v28451/m90\
    73 v37042/m9080 v31388/m9086 v38810/m9092 v37211/m9098 v37300/m9108 v40989/m9115 v41065/m9120 \
    v33319/m9125 v41132/m9133 v33566/m9148 v41183/m9155 v40966/m9162 v41227/m9167 v41573/m9175 v41\
    717/m9182;v28454/m9073 v37053/m9079 v31385/m9086 v38821/m9091 v37217/m9099 v37305/m9108 v40988\
    /m9115 v41066/m9120 v33309/m9126 v41131/m9135 v33533/m9148 v41162/m9155 v40965/m9162 v41226/m9\
    167 v41572/m9175 v41716/m9182;v28443/m9073 v37039/m9079 v31383/m9085 v38808/m9091 v37214/m910\
    0 v37279/m9108 v40987/m9115 v41057/m9120 v33316/m9125 v41134/m9133 v33564/m9148 v41181/m9155 v\
    40969/m9162 v41225/m9167 v41575/m9175 v41715/m9182;v28455/m9073 v37054/m9079 v31386/m9086 v388\
    22/m9091 v37219/m9101 v37287/m9108 v40983/m9114 v41052/m9120 v33318/m9125 v41133/m9136 v33550/\
    m9148 v41164/m9156 v40970/m9162 v41224/m9167 v41574/m9175 v41714/m9182;v32607/m9074 v37068/m90\
    81 v39145/m9087 v40946/m9093 v37236/m9102 v37378/m9109 v41257/m9116 v41348/m9121 v41123/m9127 \
    v41910/m9137 v42125/m9149 v42262/m9157 v41203/m9164 v41946/m9168 v42484/m9177 v42649/m9183;v32\
    610/m9074 v37060/m9081 v39150/m9087 v40941/m9093 v37228/m9103 v37327/m9109 v41235/m9116 v41326\
    /m9121 v41123/m9129 v41909/m9137 v42125/m9150 v42260/m9157 v41201/m9164 v41941/m9168 v42482/m9\
    177 v42645/m9183;v32611/m9074 v37082/m9081 v39148/m9087 v40950/m9093 v37242/m9103 v37383/m910\
    9 v41260/m9116 v41351/m9121 v41123/m9128 v41910/m9138 v42094/m9149 v42261/m9157 v41204/m9164 v\
    41947/m9168 v42483/m9177 v42648/m9183;v32589/m9074 v37070/m9082 v39135/m9087 v40947/m9094 v372\
    39/m9104 v37357/m9109 v41248/m9116 v41339/m9121 v41122/m9127 v41912/m9137 v42124/m9149 v42264/\
    m9157 v41205/m9164 v41943/m9168 v42486/m9177 v42647/m9183;v32613/m9074 v37084/m9082 v39152/m90\
    87 v40951/m9094 v37244/m9105 v37365/m9109 v41253/m9116 v41344/m9121 v41124/m9129 v41913/m9137 \
    v42117/m9149 v42263/m9157 v41206/m9164 v41944/m9168 v42485/m9177 v42646/m9183;v07769/m9021 v10\
    617/m9024 v12949/m9033 v13799/m9038;v24777/m9075 v25831/m9083 v27807/m9088 v27927/m9095 v25913\
    /m9106 v25956/m9110 v29267/m9117 v29345/m9122 v33102/m9131 v33211/m9143 v35764/m9151 v35823/m9\
    159 v33144/m9165 v33289/m9170 v36031/m9179 v36092/m9184"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 34) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 19, Row015From000Claim (indexAfter (n := 34) 15 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row015From000Test (indexAfter (n := 34) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 34, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 34) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows016From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v01378 v02159;v05047 v05392 v07473 v07563;v01317 v02078;v05004 v05252 v07436 v\
    07526;v01396 v02194;v05034 v05329 v07467 v07557;v05053 v05357 v07467 v07557;v05451 v06302 v082\
    77 v08766;v05423 v06267 v08242 v08724;v05456 v06316 v08294 v08801;v05462 v06323 v08287 v08794;\
    v05619 v06554 v08422 v09006;v05514 v06428 v08361 v08932;v05591 v06519 v08402 v08980;v05626 v06\
    568 v08435 v09025;v05633 v06575 v08428 v09018;v02519 v02784;v05482 v05684 v07626 v07710"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v01378/m8852 v02159/m8879;v05047/m8924 v05392/m8949 v07473/m8968 v07563/m8993;\
    v01317/m8853 v02078/m8880;v05004/m8924 v05252/m8949 v07436/m8968 v07526/m8993;v01396/m8853 v02\
    194/m8880;v05034/m8925 v05329/m8949 v07467/m8968 v07557/m8993;v05053/m8924 v05357/m8949 v07467\
    /m8970 v07557/m8995;v05451/m8926 v06302/m8950 v08277/m8971 v08766/m8996;v05423/m8926 v06267/m8\
    950 v08242/m8971 v08724/m8996;v05456/m8926 v06316/m8950 v08294/m8971 v08801/m8996;v05462/m892\
    7 v06323/m8950 v08287/m8971 v08794/m8996;v05619/m8928 v06554/m8951 v08422/m8974 v09006/m8998;v\
    05514/m8928 v06428/m8951 v08361/m8974 v08932/m8998;v05591/m8928 v06519/m8951 v08402/m8974 v089\
    80/m8998;v05626/m8928 v06568/m8951 v08435/m8974 v09025/m8998;v05633/m8928 v06575/m8951 v08428/\
    m8974 v09018/m8998;v02519/m8866 v02784/m8885;v05482/m8946 v05684/m8964 v07626/m9197 v07710/m91\
    98"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 34) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 18, Row016From000Claim (indexAfter (n := 34) 16 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row016From000Test (indexAfter (n := 34) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 34, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 34) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v16874 v16895 v17079 v17110 v17079 v17110 v17526 v17541 v24645 v24672 v24798 \
    v24853 v24798 v24853 v25330 v25359;v05022 v05378 v07437 v07527;v16865 v16886 v17075 v17106 v17\
    061 v17092 v17520 v17535 v24633 v24660 v24789 v24844 v24763 v24818 v25316 v25345;v05058 v0539\
    9 v07468 v07558;v16870 v16891 v17078 v17109 v17068 v17099 v17525 v17540 v24643 v24670 v24796 v\
    24851 v24784 v24839 v25328 v25357;v16873 v16894 v17078 v17109 v17072 v17103 v17525 v17540 v246\
    39 v24666 v24793 v24848 v24778 v24833 v25324 v25353;v17985 v18049 v18113 v18194 v18973 v19448 \
    v20063 v20102 v24645 v24798 v24672 v24853 v26078 v26616 v28187 v28253;v17980 v18046 v18110 v18\
    191 v18969 v19443 v20062 v20101 v24633 v24789 v24660 v24844 v26071 v26608 v28185 v28251;v1798\
    7 v18051 v18115 v18196 v18974 v19450 v20060 v20099 v24646 v24799 v24673 v24854 v26080 v26620 v\
    28182 v28248;v17988 v18050 v18114 v18195 v18975 v19451 v20056 v20095 v24639 v24793 v24666 v248\
    48 v26081 v26619 v28173 v28239;v18040 v18425 v18506 v18606 v19004 v19487 v20384 v20413 v25655 \
    v25810 v25810 v26476 v26133 v26682 v28954 v29000;v18029 v18413 v18499 v18599 v18989 v19469 v20\
    369 v20398 v25649 v25795 v25803 v26468 v26109 v26655 v28928 v28974;v18035 v18420 v18503 v1860\
    3 v19000 v19482 v20383 v20412 v25649 v25803 v25795 v26468 v26126 v26674 v28952 v28998;v18043 v\
    18427 v18508 v18608 v19005 v19489 v20381 v20410 v25658 v25815 v25816 v26480 v26135 v26686 v289\
    49 v28995;v18044 v18428 v18507 v18607 v19006 v19490 v20375 v20404 v25657 v25814 v25814 v26479 \
    v26136 v26685 v28937 v28983;v05482 v05684 v07626 v07710;v16911 v16932 v17134 v17165 v17134 v17\
    165 v17552 v17567 v24867 v24884 v24930 v24985 v24930 v24985 v25448 v25477"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v16874/m9204 v16895/m9214 v17079/m9224 v17110/m9232 v17079/m9240 v17110/\
      m9251 v17526/m9262 v17541/m9283 v24645/m9304 v24672/m9316 v24798/m9326 v24853/m9334 v247\
      98/m9342 v24853/m9350 v25330/m9357 v25359/m9372;v05022/m9185 v05378/m9189 v07437/m9193 v\
      07527/m9200;v16865/m9205 v16886/m9215 v17075/m9224 v17106/m9232 v17061/m9240 v17092/m925\
      1 v17520/m9264 v17535/m9285 v24633/m9305 v24660/m9317 v24789/m9326 v24844/m9334 v24763/m\
      9342 v24818/m9350 v25316/m9359 v25345/m9374;v05058/m9185 v05399/m9189 v07468/m9193 v0755\
      8/m9200;v16870/m9205 v16891/m9215 v17078/m9224 v17109/m9232 v17068/m9240 v17099/m9251 v1\
      7525/m9264 v17540/m9285 v24643/m9305 v24670/m9317 v24796/m9326 v24851/m9334 v24784/m934\
      2 v24839/m9350 v25328/m9359 v25357/m9374;v16873/m9205 v16894/m9215 v17078/m9225 v17109/m\
      9233 v17072/m9240 v17103/m9251 v17525/m9266 v17540/m9287 v24639/m9305 v24666/m9317 v2479\
      3/m9326 v24848/m9334 v24778/m9342 v24833/m9350 v25324/m9360 v25353/m9375;v17985/m9206 v1\
      8049/m9216 v18113/m9226 v18194/m9234 v18973/m9242 v19448/m9253 v20063/m9268 v20102/m928\
      9 v24645/m9307 v24798/m9318 v24672/m9328 v24853/m9335 v26078/m9343 v26616/m9351 v28187/m\
      9361 v28253/m9376;v17980/m9206 v18046/m9216 v18110/m9226 v18191/m9234 v18969/m9242 v1944\
      3/m9253 v20062/m9268 v20101/m9289 v24633/m9306 v24789/m9318 v24660/m9327 v24844/m9335 v2\
      6071/m9343 v26608/m9351 v28185/m9361 v28251/m9376;v17987/m9206 v18051/m9216 v18115/m922\
      6 v18196/m9234 v18974/m9242 v19450/m9253 v20060/m9268 v20099/m9289 v24646/m9307 v24799/m\
      9318 v24673/m9328 v24854/m9335 v26080/m9343 v26620/m9351 v28182/m9361 v28248/m9376;v1798\
      8/m9206 v18050/m9216 v18114/m9226 v18195/m9234 v18975/m9242 v19451/m9253 v20056/m9268 v2\
      0095/m9289 v24639/m9306 v24793/m9318 v24666/m9327 v24848/m9335 v26081/m9343 v26619/m935\
      1 v28173/m9361 v28239/m9376;v18040/m9210 v18425/m9219 v18506/m9228 v18606/m9236 v19004/m\
      9245 v19487/m9256 v20384/m9274 v20413/m9295 v25655/m9311 v25810/m9321 v25810/m9330 v2647\
      6/m9338 v26133/m9345 v26682/m9353 v28954/m9366 v29000/m9381;v18029/m9210 v18413/m9219 v1\
      8499/m9228 v18599/m9236 v18989/m9245 v19469/m9256 v20369/m9275 v20398/m9296 v25649/m931\
      1 v25795/m9321 v25803/m9330 v26468/m9338 v26109/m9345 v26655/m9353 v28928/m9367 v28974/m\
      9382;v18035/m9210 v18420/m9219 v18503/m9228 v18603/m9236 v19000/m9245 v19482/m9256 v2038\
      3/m9274 v20412/m9295 v25649/m9310 v25803/m9321 v25795/m9330 v26468/m9337 v26126/m9345 v2\
      6674/m9353 v28952/m9366 v28998/m9381;v18043/m9210 v18427/m9219 v18508/m9228 v18608/m923\
      6 v19005/m9245 v19489/m9256 v20381/m9275 v20410/m9296 v25658/m9311 v25815/m9321 v25816/m\
      9330 v26480/m9338 v26135/m9345 v26686/m9353 v28949/m9367 v28995/m9382;v18044/m9210 v1842\
      8/m9219 v18507/m9228 v18607/m9236 v19006/m9245 v19490/m9256 v20375/m9275 v20404/m9296 v2\
      5657/m9311 v25814/m9321 v25814/m9330 v26479/m9338 v26136/m9345 v26685/m9353 v28937/m936\
      7 v28983/m9382;v05482/m9187 v05684/m9190 v07626/m9194 v07710/m9201;v16911/m9212 v16932/m\
      9222 v17134/m9230 v17165/m9238 v17134/m9248 v17165/m9259 v17552/m9280 v17567/m9301 v2486\
      7/m9314 v24884/m9324 v24930/m9332 v24985/m9340 v24930/m9348 v24985/m9355 v25448/m9370 v2\
      5477/m9385"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 34) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 17, Row017From000Claim (indexAfter (n := 34) 17 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row017From000Test (indexAfter (n := 34) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 34, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 34) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows016From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v01299 v02059;v04997 v05245 v07424 v07514;v01359 v02141;v05028 v05322 v0743\
    1 v07521;v05033 v05350 v07431 v07521;v05424 v06225 v08244 v08675;v05418 v06218 v08237 v08668;v\
    05431 v06239 v08272 v08710;v05438 v06246 v08265 v08703;v05556 v06477 v08362 v08933;v05500 v064\
    14 v08348 v08919;v05549 v06470 v08355 v08926;v05563 v06491 v08390 v08968;v05570 v06498 v08383 \
    v08961;v02531 v02715;v05475 v05663 v07593 v07677"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v01299/m8852 v02059/m8879;v04997/m8924 v05245/m8949 v07424/m8968 v07514/m899\
    3;v01359/m8852 v02141/m8879;v05028/m8924 v05322/m8949 v07431/m8967 v07521/m8992;v05033/m8924 v\
    05350/m8949 v07431/m8969 v07521/m8994;v05424/m8927 v06225/m8950 v08244/m8972 v08675/m8996;v054\
    18/m8926 v06218/m8950 v08237/m8971 v08668/m8996;v05431/m8927 v06239/m8950 v08272/m8972 v08710/\
    m8996;v05438/m8927 v06246/m8950 v08265/m8972 v08703/m8996;v05556/m8928 v06477/m8951 v08362/m89\
    73 v08933/m8997;v05500/m8928 v06414/m8951 v08348/m8974 v08919/m8998;v05549/m8928 v06470/m8951 \
    v08355/m8973 v08926/m8997;v05563/m8928 v06491/m8951 v08390/m8973 v08968/m8997;v05570/m8928 v06\
    498/m8951 v08383/m8973 v08961/m8997;v02531/m8862 v02715/m8885;v05475/m8946 v05663/m8964 v07593\
    /m8989 v07677/m9011"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 34) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 16, Row018From000Claim (indexAfter (n := 34) 18 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row018From000Test (indexAfter (n := 34) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 34, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 34) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v16862 v16883 v17059 v17090 v17059 v17090 v17518 v17533 v24630 v24657 v2476\
    0 v24815 v24760 v24815 v25313 v25342;v05010 v05259 v07430 v07520;v16863 v16884 v17060 v17091 v\
    17065 v17096 v17519 v17534 v24632 v24659 v24762 v24817 v24781 v24836 v25315 v25344;v16864 v168\
    85 v17060 v17091 v17070 v17101 v17519 v17534 v24631 v24658 v24761 v24816 v24775 v24830 v25314 \
    v25343;v17977 v18024 v18088 v18161 v18964 v19437 v20039 v20078 v24633 v24763 v24660 v24818 v26\
    063 v26599 v28143 v28209;v17976 v18023 v18087 v18160 v18963 v19436 v20038 v20077 v24630 v2476\
    0 v24657 v24815 v26062 v26598 v28142 v28208;v17978 v18026 v18090 v18163 v18965 v19439 v20037 v\
    20076 v24634 v24764 v24661 v24819 v26065 v26603 v28141 v28207;v17978 v18025 v18089 v18162 v189\
    66 v19440 v20036 v20075 v24631 v24761 v24658 v24816 v26066 v26602 v28139 v28205;v18022 v18409 \
    v18473 v18564 v18995 v19476 v20369 v20398 v25643 v25786 v25786 v26461 v26118 v26665 v28928 v28\
    974;v18020 v18407 v18471 v18562 v18987 v19467 v20365 v20394 v25642 v25784 v25785 v26460 v2610\
    7 v26653 v28923 v28969;v18021 v18408 v18472 v18563 v18994 v19475 v20368 v20397 v25642 v25785 v\
    25784 v26460 v26117 v26664 v28927 v28973;v18025 v18410 v18475 v18566 v18996 v19478 v20367 v203\
    96 v25646 v25791 v25792 v26465 v26120 v26669 v28926 v28972;v18026 v18410 v18474 v18565 v18997 \
    v19479 v20366 v20395 v25645 v25790 v25790 v26464 v26121 v26668 v28924 v28970;v05447 v05579 v07\
    592 v07676;v16902 v16923 v17116 v17147 v17130 v17161 v17546 v17561 v24863 v24880 v24902 v2495\
    7 v24924 v24979 v25442 v25471"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v16862/m9204 v16883/m9214 v17059/m9224 v17090/m9232 v17059/m9240 v17090/m92\
    51 v17518/m9262 v17533/m9283 v24630/m9304 v24657/m9316 v24760/m9326 v24815/m9334 v24760/m9342 \
    v24815/m9350 v25313/m9357 v25342/m9372;v05010/m9185 v05259/m9189 v07430/m9192 v07520/m9199;v16\
    863/m9204 v16884/m9214 v17060/m9224 v17091/m9232 v17065/m9240 v17096/m9251 v17519/m9262 v17534\
    /m9283 v24632/m9304 v24659/m9316 v24762/m9326 v24817/m9334 v24781/m9342 v24836/m9350 v25315/m9\
    357 v25344/m9372;v16864/m9204 v16885/m9214 v17060/m9225 v17091/m9233 v17070/m9240 v17101/m925\
    1 v17519/m9265 v17534/m9286 v24631/m9304 v24658/m9316 v24761/m9326 v24816/m9334 v24775/m9342 v\
    24830/m9350 v25314/m9358 v25343/m9373;v17977/m9206 v18024/m9216 v18088/m9226 v18161/m9234 v189\
    64/m9242 v19437/m9253 v20039/m9268 v20078/m9289 v24633/m9307 v24763/m9318 v24660/m9328 v24818/\
    m9335 v26063/m9343 v26599/m9351 v28143/m9361 v28209/m9376;v17976/m9206 v18023/m9216 v18087/m92\
    26 v18160/m9234 v18963/m9242 v19436/m9253 v20038/m9268 v20077/m9289 v24630/m9307 v24760/m9318 \
    v24657/m9328 v24815/m9335 v26062/m9343 v26598/m9351 v28142/m9361 v28208/m9376;v17978/m9206 v18\
    026/m9216 v18090/m9226 v18163/m9234 v18965/m9242 v19439/m9253 v20037/m9268 v20076/m9289 v24634\
    /m9307 v24764/m9318 v24661/m9328 v24819/m9335 v26065/m9343 v26603/m9351 v28141/m9361 v28207/m9\
    376;v17978/m9207 v18025/m9216 v18089/m9226 v18162/m9234 v18966/m9242 v19440/m9253 v20036/m926\
    8 v20075/m9289 v24631/m9307 v24761/m9318 v24658/m9328 v24816/m9335 v26066/m9343 v26602/m9351 v\
    28139/m9361 v28205/m9376;v18022/m9210 v18409/m9219 v18473/m9228 v18564/m9236 v18995/m9245 v194\
    76/m9256 v20369/m9274 v20398/m9295 v25643/m9311 v25786/m9321 v25786/m9330 v26461/m9338 v26118/\
    m9345 v26665/m9353 v28928/m9366 v28974/m9381;v18020/m9210 v18407/m9219 v18471/m9228 v18562/m92\
    36 v18987/m9245 v19467/m9256 v20365/m9274 v20394/m9295 v25642/m9311 v25784/m9321 v25785/m9330 \
    v26460/m9338 v26107/m9345 v26653/m9353 v28923/m9366 v28969/m9381;v18021/m9210 v18408/m9219 v18\
    472/m9228 v18563/m9236 v18994/m9245 v19475/m9256 v20368/m9274 v20397/m9295 v25642/m9310 v25785\
    /m9321 v25784/m9330 v26460/m9337 v26117/m9345 v26664/m9353 v28927/m9366 v28973/m9381;v18025/m9\
    210 v18410/m9219 v18475/m9228 v18566/m9236 v18996/m9245 v19478/m9256 v20367/m9274 v20396/m929\
    5 v25646/m9311 v25791/m9321 v25792/m9330 v26465/m9338 v26120/m9345 v26669/m9353 v28926/m9366 v\
    28972/m9381;v18026/m9210 v18410/m9220 v18474/m9228 v18565/m9236 v18997/m9245 v19479/m9256 v203\
    66/m9274 v20395/m9295 v25645/m9311 v25790/m9321 v25790/m9330 v26464/m9338 v26121/m9345 v26668/\
    m9353 v28924/m9366 v28970/m9381;v05447/m9186 v05579/m9190 v07592/m9194 v07676/m9201;v16902/m92\
    12 v16923/m9222 v17116/m9230 v17147/m9238 v17130/m9248 v17161/m9259 v17546/m9280 v17561/m9301 \
    v24863/m9313 v24880/m9323 v24902/m9332 v24957/m9340 v24924/m9348 v24979/m9355 v25442/m9370 v25\
    471/m9385"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 34) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 15, Row019From000Claim (indexAfter (n := 34) 19 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row019From000Test (indexAfter (n := 34) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 34, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 34) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows016From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v01436 v02270;v05041 v05336 v07456 v07546;v05059 v05364 v07461 v07551;v054\
    61 v06330 v08289 v08787;v05437 v06295 v08263 v08745;v05473 v06379 v08330 v08885;v05487 v06393 \
    v08323 v08878;v05640 v06582 v08436 v09026;v05535 v06456 v08389 v08967;v05612 v06547 v08416 v09\
    000;v05661 v06631 v08476 v09086;v05675 v06645 v08462 v09072;v02543 v02770;v05488 v05677 v0762\
    2 v07706"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v01436/m8852 v02270/m8879;v05041/m8925 v05336/m8949 v07456/m8968 v07546/m8\
    993;v05059/m8925 v05364/m8949 v07461/m8970 v07551/m8995;v05461/m8926 v06330/m8950 v08289/m897\
    2 v08787/m8996;v05437/m8926 v06295/m8950 v08263/m8971 v08745/m8996;v05473/m8926 v06379/m8950 v\
    08330/m8972 v08885/m8996;v05487/m8926 v06393/m8950 v08323/m8971 v08878/m8996;v05640/m8928 v065\
    82/m8951 v08436/m8973 v09026/m8997;v05535/m8928 v06456/m8951 v08389/m8974 v08967/m8998;v05612/\
    m8928 v06547/m8951 v08416/m8973 v09000/m8997;v05661/m8928 v06631/m8951 v08476/m8974 v09086/m89\
    98;v05675/m8928 v06645/m8951 v08462/m8974 v09072/m8998;v02543/m8865 v02770/m8885;v05488/m8946 \
    v05677/m8964 v07622/m8989 v07706/m9011"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 34) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 14, Row020From000Claim (indexAfter (n := 34) 20 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row020From000Test (indexAfter (n := 34) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 34, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 34) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v16868 v16889 v17066 v17097 v17066 v17097 v17523 v17538 v24642 v24669 v24\
    783 v24838 v24783 v24838 v25327 v25356;v16869 v16890 v17067 v17098 v17071 v17102 v17524 v1753\
    9 v24638 v24665 v24782 v24837 v24777 v24832 v25323 v25352;v17982 v18037 v18101 v18182 v18976 v\
    19452 v20052 v20091 v24639 v24778 v24666 v24833 v26084 v26622 v28167 v28233;v17981 v18036 v181\
    00 v18181 v18972 v19447 v20051 v20090 v24631 v24775 v24658 v24830 v26077 v26614 v28166 v28232;\
    v17984 v18039 v18103 v18184 v18980 v19460 v20049 v20088 v24640 v24779 v24667 v24834 v26095 v26\
    644 v28165 v28231;v17983 v18038 v18102 v18183 v18983 v19463 v20048 v20087 v24637 v24776 v2466\
    4 v24831 v26099 v26640 v28163 v28229;v18041 v18422 v18488 v18588 v19007 v19491 v20381 v20410 v\
    25656 v25813 v25812 v26478 v26139 v26688 v28949 v28995;v18030 v18415 v18486 v18586 v18992 v194\
    73 v20367 v20396 v25651 v25798 v25805 v26472 v26115 v26661 v28926 v28972;v18036 v18421 v18487 \
    v18587 v19003 v19486 v20380 v20409 v25650 v25806 v25797 v26471 v26132 v26680 v28948 v28994;v18\
    047 v18424 v18490 v18590 v19011 v19499 v20378 v20407 v25663 v25830 v25827 v26492 v26150 v2671\
    0 v28947 v28993;v18048 v18423 v18489 v18589 v19014 v19502 v20373 v20402 v25661 v25829 v25825 v\
    26490 v26154 v26706 v28935 v28981;v05439 v05614 v07621 v07705;v16907 v16928 v17123 v17154 v171\
    33 v17164 v17551 v17566 v24866 v24883 v24915 v24970 v24927 v24982 v25446 v25475"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v16868/m9204 v16889/m9214 v17066/m9224 v17097/m9232 v17066/m9240 v17097/m\
    9251 v17523/m9262 v17538/m9283 v24642/m9304 v24669/m9316 v24783/m9326 v24838/m9334 v24783/m934\
    2 v24838/m9350 v25327/m9357 v25356/m9372;v16869/m9204 v16890/m9214 v17067/m9224 v17098/m9232 v\
    17071/m9240 v17102/m9251 v17524/m9263 v17539/m9284 v24638/m9305 v24665/m9317 v24782/m9326 v248\
    37/m9334 v24777/m9342 v24832/m9350 v25323/m9360 v25352/m9375;v17982/m9207 v18037/m9216 v18101/\
    m9226 v18182/m9234 v18976/m9242 v19452/m9253 v20052/m9268 v20091/m9289 v24639/m9307 v24778/m93\
    18 v24666/m9328 v24833/m9335 v26084/m9343 v26622/m9351 v28167/m9361 v28233/m9376;v17981/m9207 \
    v18036/m9216 v18100/m9226 v18181/m9234 v18972/m9242 v19447/m9253 v20051/m9268 v20090/m9289 v24\
    631/m9306 v24775/m9318 v24658/m9327 v24830/m9335 v26077/m9343 v26614/m9351 v28166/m9361 v28232\
    /m9376;v17984/m9207 v18039/m9216 v18103/m9226 v18184/m9234 v18980/m9242 v19460/m9253 v20049/m9\
    268 v20088/m9289 v24640/m9307 v24779/m9318 v24667/m9328 v24834/m9335 v26095/m9343 v26644/m935\
    1 v28165/m9361 v28231/m9376;v17983/m9207 v18038/m9216 v18102/m9226 v18183/m9234 v18983/m9242 v\
    19463/m9253 v20048/m9268 v20087/m9289 v24637/m9307 v24776/m9318 v24664/m9328 v24831/m9335 v260\
    99/m9343 v26640/m9351 v28163/m9361 v28229/m9376;v18041/m9210 v18422/m9220 v18488/m9228 v18588/\
    m9236 v19007/m9245 v19491/m9256 v20381/m9274 v20410/m9295 v25656/m9310 v25813/m9321 v25812/m93\
    30 v26478/m9337 v26139/m9345 v26688/m9353 v28949/m9366 v28995/m9381;v18030/m9210 v18415/m9219 \
    v18486/m9228 v18586/m9236 v18992/m9245 v19473/m9256 v20367/m9275 v20396/m9296 v25651/m9311 v25\
    798/m9321 v25805/m9330 v26472/m9338 v26115/m9345 v26661/m9353 v28926/m9367 v28972/m9382;v18036\
    /m9210 v18421/m9220 v18487/m9228 v18587/m9236 v19003/m9245 v19486/m9256 v20380/m9274 v20409/m9\
    295 v25650/m9310 v25806/m9321 v25797/m9330 v26471/m9337 v26132/m9345 v26680/m9353 v28948/m936\
    6 v28994/m9381;v18047/m9210 v18424/m9220 v18490/m9228 v18590/m9236 v19011/m9245 v19499/m9256 v\
    20378/m9274 v20407/m9295 v25663/m9310 v25830/m9321 v25827/m9330 v26492/m9337 v26150/m9345 v267\
    10/m9353 v28947/m9366 v28993/m9381;v18048/m9210 v18423/m9220 v18489/m9228 v18589/m9236 v19014/\
    m9245 v19502/m9256 v20373/m9275 v20402/m9296 v25661/m9310 v25829/m9321 v25825/m9330 v26490/m93\
    37 v26154/m9345 v26706/m9353 v28935/m9367 v28981/m9382;v05439/m9187 v05614/m9190 v07621/m9194 \
    v07705/m9201;v16907/m9212 v16928/m9222 v17123/m9230 v17154/m9238 v17133/m9248 v17164/m9259 v17\
    551/m9280 v17566/m9301 v24866/m9314 v24883/m9324 v24915/m9332 v24970/m9340 v24927/m9348 v24982\
    /m9355 v25446/m9370 v25475/m9385"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 34) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 13, Row021From000Claim (indexAfter (n := 34) 21 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row021From000Test (indexAfter (n := 34) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 34, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 34) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block056.Rows016From000

open EN.Certificate.ReplayGluingRows.Block056



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v16872 v16893 v17071 v17102 v17071 v17102 v17524 v17539 v24637 v24664 v2\
    4776 v24831 v24776 v24831 v25322 v25351;v17986 v18042 v18106 v18187 v18976 v19452 v20052 v2009\
    1 v24643 v24784 v24670 v24839 v26082 v26621 v28160 v28226;v17982 v18041 v18105 v18186 v18972 v\
    19447 v20051 v20090 v24632 v24781 v24659 v24836 v26075 v26613 v28159 v28225;v17988 v18044 v181\
    08 v18189 v18981 v19461 v20050 v20089 v24644 v24785 v24671 v24840 v26093 v26643 v28158 v28224;\
    v17987 v18043 v18107 v18188 v18983 v19463 v20048 v20087 v24638 v24782 v24665 v24837 v26097 v26\
    639 v28156 v28222;v18042 v18426 v18494 v18594 v19007 v19491 v20381 v20410 v25656 v25812 v2581\
    3 v26478 v26137 v26687 v28944 v28990;v18031 v18416 v18492 v18592 v18992 v19473 v20367 v20396 v\
    25650 v25797 v25806 v26471 v26113 v26660 v28925 v28971;v18037 v18422 v18493 v18593 v19003 v194\
    86 v20380 v20409 v25651 v25805 v25798 v26472 v26130 v26679 v28943 v28989;v18050 v18428 v18496 \
    v18596 v19012 v19500 v20379 v20408 v25662 v25826 v25831 v26491 v26148 v26709 v28942 v28988;v18\
    051 v18427 v18495 v18595 v19014 v19502 v20373 v20402 v25661 v25825 v25829 v26490 v26152 v2670\
    5 v28934 v28980;v05463 v05642 v07621 v07705;v16910 v16931 v17127 v17158 v17133 v17164 v17551 v\
    17566 v24862 v24879 v24909 v24964 v24920 v24975 v25436 v25465"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v16872/m9204 v16893/m9214 v17071/m9225 v17102/m9233 v17071/m9241 v17102/\
    m9252 v17524/m9267 v17539/m9288 v24637/m9304 v24664/m9316 v24776/m9326 v24831/m9334 v24776/m93\
    42 v24831/m9350 v25322/m9357 v25351/m9372;v17986/m9207 v18042/m9216 v18106/m9226 v18187/m9234 \
    v18976/m9243 v19452/m9254 v20052/m9269 v20091/m9290 v24643/m9307 v24784/m9318 v24670/m9328 v24\
    839/m9335 v26082/m9343 v26621/m9351 v28160/m9361 v28226/m9376;v17982/m9206 v18041/m9216 v18105\
    /m9226 v18186/m9234 v18972/m9243 v19447/m9254 v20051/m9269 v20090/m9290 v24632/m9306 v24781/m9\
    318 v24659/m9327 v24836/m9335 v26075/m9343 v26613/m9351 v28159/m9361 v28225/m9376;v17988/m920\
    7 v18044/m9216 v18108/m9226 v18189/m9234 v18981/m9242 v19461/m9253 v20050/m9269 v20089/m9290 v\
    24644/m9307 v24785/m9318 v24671/m9328 v24840/m9335 v26093/m9343 v26643/m9351 v28158/m9361 v282\
    24/m9376;v17987/m9207 v18043/m9216 v18107/m9226 v18188/m9234 v18983/m9243 v19463/m9254 v20048/\
    m9269 v20087/m9290 v24638/m9306 v24782/m9318 v24665/m9327 v24837/m9335 v26097/m9343 v26639/m93\
    51 v28156/m9361 v28222/m9376;v18042/m9210 v18426/m9220 v18494/m9228 v18594/m9236 v19007/m9246 \
    v19491/m9257 v20381/m9276 v20410/m9297 v25656/m9311 v25812/m9321 v25813/m9330 v26478/m9338 v26\
    137/m9345 v26687/m9353 v28944/m9366 v28990/m9381;v18031/m9210 v18416/m9219 v18492/m9228 v18592\
    /m9236 v18992/m9246 v19473/m9257 v20367/m9277 v20396/m9298 v25650/m9311 v25797/m9321 v25806/m9\
    330 v26471/m9338 v26113/m9345 v26660/m9353 v28925/m9367 v28971/m9382;v18037/m9210 v18422/m921\
    9 v18493/m9228 v18593/m9236 v19003/m9246 v19486/m9257 v20380/m9276 v20409/m9297 v25651/m9310 v\
    25805/m9321 v25798/m9330 v26472/m9337 v26130/m9345 v26679/m9353 v28943/m9366 v28989/m9381;v180\
    50/m9210 v18428/m9220 v18496/m9228 v18596/m9236 v19012/m9245 v19500/m9256 v20379/m9276 v20408/\
    m9297 v25662/m9311 v25826/m9321 v25831/m9330 v26491/m9338 v26148/m9345 v26709/m9353 v28942/m93\
    66 v28988/m9381;v18051/m9210 v18427/m9220 v18495/m9228 v18595/m9236 v19014/m9246 v19502/m9257 \
    v20373/m9277 v20402/m9298 v25661/m9311 v25825/m9321 v25829/m9330 v26490/m9338 v26152/m9345 v26\
    705/m9353 v28934/m9367 v28980/m9382;v05463/m9187 v05642/m9190 v07621/m9195 v07705/m9202;v16910\
    /m9212 v16931/m9222 v17127/m9230 v17158/m9238 v17133/m9249 v17164/m9260 v17551/m9281 v17566/m9\
    302 v24862/m9314 v24879/m9324 v24909/m9332 v24964/m9340 v24920/m9348 v24975/m9355 v25436/m937\
    0 v25465/m9385"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 34) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 12, Row022From000Claim (indexAfter (n := 34) 22 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row022From000Test (indexAfter (n := 34) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 34, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 34) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v18207 v18620 v19032 v19522 v19032 v19522 v20812 v20938 v25628 v25\
      847 v25999 v26737 v25999 v26737 v30309 v30756;v18202 v18614 v19019 v19507 v19026 v19515 \
      v20808 v20933 v25622 v25840 v25984 v26720 v25992 v26729 v30304 v30750;v18208 v18622 v190\
      37 v19528 v19034 v19525 v20814 v20941 v25629 v25850 v26005 v26743 v26003 v26741 v30311 v\
      30759;v18209 v18623 v19036 v19527 v19035 v19526 v20813 v20940 v25631 v25849 v26001 v2674\
      2 v26004 v26740 v30310 v30758;v18237 v18657 v19122 v19632 v19077 v19577 v20839 v20971 v2\
      5682 v25892 v26188 v26869 v26043 v26803 v30342 v30796;v18219 v18636 v19101 v19608 v1905\
      6 v19553 v20825 v20955 v25671 v25868 v26173 v26842 v26030 v26776 v30326 v30778;v18232 v1\
      8651 v19109 v19617 v19071 v19570 v20832 v20963 v25678 v25885 v26164 v26852 v26038 v2679\
      5 v30334 v30787;v18238 v18659 v19127 v19638 v19079 v19580 v20841 v20974 v25684 v25895 v2\
      6194 v26875 v26045 v26807 v30344 v30799;v18239 v18660 v19126 v19637 v19080 v19581 v2084\
      0 v20973 v25683 v25894 v26192 v26874 v26046 v26806 v30343 v30798;v09493 v09605 v09795 v1\
      0050;v18214 v18251 v20115 v20133 v18296 v18342 v20235 v20274 v24867 v24930 v28475 v2853\
      0 v24884 v24985 v28706 v28772"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v18207/m9208 v18620/m9217 v19032/m9227 v19522/m9235 v19032/m9244 v19522\
    /m9255 v20812/m9270 v20938/m9291 v25628/m9309 v25847/m9319 v25999/m9329 v26737/m9336 v25999/m9\
    344 v26737/m9352 v30309/m9362 v30756/m9377;v18202/m9208 v18614/m9217 v19019/m9227 v19507/m923\
    5 v19026/m9244 v19515/m9255 v20808/m9271 v20933/m9292 v25622/m9308 v25840/m9319 v25984/m9329 v\
    26720/m9336 v25992/m9344 v26729/m9352 v30304/m9363 v30750/m9378;v18208/m9209 v18622/m9218 v190\
    37/m9227 v19528/m9235 v19034/m9244 v19525/m9255 v20814/m9272 v20941/m9293 v25629/m9309 v25850/\
    m9320 v26005/m9329 v26743/m9336 v26003/m9344 v26741/m9352 v30311/m9364 v30759/m9379;v18209/m92\
    09 v18623/m9218 v19036/m9227 v19527/m9235 v19035/m9244 v19526/m9255 v20813/m9273 v20940/m9294 \
    v25631/m9308 v25849/m9320 v26001/m9329 v26742/m9336 v26004/m9344 v26740/m9352 v30310/m9365 v30\
    758/m9380;v18237/m9211 v18657/m9221 v19122/m9229 v19632/m9237 v19077/m9247 v19577/m9258 v20839\
    /m9278 v20971/m9299 v25682/m9312 v25892/m9322 v26188/m9331 v26869/m9339 v26043/m9346 v26803/m9\
    354 v30342/m9368 v30796/m9383;v18219/m9211 v18636/m9221 v19101/m9229 v19608/m9237 v19056/m924\
    7 v19553/m9258 v20825/m9278 v20955/m9299 v25671/m9312 v25868/m9322 v26173/m9331 v26842/m9339 v\
    26030/m9347 v26776/m9354 v30326/m9368 v30778/m9383;v18232/m9211 v18651/m9221 v19109/m9229 v196\
    17/m9237 v19071/m9247 v19570/m9258 v20832/m9279 v20963/m9300 v25678/m9312 v25885/m9322 v26164/\
    m9331 v26852/m9339 v26038/m9346 v26795/m9354 v30334/m9369 v30787/m9384;v18238/m9211 v18659/m92\
    21 v19127/m9229 v19638/m9237 v19079/m9247 v19580/m9258 v20841/m9278 v20974/m9299 v25684/m9312 \
    v25895/m9322 v26194/m9331 v26875/m9339 v26045/m9347 v26807/m9354 v30344/m9368 v30799/m9383;v18\
    239/m9211 v18660/m9221 v19126/m9229 v19637/m9237 v19080/m9247 v19581/m9258 v20840/m9279 v20973\
    /m9300 v25683/m9312 v25894/m9322 v26192/m9331 v26874/m9339 v26046/m9347 v26806/m9354 v30343/m9\
    369 v30798/m9384;v09493/m9188 v09605/m9191 v09795/m9196 v10050/m9203;v18214/m9213 v18251/m922\
    3 v20115/m9231 v20133/m9239 v18296/m9250 v18342/m9261 v20235/m9282 v20274/m9303 v24867/m9315 v\
    24930/m9325 v28475/m9333 v28530/m9341 v24884/m9349 v24985/m9356 v28706/m9371 v28772/m9386"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 34) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 11, Row023From000Claim (indexAfter (n := 34) 23 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row023From000Test (indexAfter (n := 34) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 34, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 34) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block056.Rows016From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block056 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block056



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block056.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block056.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block056.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block056.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block056.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block056.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block056.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block056.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block056
end
end
