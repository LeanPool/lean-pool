/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P002
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P006
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P008
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Replay.Keys.P009

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock022.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows032From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16071 v16630 v17175 v18764 v17175 v18764 v24997 v27354 v1\
    7484 v25240 v20277 v28778 v20277 v28778 v29821 v37407;v17187 v22381 v19281 v26358 v24999 v2863\
    0 v35063 v37364 v20292 v32400 v21214 v33632 v29825 v41030 v36187 v42186;v17169 v22360 v19269 v\
    26330 v24988 v28602 v35061 v37341 v20284 v32390 v21198 v33618 v29822 v41016 v36183 v42169;v171\
    89 v22382 v19283 v26360 v25002 v28631 v35064 v37365 v20294 v32397 v21212 v33628 v29830 v41032 \
    v36185 v42180;v17188 v22383 v19282 v26359 v25000 v28627 v35062 v37360 v20293 v32399 v21215 v33\
    631 v29826 v41027 v36186 v42182;v17181 v22368 v19276 v26347 v24989 v28592 v35054 v37320 v2029\
    1 v32382 v21206 v33609 v29823 v40995 v36175 v42148;v17175 v22375 v19262 v26339 v24997 v28619 v\
    35047 v37350 v20277 v32373 v21190 v33588 v29821 v41006 v36167 v42136;v16114 v17408 v17408 v198\
    29 v17577 v20571 v25503 v29529 v17577 v25503 v20571 v29529 v20694 v30086 v30086 v37721;v16110 \
    v17401 v17401 v19821 v17575 v20568 v25500 v29525 v17575 v25500 v20568 v29525 v20692 v30082 v30\
    082 v37718;v16114 v17407 v17408 v19828 v17576 v20569 v25501 v29526 v17577 v25502 v20571 v2952\
    8 v20693 v30083 v30084 v37719;v16110 v17394 v17401 v19813 v17569 v20552 v25482 v29494 v17575 v\
    25491 v20568 v29515 v20691 v30068 v30080 v37699;v01394;v05031 v07463 v09771 v10969;v18071 v188\
    39 v24643 v24796 v19048 v19222 v27781 v27812 v27455 v29672 v27772 v29747 v32131 v33107 v33327 \
    v33572;v01315;v05003 v07433 v09751 v10944;v18057 v18831 v24633 v24789 v19040 v19218 v27779 v27\
    810 v27446 v29668 v27765 v29738 v32129 v33101 v33321 v33567;v05052 v07464 v09783 v10955;v1806\
    9 v18834 v24639 v24793 v19022 v19204 v27764 v27795 v27460 v29667 v27777 v29743 v32135 v33093 v\
    33313 v33561;v18070 v18838 v24646 v24799 v19035 v19214 v27776 v27807 v27457 v29676 v27776 v297\
    52 v32134 v33117 v33334 v33582;v22093 v24784 v24784 v25328 v27488 v27803 v29732 v29935 v27488 \
    v29732 v27803 v29935 v32352 v33554 v33554 v34413;v22081 v24763 v24763 v25316 v27481 v27796 v29\
    717 v29923 v27481 v29717 v27796 v29923 v32346 v33546 v33546 v34408"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16071/m2946 v16630/m2949 v17175/m2951 v18764/m2953 v17175\
    /m2955 v18764/m2956 v24997/m2958 v27354/m2960 v17484/m2961 v25240/m2964 v20277/m2966 v28778/m2\
    968 v20277/m2969 v28778/m2970 v29821/m2972 v37407/m2975;v17187/m3246 v22381/m3259 v19281/m326\
    9 v26358/m3275 v24999/m3280 v28630/m3287 v35063/m3292 v37364/m3300 v20292/m3307 v32400/m3320 v\
    21214/m3330 v33632/m3336 v29825/m3341 v41030/m3348 v36187/m3352 v42186/m3360;v17169/m3246 v223\
    60/m3259 v19269/m3269 v26330/m3275 v24988/m3280 v28602/m3287 v35061/m3292 v37341/m3300 v20284/\
    m3307 v32390/m3320 v21198/m3330 v33618/m3336 v29822/m3341 v41016/m3348 v36183/m3352 v42169/m33\
    60;v17189/m3246 v22382/m3259 v19283/m3269 v26360/m3275 v25002/m3280 v28631/m3287 v35064/m3292 \
    v37365/m3300 v20294/m3307 v32397/m3320 v21212/m3330 v33628/m3336 v29830/m3341 v41032/m3348 v36\
    185/m3352 v42180/m3360;v17188/m3247 v22383/m3260 v19282/m3269 v26359/m3275 v25000/m3280 v28627\
    /m3287 v35062/m3292 v37360/m3300 v20293/m3308 v32399/m3321 v21215/m3330 v33631/m3336 v29826/m3\
    341 v41027/m3348 v36186/m3352 v42182/m3360;v17181/m3247 v22368/m3260 v19276/m3269 v26347/m327\
    5 v24989/m3281 v28592/m3287 v35054/m3292 v37320/m3300 v20291/m3308 v32382/m3321 v21206/m3330 v\
    33609/m3336 v29823/m3341 v40995/m3348 v36175/m3352 v42148/m3360;v17175/m3246 v22375/m3259 v192\
    62/m3269 v26339/m3275 v24997/m3281 v28619/m3287 v35047/m3292 v37350/m3300 v20277/m3307 v32373/\
    m3320 v21190/m3330 v33588/m3336 v29821/m3341 v41006/m3348 v36167/m3352 v42136/m3360;v16114/m32\
    51 v17408/m3264 v17408/m3272 v19829/m3277 v17577/m3283 v20571/m3289 v25503/m3296 v29529/m3303 \
    v17577/m3312 v25503/m3325 v20571/m3333 v29529/m3338 v20694/m3344 v30086/m3350 v30086/m3356 v37\
    721/m3363;v16110/m3251 v17401/m3264 v17401/m3272 v19821/m3277 v17575/m3283 v20568/m3289 v25500\
    /m3296 v29525/m3303 v17575/m3312 v25500/m3325 v20568/m3333 v29525/m3338 v20692/m3344 v30082/m3\
    350 v30082/m3356 v37718/m3363;v16114/m3253 v17407/m3265 v17408/m3273 v19828/m3277 v17576/m328\
    3 v20569/m3289 v25501/m3296 v29526/m3303 v17577/m3314 v25502/m3326 v20571/m3334 v29528/m3338 v\
    20693/m3344 v30083/m3350 v30084/m3356 v37719/m3363;v16110/m3253 v17394/m3265 v17401/m3273 v198\
    13/m3277 v17569/m3283 v20552/m3289 v25482/m3296 v29494/m3303 v17575/m3314 v25491/m3326 v20568/\
    m3334 v29515/m3338 v20691/m3344 v30068/m3350 v30080/m3356 v37699/m3363;v01394/m863;v05031/m131\
    2 v07463/m1332 v09771/m3229 v10969/m3238;v18071/m3365 v18839/m3369 v24643/m3376 v24796/m3382 v\
    19048/m3387 v19222/m3391 v27781/m3396 v27812/m3402 v27455/m3408 v29672/m3415 v27772/m3421 v297\
    47/m3427 v32131/m3433 v33107/m3437 v33327/m3442 v33572/m3447;v01315/m863;v05003/m1313 v07433/m\
    1332 v09751/m3231 v10944/m3240;v18057/m3365 v18831/m3369 v24633/m3376 v24789/m3382 v19040/m338\
    7 v19218/m3391 v27779/m3397 v27810/m3403 v27446/m3409 v29668/m3414 v27765/m3421 v29738/m3427 v\
    32129/m3433 v33101/m3437 v33321/m3442 v33567/m3447;v05052/m1312 v07464/m1333 v09783/m3230 v109\
    55/m3241;v18069/m3365 v18834/m3370 v24639/m3376 v24793/m3382 v19022/m3387 v19204/m3391 v27764/\
    m3397 v27795/m3403 v27460/m3409 v29667/m3415 v27777/m3421 v29743/m3427 v32135/m3432 v33093/m34\
    37 v33313/m3442 v33561/m3447;v18070/m3365 v18838/m3369 v24646/m3376 v24799/m3382 v19035/m3387 \
    v19214/m3391 v27776/m3397 v27807/m3403 v27457/m3409 v29676/m3415 v27776/m3422 v29752/m3427 v32\
    134/m3433 v33117/m3437 v33334/m3442 v33582/m3447;v22093/m3367 v24784/m3373 v24784/m3379 v25328\
    /m3384 v27488/m3389 v27803/m3394 v29732/m3399 v29935/m3405 v27488/m3412 v29732/m3418 v27803/m3\
    425 v29935/m3429 v32352/m3435 v33554/m3440 v33554/m3445 v34413/m3449;v22081/m3367 v24763/m337\
    3 v24763/m3379 v25316/m3384 v27481/m3389 v27796/m3394 v29717/m3399 v29923/m3405 v27481/m3412 v\
    29717/m3418 v27796/m3425 v29923/m3429 v32346/m3435 v33546/m3440 v33546/m3445 v34408/m3449"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 58) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 22, Row036From000Claim (indexAfter (n := 58) 36 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row036From000Test (indexAfter (n := 58) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 58, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 58) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19971 v23825 v28010 v33490 v28010 v33490 v41150 v41932 v\
    23859 v44854 v33712 v45234 v33712 v45234 v42253 v46622;v19955 v23806 v27970 v33445 v27970 v334\
    45 v41144 v41925 v23840 v44827 v33678 v45177 v33678 v45177 v42238 v46602;v19972 v23826 v28011 \
    v33491 v28012 v33492 v41151 v41933 v23861 v44849 v33715 v45227 v33718 v45235 v42256 v46611;v19\
    973 v23827 v28014 v33496 v28013 v33493 v41154 v41937 v23860 v44856 v33714 v45240 v33713 v4523\
    8 v42254 v46626;v19961 v23813 v27997 v33466 v27980 v33456 v41152 v41934 v23854 v44843 v33705 v\
    45210 v33697 v45200 v42245 v46624;v19967 v23820 v27989 v33475 v28004 v33483 v41153 v41935 v238\
    47 v44835 v33667 v45189 v33688 v45219 v42228 v46627;v17585 v25512 v25512 v35381 v20710 v30124 \
    v35526 v41707 v20710 v35526 v30124 v41707 v21434 v36502 v36502 v43180;v17571 v25484 v25484 v35\
    356 v20699 v30094 v35516 v41677 v20699 v35516 v30094 v41677 v21425 v36485 v36485 v43162;v1758\
    6 v25513 v25514 v35382 v20711 v30118 v35527 v41701 v20712 v35523 v30126 v41708 v21435 v36493 v\
    36503 v43174;v17581 v25493 v25507 v35370 v20700 v30073 v35517 v41667 v20706 v35510 v30111 v416\
    86 v21426 v36469 v36486 v43153;v02635;v05540 v07782 v09905 v11172;v24495 v24780 v24910 v25386 \
    v26012 v26146 v29127 v29259 v27619 v29726 v27944 v30015 v32237 v33191 v33404 v34089;v02580;v05\
    498 v07724 v09863 v11130;v24482 v24767 v24889 v25365 v26007 v26141 v29123 v29255 v27612 v2971\
    9 v27936 v30001 v32230 v33183 v33396 v34084;v05554 v07789 v09912 v11131;v24489 v24759 v24897 v\
    25374 v25986 v26111 v29112 v29244 v27620 v29711 v27945 v30009 v32222 v33174 v33387 v34078;v245\
    00 v24784 v24915 v25389 v26001 v26135 v29129 v29261 v27622 v29732 v27948 v30018 v32243 v33198 \
    v33411 v34093;v24578 v25004 v25004 v25506 v27662 v27995 v29840 v30109 v27662 v29840 v27995 v30\
    109 v32444 v33704 v33704 v34490;v24564 v24990 v24990 v25483 v27647 v27978 v29833 v30092 v2764\
    7 v29833 v27978 v30092 v32438 v33696 v33696 v34483"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19971/m3248 v23825/m3261 v28010/m3271 v33490/m3276 v2801\
    0/m3282 v33490/m3288 v41150/m3295 v41932/m3302 v23859/m3309 v44854/m3322 v33712/m3332 v45234/m\
    3337 v33712/m3343 v45234/m3349 v42253/m3354 v46622/m3362;v19955/m3248 v23806/m3261 v27970/m327\
    1 v33445/m3276 v27970/m3282 v33445/m3288 v41144/m3295 v41925/m3302 v23840/m3309 v44827/m3322 v\
    33678/m3332 v45177/m3337 v33678/m3343 v45177/m3349 v42238/m3354 v46602/m3362;v19972/m3249 v238\
    26/m3262 v28011/m3271 v33491/m3276 v28012/m3282 v33492/m3288 v41151/m3295 v41933/m3302 v23861/\
    m3310 v44849/m3323 v33715/m3332 v45227/m3337 v33718/m3343 v45235/m3349 v42256/m3355 v46611/m33\
    62;v19973/m3250 v23827/m3263 v28014/m3271 v33496/m3276 v28013/m3282 v33493/m3288 v41154/m3295 \
    v41937/m3302 v23860/m3311 v44856/m3324 v33714/m3332 v45240/m3337 v33713/m3343 v45238/m3349 v42\
    254/m3355 v46626/m3362;v19961/m3250 v23813/m3263 v27997/m3271 v33466/m3276 v27980/m3282 v33456\
    /m3288 v41152/m3295 v41934/m3302 v23854/m3311 v44843/m3324 v33705/m3332 v45210/m3337 v33697/m3\
    343 v45200/m3349 v42245/m3355 v46624/m3362;v19967/m3249 v23820/m3262 v27989/m3271 v33475/m327\
    6 v28004/m3282 v33483/m3288 v41153/m3295 v41935/m3302 v23847/m3310 v44835/m3323 v33667/m3332 v\
    45189/m3337 v33688/m3343 v45219/m3349 v42228/m3355 v46627/m3362;v17585/m3256 v25512/m3266 v255\
    12/m3274 v35381/m3278 v20710/m3285 v30124/m3290 v35526/m3297 v41707/m3304 v20710/m3317 v35526/\
    m3327 v30124/m3335 v41707/m3339 v21434/m3346 v36502/m3351 v36502/m3357 v43180/m3364;v17571/m32\
    56 v25484/m3266 v25484/m3274 v35356/m3278 v20699/m3285 v30094/m3290 v35516/m3297 v41677/m3304 \
    v20699/m3317 v35516/m3327 v30094/m3335 v41677/m3339 v21425/m3346 v36485/m3351 v36485/m3357 v43\
    162/m3364;v17586/m3257 v25513/m3267 v25514/m3274 v35382/m3278 v20711/m3285 v30118/m3290 v35527\
    /m3297 v41701/m3304 v20712/m3318 v35523/m3328 v30126/m3335 v41708/m3339 v21435/m3346 v36493/m3\
    351 v36503/m3357 v43174/m3364;v17581/m3257 v25493/m3267 v25507/m3274 v35370/m3278 v20700/m328\
    6 v30073/m3290 v35517/m3298 v41667/m3304 v20706/m3318 v35510/m3328 v30111/m3335 v41686/m3339 v\
    21426/m3347 v36469/m3351 v36486/m3358 v43153/m3364;v02635/m1294;v05540/m1315 v07782/m1338 v099\
    05/m3233 v11172/m3242;v24495/m3366 v24780/m3372 v24910/m3378 v25386/m3383 v26012/m3388 v26146/\
    m3393 v29127/m3398 v29259/m3404 v27619/m3410 v29726/m3417 v27944/m3423 v30015/m3428 v32237/m34\
    34 v33191/m3439 v33404/m3444 v34089/m3448;v02580/m1294;v05498/m1315 v07724/m1338 v09863/m3233 \
    v11130/m3242;v24482/m3366 v24767/m3372 v24889/m3378 v25365/m3383 v26007/m3388 v26141/m3393 v29\
    123/m3398 v29255/m3404 v27612/m3410 v29719/m3417 v27936/m3423 v30001/m3428 v32230/m3434 v33183\
    /m3439 v33396/m3444 v34084/m3448;v05554/m1315 v07789/m1338 v09912/m3233 v11131/m3243;v24489/m3\
    366 v24759/m3372 v24897/m3378 v25374/m3383 v25986/m3388 v26111/m3393 v29112/m3398 v29244/m340\
    4 v27620/m3411 v29711/m3417 v27945/m3424 v30009/m3428 v32222/m3434 v33174/m3439 v33387/m3444 v\
    34078/m3448;v24500/m3366 v24784/m3372 v24915/m3378 v25389/m3383 v26001/m3388 v26135/m3393 v291\
    29/m3398 v29261/m3404 v27622/m3410 v29732/m3417 v27948/m3423 v30018/m3428 v32243/m3434 v33198/\
    m3439 v33411/m3444 v34093/m3448;v24578/m3368 v25004/m3374 v25004/m3380 v25506/m3386 v27662/m33\
    90 v27995/m3395 v29840/m3401 v30109/m3407 v27662/m3413 v29840/m3420 v27995/m3426 v30109/m3431 \
    v32444/m3436 v33704/m3441 v33704/m3446 v34490/m3451;v24564/m3368 v24990/m3374 v24990/m3380 v25\
    483/m3386 v27647/m3390 v27978/m3395 v29833/m3400 v30092/m3407 v27647/m3413 v29833/m3419 v27978\
    /m3426 v30092/m3431 v32438/m3436 v33696/m3441 v33696/m3446 v34483/m3451"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 58) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 21, Row037From000Claim (indexAfter (n := 58) 37 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row037From000Test (indexAfter (n := 58) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 58, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 58) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows032From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19952 v23803 v27965 v33440 v27965 v33440 v41143 v41924 \
    v23837 v44823 v33674 v45171 v33674 v45171 v42236 v46600;v19956 v23807 v27971 v33446 v27972 v33\
    447 v41145 v41926 v23842 v44826 v33681 v45176 v33684 v45178 v42241 v46601;v19957 v23808 v2797\
    4 v33451 v27973 v33448 v41148 v41930 v23841 v44829 v33680 v45183 v33679 v45181 v42239 v46606;v\
    19953 v23804 v27968 v33442 v27966 v33441 v41146 v41927 v23839 v44825 v33677 v45174 v33676 v451\
    73 v42237 v46604;v19954 v23805 v27967 v33443 v27969 v33444 v41147 v41928 v23838 v44824 v33663 \
    v45172 v33675 v45175 v42225 v46607;v17571 v25484 v25484 v35356 v20699 v30094 v35516 v41677 v20\
    699 v35516 v30094 v41677 v21425 v36485 v36485 v43162;v17568 v25480 v25480 v35352 v20696 v3009\
    0 v35513 v41673 v20696 v35513 v30090 v41673 v21422 v36481 v36481 v43159;v17572 v25485 v25486 v\
    35357 v20700 v30093 v35517 v41676 v20701 v35515 v30096 v41678 v21426 v36483 v36486 v43161;v175\
    70 v25481 v25483 v35354 v20697 v30069 v35514 v41663 v20698 v35507 v30092 v41674 v21423 v36466 \
    v36482 v43149;v02580;v05498 v07724 v09863 v11130;v24482 v24767 v24889 v25365 v26007 v26141 v29\
    123 v29255 v27612 v29719 v27936 v30001 v32230 v33183 v33396 v34084;v02559;v05491 v07712 v0985\
    6 v11117;v24480 v24765 v24886 v25362 v26006 v26140 v29122 v29254 v27610 v29718 v27934 v29999 v\
    32229 v33182 v33395 v34083;v05512 v07725 v09870 v11124;v24481 v24757 v24887 v25363 v25985 v261\
    10 v29111 v29243 v27613 v29710 v27937 v30000 v32221 v33173 v33386 v34077;v24487 v24771 v24894 \
    v25371 v26000 v26134 v29125 v29257 v27615 v29725 v27940 v30006 v32236 v33190 v33403 v34088;v24\
    564 v24990 v24990 v25483 v27647 v27978 v29833 v30092 v27647 v29833 v27978 v30092 v32438 v3369\
    6 v33696 v34483;v24562 v24986 v24986 v25480 v27645 v27976 v29831 v30090 v27645 v29831 v27976 v\
    30090 v32437 v33695 v33695 v34482"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19952/m3248 v23803/m3261 v27965/m3271 v33440/m3276 v279\
    65/m3282 v33440/m3288 v41143/m3295 v41924/m3302 v23837/m3309 v44823/m3322 v33674/m3332 v45171/\
    m3337 v33674/m3343 v45171/m3349 v42236/m3354 v46600/m3362;v19956/m3249 v23807/m3262 v27971/m32\
    71 v33446/m3276 v27972/m3282 v33447/m3288 v41145/m3295 v41926/m3302 v23842/m3310 v44826/m3323 \
    v33681/m3332 v45176/m3337 v33684/m3343 v45178/m3349 v42241/m3355 v46601/m3362;v19957/m3250 v23\
    808/m3263 v27974/m3271 v33451/m3276 v27973/m3282 v33448/m3288 v41148/m3295 v41930/m3302 v23841\
    /m3311 v44829/m3324 v33680/m3332 v45183/m3337 v33679/m3343 v45181/m3349 v42239/m3355 v46606/m3\
    362;v19953/m3250 v23804/m3263 v27968/m3271 v33442/m3276 v27966/m3282 v33441/m3288 v41146/m329\
    5 v41927/m3302 v23839/m3311 v44825/m3324 v33677/m3332 v45174/m3337 v33676/m3343 v45173/m3349 v\
    42237/m3355 v46604/m3362;v19954/m3249 v23805/m3262 v27967/m3271 v33443/m3276 v27969/m3282 v334\
    44/m3288 v41147/m3295 v41928/m3302 v23838/m3310 v44824/m3323 v33663/m3332 v45172/m3337 v33675/\
    m3343 v45175/m3349 v42225/m3355 v46607/m3362;v17571/m3256 v25484/m3266 v25484/m3274 v35356/m32\
    78 v20699/m3285 v30094/m3290 v35516/m3297 v41677/m3304 v20699/m3317 v35516/m3327 v30094/m3335 \
    v41677/m3339 v21425/m3346 v36485/m3351 v36485/m3357 v43162/m3364;v17568/m3256 v25480/m3266 v25\
    480/m3274 v35352/m3278 v20696/m3285 v30090/m3290 v35513/m3297 v41673/m3304 v20696/m3317 v35513\
    /m3327 v30090/m3335 v41673/m3339 v21422/m3346 v36481/m3351 v36481/m3357 v43159/m3364;v17572/m3\
    257 v25485/m3267 v25486/m3274 v35357/m3278 v20700/m3285 v30093/m3290 v35517/m3297 v41676/m330\
    4 v20701/m3318 v35515/m3328 v30096/m3335 v41678/m3339 v21426/m3346 v36483/m3351 v36486/m3357 v\
    43161/m3364;v17570/m3257 v25481/m3267 v25483/m3274 v35354/m3278 v20697/m3285 v30069/m3290 v355\
    14/m3297 v41663/m3304 v20698/m3318 v35507/m3328 v30092/m3335 v41674/m3339 v21423/m3346 v36466/\
    m3351 v36482/m3357 v43149/m3364;v02580/m1294;v05498/m1315 v07724/m1338 v09863/m3233 v11130/m32\
    42;v24482/m3366 v24767/m3372 v24889/m3378 v25365/m3383 v26007/m3388 v26141/m3393 v29123/m3398 \
    v29255/m3404 v27612/m3410 v29719/m3417 v27936/m3423 v30001/m3428 v32230/m3434 v33183/m3439 v33\
    396/m3444 v34084/m3448;v02559/m1295;v05491/m1315 v07712/m1338 v09856/m3233 v11117/m3242;v24480\
    /m3366 v24765/m3372 v24886/m3378 v25362/m3383 v26006/m3388 v26140/m3393 v29122/m3398 v29254/m3\
    404 v27610/m3410 v29718/m3417 v27934/m3423 v29999/m3428 v32229/m3434 v33182/m3439 v33395/m344\
    4 v34083/m3448;v05512/m1315 v07725/m1339 v09870/m3233 v11124/m3242;v24481/m3366 v24757/m3372 v\
    24887/m3378 v25363/m3383 v25985/m3388 v26110/m3393 v29111/m3398 v29243/m3404 v27613/m3410 v297\
    10/m3417 v27937/m3423 v30000/m3428 v32221/m3434 v33173/m3439 v33386/m3444 v34077/m3448;v24487/\
    m3366 v24771/m3372 v24894/m3378 v25371/m3383 v26000/m3388 v26134/m3393 v29125/m3398 v29257/m34\
    04 v27615/m3410 v29725/m3417 v27940/m3423 v30006/m3428 v32236/m3434 v33190/m3439 v33403/m3444 \
    v34088/m3448;v24564/m3368 v24990/m3374 v24990/m3380 v25483/m3386 v27647/m3390 v27978/m3395 v29\
    833/m3400 v30092/m3407 v27647/m3413 v29833/m3419 v27978/m3426 v30092/m3431 v32438/m3436 v33696\
    /m3441 v33696/m3446 v34483/m3451;v24562/m3368 v24986/m3374 v24986/m3380 v25480/m3386 v27645/m3\
    390 v27976/m3395 v29831/m3400 v30090/m3407 v27645/m3413 v29831/m3419 v27976/m3426 v30090/m343\
    1 v32437/m3436 v33695/m3441 v33695/m3446 v34482/m3451"

/-- The block column at an offset from column 000 in row 038. -/
noncomputable def Row038From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 038 from column 000. -/
def Row038From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 38) (Row038From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row038From000Witnesses[j.val]?.getD []) (Row038From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 038 from column 000. -/
abbrev Row038From000Claim (j : Fin 58) : Prop := Row038From000Test j = true

theorem Row038From000Tail : ∀ j : Fin 20, Row038From000Claim (indexAfter (n := 58) 38 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row038From000Test (indexAfter (n := 58) 38 j))
    (by checked_rfl)

theorem Row038From000Check : ∀ j : Fin 58, 38 ≤ j.val + 0 → Row038From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 38) Row038From000Tail j hupper


theorem Row038From000OK (j : Fin 58) (hupper : 38 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 38).val] = some F ∧
      decodeFlag root block.flags[(Row038From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row038From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row038From000Check j hupper)



/-- The pattern keys and flag relabelings for row 039 starting at column 000. -/
noncomputable def Row039From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19975 v23830 v28017 v33498 v28017 v33498 v41157 v4194\
    0 v23868 v44850 v33733 v45228 v33733 v45228 v42270 v46610;v19976 v23831 v28023 v33507 v28018 v\
    33499 v41164 v41948 v23865 v44852 v33729 v45246 v33721 v45231 v42263 v46618;v19962 v23814 v279\
    99 v33468 v27981 v33457 v41159 v41942 v23857 v44842 v33711 v45211 v33700 v45199 v42251 v46616;\
    v19969 v23822 v27991 v33477 v28005 v33484 v41161 v41944 v23850 v44836 v33673 v45190 v33691 v45\
    218 v42234 v46620;v17587 v25515 v25515 v35384 v20713 v30129 v35528 v41712 v20713 v35528 v3012\
    9 v41712 v21437 v36505 v36505 v43182;v17573 v25487 v25487 v35359 v20702 v30099 v35518 v41682 v\
    20702 v35518 v30099 v41682 v21428 v36488 v36488 v43164;v17590 v25520 v25523 v35389 v20714 v301\
    23 v35529 v41706 v20717 v35524 v30138 v41717 v21438 v36495 v36506 v43177;v17584 v25497 v25510 \
    v35375 v20703 v30078 v35519 v41672 v20709 v35511 v30116 v41691 v21429 v36471 v36489 v43156;v02\
    656;v05547 v07756 v09814 v11091;v24496 v24774 v24904 v25381 v26013 v26147 v29118 v29250 v2761\
    3 v29702 v27937 v29991 v32213 v33164 v33377 v34071;v02601;v05505 v07718 v09807 v11084;v24483 v\
    24766 v24888 v25364 v26008 v26142 v29117 v29249 v27611 v29701 v27935 v29989 v32212 v33163 v333\
    76 v34070;v05589 v07757 v09821 v11085;v24490 v24758 v24896 v25373 v25987 v26112 v29110 v29242 \
    v27612 v29700 v27936 v29990 v32211 v33162 v33375 v34069;v24505 v24778 v24909 v25385 v26002 v26\
    136 v29120 v29252 v27617 v29708 v27942 v29997 v32219 v33171 v33384 v34075;v24579 v24998 v2499\
    8 v25500 v27655 v27987 v29824 v30082 v27655 v29824 v27987 v30082 v32421 v33666 v33666 v34463;v\
    24565 v24989 v24989 v25482 v27646 v27977 v29823 v30080 v27646 v29823 v27977 v30080 v32420 v336\
    65 v33665 v34462"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19975/m3248 v23830/m3261 v28017/m3271 v33498/m3276 v28\
    017/m3282 v33498/m3288 v41157/m3295 v41940/m3302 v23868/m3309 v44850/m3322 v33733/m3332 v45228\
    /m3337 v33733/m3343 v45228/m3349 v42270/m3354 v46610/m3362;v19976/m3250 v23831/m3263 v28023/m3\
    271 v33507/m3276 v28018/m3282 v33499/m3288 v41164/m3294 v41948/m3301 v23865/m3311 v44852/m332\
    4 v33729/m3332 v45246/m3337 v33721/m3343 v45231/m3349 v42263/m3355 v46618/m3361;v19962/m3250 v\
    23814/m3263 v27999/m3271 v33468/m3276 v27981/m3282 v33457/m3288 v41159/m3294 v41942/m3301 v238\
    57/m3311 v44842/m3324 v33711/m3332 v45211/m3337 v33700/m3343 v45199/m3349 v42251/m3355 v46616/\
    m3361;v19969/m3249 v23822/m3262 v27991/m3271 v33477/m3276 v28005/m3282 v33484/m3288 v41161/m32\
    94 v41944/m3301 v23850/m3310 v44836/m3323 v33673/m3332 v45190/m3337 v33691/m3343 v45218/m3349 \
    v42234/m3355 v46620/m3361;v17587/m3256 v25515/m3266 v25515/m3274 v35384/m3278 v20713/m3285 v30\
    129/m3290 v35528/m3297 v41712/m3304 v20713/m3317 v35528/m3327 v30129/m3335 v41712/m3339 v21437\
    /m3346 v36505/m3351 v36505/m3357 v43182/m3364;v17573/m3256 v25487/m3266 v25487/m3274 v35359/m3\
    278 v20702/m3285 v30099/m3290 v35518/m3297 v41682/m3304 v20702/m3317 v35518/m3327 v30099/m333\
    5 v41682/m3339 v21428/m3346 v36488/m3351 v36488/m3357 v43164/m3364;v17590/m3257 v25520/m3267 v\
    25523/m3274 v35389/m3278 v20714/m3286 v30123/m3290 v35529/m3298 v41706/m3304 v20717/m3318 v355\
    24/m3328 v30138/m3335 v41717/m3339 v21438/m3347 v36495/m3351 v36506/m3358 v43177/m3364;v17584/\
    m3257 v25497/m3267 v25510/m3274 v35375/m3278 v20703/m3286 v30078/m3290 v35519/m3298 v41672/m33\
    04 v20709/m3318 v35511/m3328 v30116/m3335 v41691/m3339 v21429/m3347 v36471/m3351 v36489/m3358 \
    v43156/m3364;v02656/m1294;v05547/m1315 v07756/m1338 v09814/m3233 v11091/m3242;v24496/m3366 v24\
    774/m3372 v24904/m3378 v25381/m3383 v26013/m3388 v26147/m3393 v29118/m3398 v29250/m3404 v27613\
    /m3411 v29702/m3417 v27937/m3424 v29991/m3428 v32213/m3434 v33164/m3439 v33377/m3444 v34071/m3\
    448;v02601/m1294;v05505/m1315 v07718/m1338 v09807/m3233 v11084/m3242;v24483/m3366 v24766/m337\
    2 v24888/m3378 v25364/m3383 v26008/m3388 v26142/m3393 v29117/m3398 v29249/m3404 v27611/m3411 v\
    29701/m3417 v27935/m3424 v29989/m3428 v32212/m3434 v33163/m3439 v33376/m3444 v34070/m3448;v055\
    89/m1315 v07757/m1339 v09821/m3233 v11085/m3243;v24490/m3366 v24758/m3372 v24896/m3378 v25373/\
    m3383 v25987/m3388 v26112/m3393 v29110/m3398 v29242/m3404 v27612/m3411 v29700/m3417 v27936/m34\
    24 v29990/m3428 v32211/m3434 v33162/m3439 v33375/m3444 v34069/m3448;v24505/m3366 v24778/m3372 \
    v24909/m3378 v25385/m3383 v26002/m3388 v26136/m3393 v29120/m3398 v29252/m3404 v27617/m3411 v29\
    708/m3417 v27942/m3424 v29997/m3428 v32219/m3434 v33171/m3439 v33384/m3444 v34075/m3448;v24579\
    /m3368 v24998/m3375 v24998/m3381 v25500/m3386 v27655/m3390 v27987/m3395 v29824/m3401 v30082/m3\
    407 v27655/m3413 v29824/m3420 v27987/m3426 v30082/m3431 v32421/m3436 v33666/m3441 v33666/m344\
    6 v34463/m3451;v24565/m3368 v24989/m3374 v24989/m3380 v25482/m3386 v27646/m3390 v27977/m3395 v\
    29823/m3401 v30080/m3407 v27646/m3413 v29823/m3420 v27977/m3426 v30080/m3431 v32420/m3436 v336\
    65/m3441 v33665/m3446 v34462/m3451"

/-- The block column at an offset from column 000 in row 039. -/
noncomputable def Row039From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 039 from column 000. -/
def Row039From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 39) (Row039From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row039From000Witnesses[j.val]?.getD []) (Row039From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 039 from column 000. -/
abbrev Row039From000Claim (j : Fin 58) : Prop := Row039From000Test j = true

theorem Row039From000Tail : ∀ j : Fin 19, Row039From000Claim (indexAfter (n := 58) 39 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row039From000Test (indexAfter (n := 58) 39 j))
    (by checked_rfl)

theorem Row039From000Check : ∀ j : Fin 58, 39 ≤ j.val + 0 → Row039From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 39) Row039From000Tail j hupper


theorem Row039From000OK (j : Fin 58) (hupper : 39 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 39).val] = some F ∧
      decodeFlag root block.flags[(Row039From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row039From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row039From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows040From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19978 v23834 v28026 v33511 v28026 v33511 v41182 v4197\
    1 v23864 v44862 v33720 v45258 v33720 v45258 v42259 v46652;v19964 v23816 v28000 v33469 v27984 v\
    33462 v41172 v41957 v23856 v44846 v33706 v45214 v33699 v45206 v42247 v46640;v19970 v23823 v279\
    92 v33478 v28008 v33489 v41178 v41964 v23848 v44838 v33668 v45193 v33690 v45225 v42230 v46654;\
    v17586 v25513 v25513 v35377 v20712 v30125 v35523 v41694 v20712 v35523 v30125 v41694 v21436 v36\
    498 v36498 v43168;v17572 v25485 v25485 v35355 v20701 v30095 v35515 v41675 v20701 v35515 v3009\
    5 v41675 v21427 v36484 v36484 v43160;v17589 v25518 v25519 v35378 v20712 v30119 v35523 v41693 v\
    20716 v35522 v30131 v41695 v21436 v36492 v36498 v43167;v17583 v25495 v25508 v35369 v20701 v300\
    74 v35515 v41665 v20708 v35509 v30112 v41684 v21427 v36468 v36484 v43150;v02711;v05575 v07802 \
    v09940 v11185;v24499 v24783 v24913 v25387 v26016 v26150 v29105 v29237 v27624 v29729 v27950 v30\
    016 v32239 v33194 v33407 v34063;v02614;v05533 v07737 v09898 v11151;v24486 v24770 v24892 v2536\
    9 v26011 v26145 v29104 v29236 v27617 v29722 v27942 v30004 v32232 v33186 v33399 v34062;v05638 v\
    07810 v09975 v11152;v24493 v24762 v24900 v25377 v25990 v26115 v29102 v29234 v27622 v29714 v279\
    48 v30011 v32224 v33177 v33390 v34061;v24514 v24796 v24927 v25388 v26005 v26139 v29107 v29239 \
    v27632 v29747 v27962 v30019 v32254 v33216 v33429 v34067;v24582 v25006 v25006 v25509 v27667 v28\
    001 v29842 v30113 v27667 v29842 v28001 v30113 v32446 v33707 v33707 v34493;v24568 v24993 v2499\
    3 v25486 v27652 v27984 v29836 v30096 v27652 v29836 v27984 v30096 v32440 v33699 v33699 v34486"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19978/m3248 v23834/m3261 v28026/m3271 v33511/m3276 v2\
    8026/m3282 v33511/m3288 v41182/m3295 v41971/m3302 v23864/m3309 v44862/m3322 v33720/m3332 v4525\
    8/m3337 v33720/m3343 v45258/m3349 v42259/m3354 v46652/m3362;v19964/m3250 v23816/m3263 v28000/m\
    3271 v33469/m3276 v27984/m3282 v33462/m3288 v41172/m3295 v41957/m3302 v23856/m3311 v44846/m332\
    4 v33706/m3332 v45214/m3337 v33699/m3343 v45206/m3349 v42247/m3355 v46640/m3362;v19970/m3249 v\
    23823/m3262 v27992/m3271 v33478/m3276 v28008/m3282 v33489/m3288 v41178/m3295 v41964/m3302 v238\
    48/m3310 v44838/m3323 v33668/m3332 v45193/m3337 v33690/m3343 v45225/m3349 v42230/m3355 v46654/\
    m3361;v17586/m3256 v25513/m3266 v25513/m3274 v35377/m3278 v20712/m3285 v30125/m3290 v35523/m32\
    97 v41694/m3304 v20712/m3317 v35523/m3327 v30125/m3335 v41694/m3339 v21436/m3346 v36498/m3351 \
    v36498/m3357 v43168/m3364;v17572/m3256 v25485/m3266 v25485/m3274 v35355/m3278 v20701/m3285 v30\
    095/m3290 v35515/m3297 v41675/m3304 v20701/m3317 v35515/m3327 v30095/m3335 v41675/m3339 v21427\
    /m3346 v36484/m3351 v36484/m3357 v43160/m3364;v17589/m3256 v25518/m3266 v25519/m3274 v35378/m3\
    278 v20712/m3286 v30119/m3290 v35523/m3298 v41693/m3304 v20716/m3317 v35522/m3327 v30131/m333\
    5 v41695/m3339 v21436/m3347 v36492/m3351 v36498/m3358 v43167/m3364;v17583/m3257 v25495/m3267 v\
    25508/m3274 v35369/m3278 v20701/m3286 v30074/m3290 v35515/m3298 v41665/m3304 v20708/m3318 v355\
    09/m3328 v30112/m3335 v41684/m3339 v21427/m3347 v36468/m3351 v36484/m3358 v43150/m3364;v02711/\
    m1294;v05575/m1315 v07802/m1338 v09940/m3233 v11185/m3242;v24499/m3366 v24783/m3372 v24913/m33\
    78 v25387/m3383 v26016/m3388 v26150/m3393 v29105/m3398 v29237/m3404 v27624/m3410 v29729/m3417 \
    v27950/m3423 v30016/m3428 v32239/m3434 v33194/m3439 v33407/m3444 v34063/m3448;v02614/m1295;v05\
    533/m1315 v07737/m1338 v09898/m3233 v11151/m3242;v24486/m3366 v24770/m3372 v24892/m3378 v25369\
    /m3383 v26011/m3388 v26145/m3393 v29104/m3398 v29236/m3404 v27617/m3410 v29722/m3417 v27942/m3\
    423 v30004/m3428 v32232/m3434 v33186/m3439 v33399/m3444 v34062/m3448;v05638/m1315 v07810/m133\
    9 v09975/m3233 v11152/m3243;v24493/m3366 v24762/m3372 v24900/m3378 v25377/m3383 v25990/m3388 v\
    26115/m3393 v29102/m3398 v29234/m3404 v27622/m3411 v29714/m3417 v27948/m3424 v30011/m3428 v322\
    24/m3434 v33177/m3439 v33390/m3444 v34061/m3448;v24514/m3366 v24796/m3372 v24927/m3378 v25388/\
    m3553 v26005/m3388 v26139/m3393 v29107/m3398 v29239/m3404 v27632/m3411 v29747/m3417 v27962/m34\
    24 v30019/m3603 v32254/m3434 v33216/m3439 v33429/m3444 v34067/m3448;v24582/m3368 v25006/m3374 \
    v25006/m3380 v25509/m3386 v27667/m3390 v28001/m3395 v29842/m3401 v30113/m3407 v27667/m3413 v29\
    842/m3420 v28001/m3426 v30113/m3431 v32446/m3436 v33707/m3441 v33707/m3446 v34493/m3451;v24568\
    /m3368 v24993/m3374 v24993/m3380 v25486/m3386 v27652/m3390 v27984/m3395 v29836/m3400 v30096/m3\
    407 v27652/m3413 v29836/m3419 v27984/m3426 v30096/m3431 v32440/m3436 v33699/m3441 v33699/m344\
    6 v34486/m3451"

/-- The block column at an offset from column 000 in row 040. -/
noncomputable def Row040From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 040 from column 000. -/
def Row040From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 40) (Row040From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row040From000Witnesses[j.val]?.getD []) (Row040From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 040 from column 000. -/
abbrev Row040From000Claim (j : Fin 58) : Prop := Row040From000Test j = true

theorem Row040From000Tail : ∀ j : Fin 18, Row040From000Claim (indexAfter (n := 58) 40 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row040From000Test (indexAfter (n := 58) 40 j))
    (by checked_rfl)

theorem Row040From000Check : ∀ j : Fin 58, 40 ≤ j.val + 0 → Row040From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 40) Row040From000Tail j hupper


theorem Row040From000OK (j : Fin 58) (hupper : 40 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 40).val] = some F ∧
      decodeFlag root block.flags[(Row040From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row040From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row040From000Check j hupper)



/-- The pattern keys and flag relabelings for row 041 starting at column 000. -/
noncomputable def Row041From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19959 v23811 v27978 v33453 v27978 v33453 v4116\
      7 v41951 v23853 v44841 v33696 v45197 v33696 v45197 v42244 v46638;v19960 v23812 v27977 v3\
      3454 v27996 v33465 v41169 v41953 v23846 v44832 v33665 v45185 v33687 v45208 v42227 v46642\
      \x3bv17581 v25493 v25493 v35348 v20706 v30103 v35510 v41644 v20706 v35510 v30103 v41644 \
      v21431 v36477 v36477 v43143;v17570 v25481 v25481 v35344 v20698 v30091 v35507 v41640 v206\
      98 v35507 v30091 v41640 v21424 v36474 v36474 v43140;v17583 v25495 v25496 v35349 v20706 v\
      30102 v35510 v41643 v20708 v35509 v30105 v41645 v21431 v36475 v36477 v43142;v17580 v2549\
      0 v25492 v35346 v20698 v30070 v35507 v41639 v20705 v35506 v30101 v41641 v21424 v36465 v3\
      6474 v43139;v02669;v05561 v07795 v09933 v11178;v24497 v24782 v24911 v25377 v26014 v2614\
      8 v29088 v29220 v27623 v29728 v27949 v30011 v32238 v33193 v33406 v34054;v02575;v05519 v0\
      7731 v09891 v11137;v24484 v24769 v24890 v25366 v26009 v26143 v29087 v29219 v27616 v2972\
      1 v27941 v30002 v32231 v33185 v33398 v34053;v05624 v07796 v09968 v11145;v24491 v24761 v2\
      4898 v25375 v25988 v26113 v29085 v29217 v27621 v29713 v27947 v30010 v32223 v33176 v3338\
      9 v34052;v24509 v24793 v24920 v25378 v26003 v26137 v29090 v29222 v27629 v29743 v27959 v3\
      0014 v32249 v33211 v33424 v34058;v24580 v25005 v25005 v25507 v27666 v28000 v29841 v3011\
      1 v27666 v29841 v28000 v30111 v32445 v33706 v33706 v34492;v24566 v24991 v24991 v25484 v2\
      7651 v27983 v29834 v30094 v27651 v29834 v27983 v30094 v32439 v33698 v33698 v34485"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19959/m3248 v23811/m3261 v27978/m3271 v33453/m3276 v\
    27978/m3282 v33453/m3288 v41167/m3295 v41951/m3302 v23853/m3309 v44841/m3322 v33696/m3332 v451\
    97/m3337 v33696/m3343 v45197/m3349 v42244/m3354 v46638/m3362;v19960/m3249 v23812/m3262 v27977/\
    m3271 v33454/m3276 v27996/m3282 v33465/m3288 v41169/m3294 v41953/m3301 v23846/m3310 v44832/m33\
    23 v33665/m3332 v45185/m3337 v33687/m3343 v45208/m3349 v42227/m3355 v46642/m3361;v17581/m3256 \
    v25493/m3266 v25493/m3274 v35348/m3278 v20706/m3285 v30103/m3290 v35510/m3297 v41644/m3304 v20\
    706/m3317 v35510/m3327 v30103/m3335 v41644/m3339 v21431/m3346 v36477/m3351 v36477/m3357 v43143\
    /m3364;v17570/m3256 v25481/m3266 v25481/m3274 v35344/m3278 v20698/m3285 v30091/m3290 v35507/m3\
    297 v41640/m3304 v20698/m3317 v35507/m3327 v30091/m3335 v41640/m3339 v21424/m3346 v36474/m335\
    1 v36474/m3357 v43140/m3364;v17583/m3256 v25495/m3266 v25496/m3274 v35349/m3278 v20706/m3286 v\
    30102/m3290 v35510/m3298 v41643/m3304 v20708/m3317 v35509/m3327 v30105/m3335 v41645/m3339 v214\
    31/m3347 v36475/m3351 v36477/m3358 v43142/m3364;v17580/m3256 v25490/m3266 v25492/m3274 v35346/\
    m3278 v20698/m3286 v30070/m3290 v35507/m3298 v41639/m3304 v20705/m3317 v35506/m3327 v30101/m33\
    35 v41641/m3339 v21424/m3347 v36465/m3351 v36474/m3358 v43139/m3364;v02669/m1295;v05561/m1315 \
    v07795/m1338 v09933/m3233 v11178/m3242;v24497/m3366 v24782/m3372 v24911/m3378 v25377/m3553 v26\
    014/m3388 v26148/m3393 v29088/m3398 v29220/m3404 v27623/m3410 v29728/m3417 v27949/m3423 v30011\
    /m3603 v32238/m3434 v33193/m3439 v33406/m3444 v34054/m3448;v02575/m1295;v05519/m1315 v07731/m1\
    338 v09891/m3233 v11137/m3242;v24484/m3366 v24769/m3372 v24890/m3378 v25366/m3383 v26009/m338\
    8 v26143/m3393 v29087/m3398 v29219/m3404 v27616/m3410 v29721/m3417 v27941/m3423 v30002/m3428 v\
    32231/m3434 v33185/m3439 v33398/m3444 v34053/m3448;v05624/m1315 v07796/m1339 v09968/m3233 v111\
    45/m3243;v24491/m3366 v24761/m3372 v24898/m3378 v25375/m3383 v25988/m3388 v26113/m3393 v29085/\
    m3398 v29217/m3404 v27621/m3411 v29713/m3417 v27947/m3424 v30010/m3428 v32223/m3434 v33176/m34\
    39 v33389/m3444 v34052/m3448;v24509/m3366 v24793/m3372 v24920/m3378 v25378/m3553 v26003/m3388 \
    v26137/m3393 v29090/m3398 v29222/m3404 v27629/m3411 v29743/m3417 v27959/m3424 v30014/m3603 v32\
    249/m3434 v33211/m3439 v33424/m3444 v34058/m3448;v24580/m3368 v25005/m3374 v25005/m3380 v25507\
    /m3386 v27666/m3390 v28000/m3395 v29841/m3400 v30111/m3407 v27666/m3413 v29841/m3419 v28000/m3\
    426 v30111/m3431 v32445/m3436 v33706/m3441 v33706/m3446 v34492/m3451;v24566/m3368 v24991/m337\
    4 v24991/m3380 v25484/m3386 v27651/m3390 v27983/m3395 v29834/m3400 v30094/m3407 v27651/m3413 v\
    29834/m3419 v27983/m3426 v30094/m3431 v32439/m3436 v33698/m3441 v33698/m3446 v34485/m3451"

/-- The block column at an offset from column 000 in row 041. -/
noncomputable def Row041From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 041 from column 000. -/
def Row041From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 41) (Row041From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row041From000Witnesses[j.val]?.getD []) (Row041From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 041 from column 000. -/
abbrev Row041From000Claim (j : Fin 58) : Prop := Row041From000Test j = true

theorem Row041From000Tail : ∀ j : Fin 17, Row041From000Claim (indexAfter (n := 58) 41 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row041From000Test (indexAfter (n := 58) 41 j))
    (by checked_rfl)

theorem Row041From000Check : ∀ j : Fin 58, 41 ≤ j.val + 0 → Row041From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 41) Row041From000Tail j hupper


theorem Row041From000OK (j : Fin 58) (hupper : 41 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 41).val] = some F ∧
      decodeFlag root block.flags[(Row041From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row041From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row041From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows040From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19966 v23819 v27988 v33474 v27988 v33474 v41175 v41\
    960 v23845 v44833 v33664 v45187 v33664 v45187 v42224 v46657;v17576 v25501 v25501 v35363 v2069\
    3 v30084 v35502 v41656 v20693 v35502 v30084 v41656 v21419 v36460 v36460 v43134;v17569 v25482 v\
    25482 v35353 v20691 v30080 v35500 v41652 v20691 v35500 v30080 v41652 v21417 v36457 v36457 v431\
    31;v17577 v25502 v25503 v35364 v20693 v30083 v35502 v41655 v20694 v35501 v30086 v41657 v21419 \
    v36458 v36460 v43133;v17575 v25491 v25500 v35361 v20691 v30068 v35500 v41651 v20692 v35499 v30\
    082 v41653 v21417 v36455 v36457 v43130;v02690;v05568 v07816 v09919 v11191;v24498 v24785 v2491\
    4 v25388 v26015 v26149 v29130 v29262 v27625 v29731 v27951 v30019 v32242 v33197 v33410 v34092;v\
    02596;v05526 v07744 v09877 v11158;v24485 v24772 v24893 v25370 v26010 v26144 v29126 v29258 v276\
    18 v29724 v27943 v30007 v32235 v33189 v33402 v34087;v05631 v07817 v09954 v11166;v24492 v24764 \
    v24901 v25378 v25989 v26114 v29115 v29247 v27625 v29716 v27951 v30014 v32227 v33180 v33393 v34\
    081;v24512 v24799 v24929 v25391 v26004 v26138 v29135 v29267 v27633 v29752 v27963 v30023 v3226\
    3 v33225 v33438 v34102;v24581 v25007 v25007 v25510 v27668 v28002 v29844 v30116 v27668 v29844 v\
    28002 v30116 v32448 v33710 v33710 v34495;v24567 v24994 v24994 v25487 v27653 v27985 v29839 v300\
    99 v27653 v29839 v27985 v30099 v32442 v33702 v33702 v34488"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19966/m3248 v23819/m3261 v27988/m3271 v33474/m3276 \
    v27988/m3282 v33474/m3288 v41175/m3295 v41960/m3302 v23845/m3309 v44833/m3322 v33664/m3332 v45\
    187/m3337 v33664/m3343 v45187/m3349 v42224/m3354 v46657/m3362;v17576/m3256 v25501/m3266 v25501\
    /m3274 v35363/m3278 v20693/m3285 v30084/m3290 v35502/m3297 v41656/m3304 v20693/m3317 v35502/m3\
    327 v30084/m3335 v41656/m3339 v21419/m3346 v36460/m3351 v36460/m3357 v43134/m3364;v17569/m325\
    6 v25482/m3266 v25482/m3274 v35353/m3278 v20691/m3285 v30080/m3290 v35500/m3297 v41652/m3304 v\
    20691/m3317 v35500/m3327 v30080/m3335 v41652/m3339 v21417/m3346 v36457/m3351 v36457/m3357 v431\
    31/m3364;v17577/m3257 v25502/m3267 v25503/m3274 v35364/m3278 v20693/m3286 v30083/m3290 v35502/\
    m3298 v41655/m3304 v20694/m3318 v35501/m3328 v30086/m3335 v41657/m3339 v21419/m3347 v36458/m33\
    51 v36460/m3358 v43133/m3364;v17575/m3257 v25491/m3267 v25500/m3274 v35361/m3278 v20691/m3286 \
    v30068/m3290 v35500/m3298 v41651/m3304 v20692/m3318 v35499/m3328 v30082/m3335 v41653/m3339 v21\
    417/m3347 v36455/m3351 v36457/m3358 v43130/m3364;v02690/m1294;v05568/m1315 v07816/m1338 v09919\
    /m3233 v11191/m3242;v24498/m3366 v24785/m3372 v24914/m3378 v25388/m3383 v26015/m3388 v26149/m3\
    393 v29130/m3398 v29262/m3404 v27625/m3410 v29731/m3417 v27951/m3423 v30019/m3428 v32242/m343\
    4 v33197/m3439 v33410/m3444 v34092/m3448;v02596/m1295;v05526/m1315 v07744/m1338 v09877/m3233 v\
    11158/m3242;v24485/m3366 v24772/m3372 v24893/m3378 v25370/m3383 v26010/m3388 v26144/m3393 v291\
    26/m3398 v29258/m3404 v27618/m3410 v29724/m3417 v27943/m3423 v30007/m3428 v32235/m3434 v33189/\
    m3439 v33402/m3444 v34087/m3448;v05631/m1315 v07817/m1339 v09954/m3233 v11166/m3243;v24492/m33\
    66 v24764/m3372 v24901/m3378 v25378/m3383 v25989/m3388 v26114/m3393 v29115/m3398 v29247/m3404 \
    v27625/m3411 v29716/m3417 v27951/m3424 v30014/m3428 v32227/m3434 v33180/m3439 v33393/m3444 v34\
    081/m3448;v24512/m3366 v24799/m3372 v24929/m3378 v25391/m3383 v26004/m3388 v26138/m3393 v29135\
    /m3398 v29267/m3404 v27633/m3410 v29752/m3417 v27963/m3423 v30023/m3428 v32263/m3434 v33225/m3\
    439 v33438/m3444 v34102/m3448;v24581/m3368 v25007/m3374 v25007/m3380 v25510/m3386 v27668/m339\
    0 v28002/m3395 v29844/m3401 v30116/m3407 v27668/m3413 v29844/m3420 v28002/m3426 v30116/m3431 v\
    32448/m3436 v33710/m3441 v33710/m3446 v34495/m3451;v24567/m3368 v24994/m3374 v24994/m3380 v254\
    87/m3386 v27653/m3390 v27985/m3395 v29839/m3400 v30099/m3407 v27653/m3413 v29839/m3419 v27985/\
    m3426 v30099/m3431 v32442/m3436 v33702/m3441 v33702/m3446 v34488/m3451"

/-- The block column at an offset from column 000 in row 042. -/
noncomputable def Row042From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 042 from column 000. -/
def Row042From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 42) (Row042From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row042From000Witnesses[j.val]?.getD []) (Row042From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 042 from column 000. -/
abbrev Row042From000Claim (j : Fin 58) : Prop := Row042From000Test j = true

theorem Row042From000Tail : ∀ j : Fin 16, Row042From000Claim (indexAfter (n := 58) 42 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row042From000Test (indexAfter (n := 58) 42 j))
    (by checked_rfl)

theorem Row042From000Check : ∀ j : Fin 58, 42 ≤ j.val + 0 → Row042From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 42) Row042From000Tail j hupper


theorem Row042From000OK (j : Fin 58) (hupper : 42 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 42).val] = some F ∧
      decodeFlag root block.flags[(Row042From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row042From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row042From000Check j hupper)



/-- The pattern keys and flag relabelings for row 043 starting at column 000. -/
noncomputable def Row043From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16130 v17630 v17630 v20772 v17630 v20772 v25596 v3\
    0258 v17630 v25596 v20772 v30258 v20772 v30258 v30258 v37826;v16132 v17632 v17632 v20774 v1763\
    2 v20774 v25597 v30259 v17632 v25597 v20774 v30259 v20774 v30259 v30259 v37827;v16131 v17625 v\
    17631 v20766 v17625 v20759 v25589 v30240 v17631 v25589 v20773 v30251 v20766 v30240 v30251 v378\
    19;v16133 v17628 v17633 v20769 v17628 v20762 v25593 v30245 v17633 v25593 v20775 v30254 v20769 \
    v30245 v30254 v37823;v01698;v07409 v10930 v10930 v11762;v19998 v20815 v29660 v33095 v20815 v20\
    889 v35681 v35771 v29660 v35681 v35676 v36159 v33095 v35771 v36159 v36412;v01730;v07422 v1093\
    4 v10934 v11765;v20000 v20818 v29663 v33097 v20818 v20891 v35682 v35772 v29663 v35682 v35677 v\
    36160 v33097 v35772 v36160 v36413;v07434 v10940 v10940 v11766;v20002 v20809 v29668 v33101 v208\
    09 v20885 v35679 v35769 v29668 v35679 v35672 v36155 v33101 v35769 v36155 v36410;v20003 v20813 \
    v29666 v33100 v20813 v20888 v35674 v35764 v29666 v35674 v35673 v36163 v33100 v35764 v36163 v36\
    414;v23611 v33085 v33085 v35463 v33085 v35766 v36148 v36401 v33085 v36148 v35766 v36401 v3546\
    3 v36401 v36401 v36686;v23613 v33088 v33088 v35464 v33088 v35767 v36149 v36402 v33088 v36149 v\
    35767 v36402 v35464 v36402 v36402 v36687"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16130/m3464 v17630/m3472 v17630/m3476 v20772/m348\
    2 v17630/m3484 v20772/m3490 v25596/m3492 v30258/m3499 v17630/m3501 v25596/m3510 v20772/m3515 v\
    30258/m3519 v20772/m3523 v30258/m3527 v30258/m3529 v37826/m3533;v16132/m3464 v17632/m3472 v176\
    32/m3476 v20774/m3482 v17632/m3484 v20774/m3490 v25597/m3492 v30259/m3499 v17632/m3501 v25597/\
    m3510 v20774/m3515 v30259/m3519 v20774/m3523 v30259/m3527 v30259/m3529 v37827/m3533;v16131/m34\
    65 v17625/m3473 v17631/m3477 v20766/m3482 v17625/m3485 v20759/m3490 v25589/m3494 v30240/m3499 \
    v17631/m3502 v25589/m3511 v20773/m3515 v30251/m3520 v20766/m3523 v30240/m3527 v30251/m3530 v37\
    819/m3534;v16133/m3465 v17628/m3475 v17633/m3477 v20769/m3483 v17628/m3487 v20762/m3491 v25593\
    /m3497 v30245/m3500 v17633/m3502 v25593/m3514 v20775/m3515 v30254/m3522 v20769/m3524 v30245/m3\
    528 v30254/m3532 v37823/m3536;v01698/m357;v07409/m1318 v10930/m1342 v10930/m3452 v11762/m3456;\
    v19998/m3537 v20815/m3541 v29660/m3547 v33095/m3554 v20815/m3558 v20889/m3562 v35681/m3570 v35\
    771/m3576 v29660/m3582 v35681/m3589 v35676/m3595 v36159/m3604 v33095/m3608 v35771/m3612 v36159\
    /m3620 v36412/m3626;v01730/m357;v07422/m1318 v10934/m1342 v10934/m3452 v11765/m3456;v20000/m35\
    37 v20818/m3541 v29663/m3547 v33097/m3554 v20818/m3558 v20891/m3562 v35682/m3568 v35772/m3576 \
    v29663/m3582 v35682/m3588 v35677/m3595 v36160/m3604 v33097/m3608 v35772/m3612 v36160/m3620 v36\
    413/m3626;v07434/m1318 v10940/m1342 v10940/m3452 v11766/m3457;v20002/m3537 v20809/m3541 v29668\
    /m3547 v33101/m3554 v20809/m3558 v20885/m3562 v35679/m3570 v35769/m3578 v29668/m3582 v35679/m3\
    589 v35672/m3595 v36155/m3604 v33101/m3608 v35769/m3614 v36155/m3620 v36410/m3626;v20003/m353\
    7 v20813/m3541 v29666/m3547 v33100/m3554 v20813/m3558 v20888/m3562 v35674/m3570 v35764/m3578 v\
    29666/m3582 v35674/m3589 v35673/m3598 v36163/m3604 v33100/m3608 v35764/m3614 v36163/m3620 v364\
    14/m3626;v23611/m3539 v33085/m3545 v33085/m3551 v35463/m3556 v33085/m3560 v35766/m3566 v36148/\
    m3573 v36401/m3580 v33085/m3586 v36148/m3593 v35766/m3600 v36401/m3606 v35463/m3610 v36401/m36\
    18 v36401/m3624 v36686/m3628;v23613/m3539 v33088/m3545 v33088/m3551 v35464/m3556 v33088/m3560 \
    v35767/m3566 v36149/m3573 v36402/m3580 v33088/m3586 v36149/m3593 v35767/m3600 v36402/m3606 v35\
    464/m3610 v36402/m3618 v36402/m3624 v36687/m3628"

/-- The block column at an offset from column 000 in row 043. -/
noncomputable def Row043From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 043 from column 000. -/
def Row043From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 43) (Row043From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row043From000Witnesses[j.val]?.getD []) (Row043From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 043 from column 000. -/
abbrev Row043From000Claim (j : Fin 58) : Prop := Row043From000Test j = true

theorem Row043From000Tail : ∀ j : Fin 15, Row043From000Claim (indexAfter (n := 58) 43 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row043From000Test (indexAfter (n := 58) 43 j))
    (by checked_rfl)

theorem Row043From000Check : ∀ j : Fin 58, 43 ≤ j.val + 0 → Row043From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 43) Row043From000Tail j hupper


theorem Row043From000OK (j : Fin 58) (hupper : 43 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 43).val] = some F ∧
      decodeFlag root block.flags[(Row043From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row043From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row043From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows040From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16130 v17630 v17630 v20772 v17630 v20772 v25596 v\
    30258 v17630 v25596 v20772 v30258 v20772 v30258 v30258 v37826;v16133 v17628 v17633 v20769 v176\
    28 v20762 v25593 v30245 v17633 v25593 v20775 v30254 v20769 v30245 v30254 v37823;v16131 v17625 \
    v17631 v20766 v17625 v20759 v25589 v30240 v17631 v25589 v20773 v30251 v20766 v30240 v30251 v37\
    819;v01730;v07422 v10934 v10934 v11765;v20000 v20818 v29663 v33097 v20818 v20891 v35682 v3577\
    2 v29663 v35682 v35677 v36160 v33097 v35772 v36160 v36413;v01698;v07409 v10930 v10930 v11762;v\
    19998 v20815 v29660 v33095 v20815 v20889 v35681 v35771 v29660 v35681 v35676 v36159 v33095 v357\
    71 v36159 v36412;v07434 v10940 v10940 v11766;v20002 v20809 v29668 v33101 v20809 v20885 v35679 \
    v35769 v29668 v35679 v35672 v36155 v33101 v35769 v36155 v36410;v20003 v20813 v29666 v33100 v20\
    813 v20888 v35674 v35764 v29666 v35674 v35673 v36163 v33100 v35764 v36163 v36414;v23613 v3308\
    8 v33088 v35464 v33088 v35767 v36149 v36402 v33088 v36149 v35767 v36402 v35464 v36402 v36402 v\
    36687;v23611 v33085 v33085 v35463 v33085 v35766 v36148 v36401 v33085 v36148 v35766 v36401 v354\
    63 v36401 v36401 v36686"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16130/m3466 v17630/m3474 v17630/m3478 v20772/m348\
    3 v17630/m3486 v20772/m3491 v25596/m3495 v30258/m3500 v17630/m3503 v25596/m3513 v20772/m3516 v\
    30258/m3521 v20772/m3524 v30258/m3528 v30258/m3531 v37826/m3535;v16133/m3468 v17628/m3473 v176\
    33/m3480 v20769/m3482 v17628/m3485 v20762/m3490 v25593/m3494 v30245/m3499 v17633/m3505 v25593/\
    m3511 v20775/m3517 v30254/m3520 v20769/m3523 v30245/m3527 v30254/m3530 v37823/m3534;v16131/m34\
    67 v17625/m3475 v17631/m3479 v20766/m3483 v17625/m3487 v20759/m3491 v25589/m3497 v30240/m3500 \
    v17631/m3504 v25589/m3514 v20773/m3516 v30251/m3522 v20766/m3524 v30240/m3528 v30251/m3532 v37\
    819/m3536;v01730/m357;v07422/m1318 v10934/m1342 v10934/m3452 v11765/m3456;v20000/m3537 v20818/\
    m3541 v29663/m3547 v33097/m3554 v20818/m3558 v20891/m3562 v35682/m3568 v35772/m3576 v29663/m35\
    82 v35682/m3588 v35677/m3595 v36160/m3604 v33097/m3608 v35772/m3612 v36160/m3620 v36413/m3626;\
    v01698/m359;v07409/m1319 v10930/m1343 v10930/m3453 v11762/m3458;v19998/m3538 v20815/m3542 v296\
    60/m3548 v33095/m3555 v20815/m3559 v20889/m3563 v35681/m3571 v35771/m3577 v29660/m3583 v35681/\
    m3590 v35676/m3597 v36159/m3605 v33095/m3609 v35771/m3613 v36159/m3621 v36412/m3627;v07434/m13\
    19 v10940/m1343 v10940/m3453 v11766/m3459;v20002/m3538 v20809/m3542 v29668/m3548 v33101/m3555 \
    v20809/m3559 v20885/m3563 v35679/m3571 v35769/m3579 v29668/m3583 v35679/m3590 v35672/m3597 v36\
    155/m3605 v33101/m3609 v35769/m3615 v36155/m3621 v36410/m3627;v20003/m3538 v20813/m3542 v29666\
    /m3548 v33100/m3555 v20813/m3559 v20888/m3563 v35674/m3571 v35764/m3579 v29666/m3583 v35674/m3\
    590 v35673/m3599 v36163/m3605 v33100/m3609 v35764/m3615 v36163/m3621 v36414/m3627;v23613/m353\
    9 v33088/m3545 v33088/m3551 v35464/m3556 v33088/m3560 v35767/m3566 v36149/m3573 v36402/m3580 v\
    33088/m3586 v36149/m3593 v35767/m3600 v36402/m3606 v35464/m3610 v36402/m3618 v36402/m3624 v366\
    87/m3628;v23611/m3540 v33085/m3546 v33085/m3552 v35463/m3557 v33085/m3561 v35766/m3567 v36148/\
    m3575 v36401/m3581 v33085/m3587 v36148/m3594 v35766/m3602 v36401/m3607 v35463/m3611 v36401/m36\
    19 v36401/m3625 v36686/m3629"

/-- The block column at an offset from column 000 in row 044. -/
noncomputable def Row044From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 044 from column 000. -/
def Row044From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 44) (Row044From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row044From000Witnesses[j.val]?.getD []) (Row044From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 044 from column 000. -/
abbrev Row044From000Claim (j : Fin 58) : Prop := Row044From000Test j = true

theorem Row044From000Tail : ∀ j : Fin 14, Row044From000Claim (indexAfter (n := 58) 44 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row044From000Test (indexAfter (n := 58) 44 j))
    (by checked_rfl)

theorem Row044From000Check : ∀ j : Fin 58, 44 ≤ j.val + 0 → Row044From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 44) Row044From000Tail j hupper


theorem Row044From000OK (j : Fin 58) (hupper : 44 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 44).val] = some F ∧
      decodeFlag root block.flags[(Row044From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row044From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row044From000Check j hupper)



/-- The pattern keys and flag relabelings for row 045 starting at column 000. -/
noncomputable def Row045From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16131 v17624 v17625 v20758 v17625 v20758 v25587 \
    v30237 v17631 v25588 v20766 v30239 v20766 v30239 v30250 v37818;v16133 v17627 v17628 v20761 v17\
    628 v20761 v25591 v30242 v17633 v25592 v20769 v30244 v20769 v30244 v30253 v37822;v01713;v0741\
    6 v10936 v10943 v11767;v19999 v20816 v29661 v33086 v20817 v20890 v35679 v35769 v29662 v35682 v\
    35679 v36151 v33096 v35772 v36161 v36406;v01741;v07428 v10947 v10953 v11770;v20001 v20819 v296\
    64 v33089 v20820 v20892 v35680 v35770 v29665 v35683 v35680 v36152 v33098 v35773 v36162 v36407;\
    v07465 v10950 v10968 v11771;v20008 v20810 v29667 v33093 v20811 v20886 v35678 v35768 v29672 v35\
    680 v35674 v36150 v33107 v35770 v36157 v36405;v20009 v20813 v29666 v33092 v20814 v20888 v3567\
    3 v35763 v29671 v35674 v35674 v36153 v33106 v35764 v36163 v36408;v23612 v33086 v33086 v35465 v\
    33087 v35769 v36151 v36403 v33087 v36151 v35769 v36403 v35467 v36406 v36406 v36688;v23614 v330\
    89 v33089 v35466 v33090 v35770 v36152 v36404 v33090 v36152 v35770 v36404 v35468 v36407 v36407 \
    v36689"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16131/m3470 v17624/m3472 v17625/m3480 v20758/m34\
    82 v17625/m3488 v20758/m3490 v25587/m3493 v30237/m3499 v17631/m3507 v25588/m3509 v20766/m3517 \
    v30239/m3519 v20766/m3525 v30239/m3527 v30250/m3529 v37818/m3533;v16133/m3469 v17627/m3472 v17\
    628/m3480 v20761/m3482 v17628/m3489 v20761/m3491 v25591/m3493 v30242/m3498 v17633/m3506 v25592\
    /m3509 v20769/m3517 v30244/m3519 v20769/m3526 v30244/m3528 v30253/m3529 v37822/m3533;v01713/m1\
    298;v07416/m1318 v10936/m1346 v10943/m3454 v11767/m3462;v19999/m3537 v20816/m3541 v29661/m354\
    9 v33086/m3554 v20817/m3558 v20890/m3562 v35679/m3568 v35769/m3576 v29662/m3582 v35682/m3589 v\
    35679/m3595 v36151/m3604 v33096/m3608 v35772/m3614 v36161/m3620 v36406/m3626;v01741/m1298;v074\
    28/m1319 v10947/m1344 v10953/m3455 v11770/m3458;v20001/m3538 v20819/m3543 v29664/m3549 v33089/\
    m3554 v20820/m3559 v20892/m3564 v35680/m3568 v35770/m3576 v29665/m3583 v35683/m3591 v35680/m35\
    96 v36152/m3604 v33098/m3609 v35773/m3613 v36162/m3621 v36407/m3626;v07465/m1318 v10950/m1344 \
    v10968/m3452 v11771/m3460;v20008/m3537 v20810/m3541 v29667/m3549 v33093/m3554 v20811/m3558 v20\
    886/m3562 v35678/m3570 v35768/m3576 v29672/m3584 v35680/m3589 v35674/m3595 v36150/m3604 v33107\
    /m3608 v35770/m3614 v36157/m3620 v36405/m3626;v20009/m3537 v20813/m3543 v29666/m3549 v33092/m3\
    554 v20814/m3558 v20888/m3564 v35673/m3570 v35763/m3578 v29671/m3584 v35674/m3591 v35674/m359\
    8 v36153/m3604 v33106/m3608 v35764/m3616 v36163/m3622 v36408/m3626;v23612/m3539 v33086/m3545 v\
    33086/m3551 v35465/m3556 v33087/m3560 v35769/m3566 v36151/m3572 v36403/m3580 v33087/m3586 v361\
    51/m3593 v35769/m3600 v36403/m3606 v35467/m3610 v36406/m3618 v36406/m3624 v36688/m3628;v23614/\
    m3540 v33089/m3546 v33089/m3552 v35466/m3557 v33090/m3561 v35770/m3567 v36152/m3574 v36404/m35\
    81 v33090/m3587 v36152/m3594 v35770/m3601 v36404/m3607 v35468/m3611 v36407/m3619 v36407/m3625 \
    v36689/m3629"

/-- The block column at an offset from column 000 in row 045. -/
noncomputable def Row045From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 045 from column 000. -/
def Row045From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 45) (Row045From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row045From000Witnesses[j.val]?.getD []) (Row045From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 045 from column 000. -/
abbrev Row045From000Claim (j : Fin 58) : Prop := Row045From000Test j = true

theorem Row045From000Tail : ∀ j : Fin 13, Row045From000Claim (indexAfter (n := 58) 45 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row045From000Test (indexAfter (n := 58) 45 j))
    (by checked_rfl)

theorem Row045From000Check : ∀ j : Fin 58, 45 ≤ j.val + 0 → Row045From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 45) Row045From000Tail j hupper


theorem Row045From000OK (j : Fin 58) (hupper : 45 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 45).val] = some F ∧
      decodeFlag root block.flags[(Row045From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row045From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row045From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows040From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16131 v17624 v17625 v20758 v17625 v20758 v2558\
    7 v30237 v17631 v25588 v20766 v30239 v20766 v30239 v30250 v37818;v01741;v07428 v10947 v10953 v\
    11770;v20001 v20819 v29664 v33089 v20820 v20892 v35680 v35770 v29665 v35683 v35680 v36152 v330\
    98 v35773 v36162 v36407;v01713;v07416 v10936 v10943 v11767;v19999 v20816 v29661 v33086 v20817 \
    v20890 v35679 v35769 v29662 v35682 v35679 v36151 v33096 v35772 v36161 v36406;v07465 v10950 v10\
    968 v11771;v20008 v20810 v29667 v33093 v20811 v20886 v35678 v35768 v29672 v35680 v35674 v3615\
    0 v33107 v35770 v36157 v36405;v20009 v20813 v29666 v33092 v20814 v20888 v35673 v35763 v29671 v\
    35674 v35674 v36153 v33106 v35764 v36163 v36408;v23614 v33089 v33089 v35466 v33090 v35770 v361\
    52 v36404 v33090 v36152 v35770 v36404 v35468 v36407 v36407 v36689;v23612 v33086 v33086 v35465 \
    v33087 v35769 v36151 v36403 v33087 v36151 v35769 v36403 v35467 v36406 v36406 v36688"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16131/m3471 v17624/m3474 v17625/m3481 v20758/m3\
    483 v17625/m3489 v20758/m3491 v25587/m3496 v30237/m3500 v17631/m3508 v25588/m3512 v20766/m351\
    8 v30239/m3521 v20766/m3526 v30239/m3528 v30250/m3531 v37818/m3535;v01741/m1299;v07428/m1318 v\
    10947/m1342 v10953/m3454 v11770/m3456;v20001/m3537 v20819/m3541 v29664/m3547 v33089/m3555 v208\
    20/m3558 v20892/m3562 v35680/m3569 v35770/m3577 v29665/m3582 v35683/m3589 v35680/m3595 v36152/\
    m3605 v33098/m3608 v35773/m3612 v36162/m3620 v36407/m3627;v01713/m1299;v07416/m1319 v10936/m13\
    47 v10943/m3455 v11767/m3463;v19999/m3538 v20816/m3542 v29661/m3550 v33086/m3555 v20817/m3559 \
    v20890/m3563 v35679/m3569 v35769/m3577 v29662/m3583 v35682/m3590 v35679/m3596 v36151/m3605 v33\
    096/m3609 v35772/m3615 v36161/m3621 v36406/m3627;v07465/m1319 v10950/m1345 v10968/m3453 v11771\
    /m3461;v20008/m3538 v20810/m3542 v29667/m3550 v33093/m3555 v20811/m3559 v20886/m3563 v35678/m3\
    571 v35768/m3577 v29672/m3585 v35680/m3590 v35674/m3596 v36150/m3605 v33107/m3609 v35770/m361\
    5 v36157/m3621 v36405/m3627;v20009/m3538 v20813/m3544 v29666/m3550 v33092/m3555 v20814/m3559 v\
    20888/m3565 v35673/m3571 v35763/m3579 v29671/m3585 v35674/m3592 v35674/m3599 v36153/m3605 v331\
    06/m3609 v35764/m3617 v36163/m3623 v36408/m3627;v23614/m3539 v33089/m3545 v33089/m3551 v35466/\
    m3556 v33090/m3560 v35770/m3566 v36152/m3572 v36404/m3580 v33090/m3586 v36152/m3593 v35770/m36\
    00 v36404/m3606 v35468/m3610 v36407/m3618 v36407/m3624 v36689/m3628;v23612/m3540 v33086/m3546 \
    v33086/m3552 v35465/m3557 v33087/m3561 v35769/m3567 v36151/m3574 v36403/m3581 v33087/m3587 v36\
    151/m3594 v35769/m3601 v36403/m3607 v35467/m3611 v36406/m3619 v36406/m3625 v36688/m3629"

/-- The block column at an offset from column 000 in row 046. -/
noncomputable def Row046From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 046 from column 000. -/
def Row046From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 46) (Row046From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row046From000Witnesses[j.val]?.getD []) (Row046From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 046 from column 000. -/
abbrev Row046From000Claim (j : Fin 58) : Prop := Row046From000Test j = true

theorem Row046From000Tail : ∀ j : Fin 12, Row046From000Claim (indexAfter (n := 58) 46 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row046From000Test (indexAfter (n := 58) 46 j))
    (by checked_rfl)

theorem Row046From000Check : ∀ j : Fin 58, 46 ≤ j.val + 0 → Row046From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 46) Row046From000Tail j hupper


theorem Row046From000OK (j : Fin 58) (hupper : 46 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 46).val] = some F ∧
      decodeFlag root block.flags[(Row046From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row046From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row046From000Check j hupper)



/-- The pattern keys and flag relabelings for row 047 starting at column 000. -/
noncomputable def Row047From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00037;v00127;v00817;v00062;v00151;v00834;v0015\
    3;v00780;v00854;v00952;v00965"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00037/m0;v00127/m2;v00817/m2977;v00062/m0;v001\
    51/m2;v00834/m2977;v00153/m3;v00780/m2977;v00854/m2977;v00952/m59;v00965/m59"

/-- The block column at an offset from column 000 in row 047. -/
noncomputable def Row047From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 047 from column 000. -/
def Row047From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 47) (Row047From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row047From000Witnesses[j.val]?.getD []) (Row047From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 047 from column 000. -/
abbrev Row047From000Claim (j : Fin 58) : Prop := Row047From000Test j = true

theorem Row047From000Tail : ∀ j : Fin 11, Row047From000Claim (indexAfter (n := 58) 47 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row047From000Test (indexAfter (n := 58) 47 j))
    (by checked_rfl)

theorem Row047From000Check : ∀ j : Fin 58, 47 ≤ j.val + 0 → Row047From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 47) Row047From000Tail j hupper


theorem Row047From000OK (j : Fin 58) (hupper : 47 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 47).val] = some F ∧
      decodeFlag root block.flags[(Row047From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row047From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row047From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock022.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows048From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00729 v00951;v03812 v04027 v04101 v04600;v001\
    51;v00740 v00964;v03818 v04033 v04106 v04605;v00742 v00917;v03801 v03983 v04082 v04575;v03824 \
    v04047 v04112 v04617;v03855 v04183 v04183 v04672;v03860 v04188 v04188 v04676"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00729/m27 v00951/m59;v03812/m3011 v04027/m301\
    7 v04101/m3022 v04600/m3026;v00151/m2;v00740/m27 v00964/m59;v03818/m3011 v04033/m3017 v04106/m\
    3022 v04605/m3026;v00742/m29 v00917/m60;v03801/m3011 v03983/m3017 v04082/m3022 v04575/m3026;v0\
    3824/m3011 v04047/m3017 v04112/m3022 v04617/m3026;v03855/m489 v04183/m3638 v04183/m3640 v04672\
    /m3645;v03860/m489 v04188/m3638 v04188/m3640 v04676/m3645"

/-- The block column at an offset from column 000 in row 048. -/
noncomputable def Row048From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 048 from column 000. -/
def Row048From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 48) (Row048From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row048From000Witnesses[j.val]?.getD []) (Row048From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 048 from column 000. -/
abbrev Row048From000Claim (j : Fin 58) : Prop := Row048From000Test j = true

theorem Row048From000Tail : ∀ j : Fin 10, Row048From000Claim (indexAfter (n := 58) 48 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row048From000Test (indexAfter (n := 58) 48 j))
    (by checked_rfl)

theorem Row048From000Check : ∀ j : Fin 58, 48 ≤ j.val + 0 → Row048From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 48) Row048From000Tail j hupper


theorem Row048From000OK (j : Fin 58) (hupper : 48 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 48).val] = some F ∧
      decodeFlag root block.flags[(Row048From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row048From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row048From000Check j hupper)



/-- The pattern keys and flag relabelings for row 049 starting at column 000. -/
noncomputable def Row049From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16181 v16236 v16271 v16450 v16271 v16450 v17\
    672 v17757 v16339 v17686 v16563 v17801 v16563 v17801 v17857 v21579;v00834;v03818 v04033 v0410\
    6 v04605;v16182 v16237 v16272 v16451 v16272 v16451 v17673 v17758 v16340 v17687 v16564 v17802 v\
    16564 v17802 v17858 v21580;v03819 v04008 v04083 v04576;v16178 v16232 v16267 v16445 v16262 v164\
    39 v17669 v17753 v16335 v17681 v16558 v17795 v16552 v17788 v17853 v21574;v16183 v16239 v16275 \
    v16455 v16274 v16454 v17674 v17760 v16342 v17689 v16567 v17806 v16568 v17805 v17860 v21582;v16\
    196 v16322 v16322 v16498 v16365 v16600 v17710 v17837 v16365 v17710 v16600 v17837 v16629 v1788\
    1 v17881 v21600;v16197 v16323 v16323 v16499 v16366 v16601 v17711 v17838 v16366 v17711 v16601 v\
    17838 v16630 v17882 v17882 v21601"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16181/m3647 v16236/m3653 v16271/m3659 v16450\
    /m3663 v16271/m3667 v16450/m3671 v17672/m3675 v17757/m3684 v16339/m3694 v17686/m3699 v16563/m3\
    705 v17801/m3709 v16563/m3713 v17801/m3717 v17857/m3721 v21579/m3730;v00834/m2977;v03818/m363\
    0 v04033/m3633 v04106/m3635 v04605/m3642;v16182/m3647 v16237/m3653 v16272/m3659 v16451/m3663 v\
    16272/m3667 v16451/m3671 v17673/m3675 v17758/m3684 v16340/m3694 v17687/m3699 v16564/m3705 v178\
    02/m3709 v16564/m3713 v17802/m3717 v17858/m3721 v21580/m3730;v03819/m3631 v04008/m3633 v04083/\
    m3636 v04576/m3643;v16178/m3648 v16232/m3654 v16267/m3659 v16445/m3663 v16262/m3667 v16439/m36\
    71 v17669/m3677 v17753/m3686 v16335/m3694 v17681/m3700 v16558/m3705 v17795/m3709 v16552/m3713 \
    v17788/m3717 v17853/m3723 v21574/m3732;v16183/m3648 v16239/m3654 v16275/m3659 v16455/m3663 v16\
    274/m3667 v16454/m3671 v17674/m3678 v17760/m3687 v16342/m3693 v17689/m3700 v16567/m3705 v17806\
    /m3709 v16568/m3713 v17805/m3717 v17860/m3724 v21582/m3733;v16196/m3651 v16322/m3657 v16322/m3\
    661 v16498/m3665 v16365/m3669 v16600/m3673 v17710/m3682 v17837/m3691 v16365/m3697 v17710/m370\
    3 v16600/m3707 v17837/m3711 v16629/m3715 v17881/m3719 v17881/m3728 v21600/m3737;v16197/m3651 v\
    16323/m3657 v16323/m3661 v16499/m3665 v16366/m3669 v16601/m3673 v17711/m3682 v17838/m3691 v163\
    66/m3697 v17711/m3703 v16601/m3707 v17838/m3711 v16630/m3715 v17882/m3719 v17882/m3728 v21601/\
    m3737"

/-- The block column at an offset from column 000 in row 049. -/
noncomputable def Row049From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 049 from column 000. -/
def Row049From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 49) (Row049From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row049From000Witnesses[j.val]?.getD []) (Row049From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 049 from column 000. -/
abbrev Row049From000Claim (j : Fin 58) : Prop := Row049From000Test j = true

theorem Row049From000Tail : ∀ j : Fin 9, Row049From000Claim (indexAfter (n := 58) 49 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row049From000Test (indexAfter (n := 58) 49 j))
    (by checked_rfl)

theorem Row049From000Check : ∀ j : Fin 58, 49 ≤ j.val + 0 → Row049From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 49) Row049From000Tail j hupper


theorem Row049From000OK (j : Fin 58) (hupper : 49 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 49).val] = some F ∧
      decodeFlag root block.flags[(Row049From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row049From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row049From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows048From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00037;v00127;v00817;v00153;v00780;v00854;v0\
    0965;v00952"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00037/m1;v00127/m4;v00817/m2978;v00153/m6;v\
    00780/m2978;v00854/m2978;v00965/m59;v00952/m61"

/-- The block column at an offset from column 000 in row 050. -/
noncomputable def Row050From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 050 from column 000. -/
def Row050From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 50) (Row050From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row050From000Witnesses[j.val]?.getD []) (Row050From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 050 from column 000. -/
abbrev Row050From000Claim (j : Fin 58) : Prop := Row050From000Test j = true

theorem Row050From000Tail : ∀ j : Fin 8, Row050From000Claim (indexAfter (n := 58) 50 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row050From000Test (indexAfter (n := 58) 50 j))
    (by checked_rfl)

theorem Row050From000Check : ∀ j : Fin 58, 50 ≤ j.val + 0 → Row050From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 50) Row050From000Tail j hupper


theorem Row050From000OK (j : Fin 58) (hupper : 50 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 50).val] = some F ∧
      decodeFlag root block.flags[(Row050From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row050From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row050From000Check j hupper)



/-- The pattern keys and flag relabelings for row 051 starting at column 000. -/
noncomputable def Row051From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00729 v00951;v03812 v04027 v04101 v04600;v\
    00742 v00917;v03801 v03983 v04082 v04575;v03824 v04047 v04112 v04617;v03860 v04188 v04188 v046\
    76;v03855 v04183 v04183 v04672"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00729/m30 v00951/m61;v03812/m3013 v04027/m\
    3018 v04101/m3024 v04600/m3028;v00742/m2976 v00917/m62;v03801/m3013 v03983/m3018 v04082/m3024 \
    v04575/m3028;v03824/m3013 v04047/m3018 v04112/m3024 v04617/m3028;v03860/m489 v04188/m3638 v041\
    88/m3640 v04676/m3645;v03855/m491 v04183/m3639 v04183/m3641 v04672/m3646"

/-- The block column at an offset from column 000 in row 051. -/
noncomputable def Row051From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 051 from column 000. -/
def Row051From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 51) (Row051From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row051From000Witnesses[j.val]?.getD []) (Row051From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 051 from column 000. -/
abbrev Row051From000Claim (j : Fin 58) : Prop := Row051From000Test j = true

theorem Row051From000Tail : ∀ j : Fin 7, Row051From000Claim (indexAfter (n := 58) 51 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row051From000Test (indexAfter (n := 58) 51 j))
    (by checked_rfl)

theorem Row051From000Check : ∀ j : Fin 58, 51 ≤ j.val + 0 → Row051From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 51) Row051From000Tail j hupper


theorem Row051From000OK (j : Fin 58) (hupper : 51 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 51).val] = some F ∧
      decodeFlag root block.flags[(Row051From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row051From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row051From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows048From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16181 v16236 v16271 v16450 v16271 v16450 \
    v17672 v17757 v16339 v17686 v16563 v17801 v16563 v17801 v17857 v21579;v03819 v04008 v04083 v04\
    576;v16178 v16232 v16267 v16445 v16262 v16439 v17669 v17753 v16335 v17681 v16558 v17795 v1655\
    2 v17788 v17853 v21574;v16183 v16239 v16275 v16455 v16274 v16454 v17674 v17760 v16342 v17689 v\
    16567 v17806 v16568 v17805 v17860 v21582;v16197 v16323 v16323 v16499 v16366 v16601 v17711 v178\
    38 v16366 v17711 v16601 v17838 v16630 v17882 v17882 v21601;v16196 v16322 v16322 v16498 v16365 \
    v16600 v17710 v17837 v16365 v17710 v16600 v17837 v16629 v17881 v17881 v21600"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16181/m3649 v16236/m3655 v16271/m3660 v16\
    450/m3664 v16271/m3668 v16450/m3672 v17672/m3679 v17757/m3688 v16339/m3696 v17686/m3701 v16563\
    /m3706 v17801/m3710 v16563/m3714 v17801/m3718 v17857/m3725 v21579/m3734;v03819/m3632 v04008/m3\
    634 v04083/m3637 v04576/m3644;v16178/m3650 v16232/m3656 v16267/m3660 v16445/m3664 v16262/m366\
    8 v16439/m3672 v17669/m3680 v17753/m3689 v16335/m3696 v17681/m3702 v16558/m3706 v17795/m3710 v\
    16552/m3714 v17788/m3718 v17853/m3726 v21574/m3735;v16183/m3650 v16239/m3656 v16275/m3660 v164\
    55/m3664 v16274/m3668 v16454/m3672 v17674/m3681 v17760/m3690 v16342/m3695 v17689/m3702 v16567/\
    m3706 v17806/m3710 v16568/m3714 v17805/m3718 v17860/m3727 v21582/m3736;v16197/m3651 v16323/m36\
    57 v16323/m3661 v16499/m3665 v16366/m3669 v16601/m3673 v17711/m3682 v17838/m3691 v16366/m3697 \
    v17711/m3703 v16601/m3707 v17838/m3711 v16630/m3715 v17882/m3719 v17882/m3728 v21601/m3737;v16\
    196/m3652 v16322/m3658 v16322/m3662 v16498/m3666 v16365/m3670 v16600/m3674 v17710/m3683 v17837\
    /m3692 v16365/m3698 v17710/m3704 v16600/m3708 v17837/m3712 v16629/m3716 v17881/m3720 v17881/m3\
    729 v21600/m3738"

/-- The block column at an offset from column 000 in row 052. -/
noncomputable def Row052From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 052 from column 000. -/
def Row052From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 52) (Row052From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row052From000Witnesses[j.val]?.getD []) (Row052From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 052 from column 000. -/
abbrev Row052From000Claim (j : Fin 58) : Prop := Row052From000Test j = true

theorem Row052From000Tail : ∀ j : Fin 6, Row052From000Claim (indexAfter (n := 58) 52 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row052From000Test (indexAfter (n := 58) 52 j))
    (by checked_rfl)

theorem Row052From000Check : ∀ j : Fin 58, 52 ≤ j.val + 0 → Row052From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 52) Row052From000Tail j hupper


theorem Row052From000OK (j : Fin 58) (hupper : 52 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 52).val] = some F ∧
      decodeFlag root block.flags[(Row052From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row052From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row052From000Check j hupper)



/-- The pattern keys and flag relabelings for row 053 starting at column 000. -/
noncomputable def Row053From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00744 v00899;v03802 v03976 v04076 v\
      04569;v03825 v04020 v04095 v04594;v03861 v04165 v04165 v04656;v03861 v04165 v04165 v0465\
      6"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00744/m35 v00899/m59;v03802/m3014 v03976\
    /m3017 v04076/m3022 v04569/m3026;v03825/m3014 v04020/m3017 v04095/m3021 v04594/m3025;v03861/m3\
    016 v04165/m3019 v04165/m497 v04656/m3029;v03861/m493 v04165/m3020 v04165/m498 v04656/m3030"

/-- The block column at an offset from column 000 in row 053. -/
noncomputable def Row053From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 053 from column 000. -/
def Row053From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 53) (Row053From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row053From000Witnesses[j.val]?.getD []) (Row053From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 053 from column 000. -/
abbrev Row053From000Claim (j : Fin 58) : Prop := Row053From000Test j = true

theorem Row053From000Tail : ∀ j : Fin 5, Row053From000Claim (indexAfter (n := 58) 53 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row053From000Test (indexAfter (n := 58) 53 j))
    (by checked_rfl)

theorem Row053From000Check : ∀ j : Fin 58, 53 ≤ j.val + 0 → Row053From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 53) Row053From000Tail j hupper


theorem Row053From000OK (j : Fin 58) (hupper : 53 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 53).val] = some F ∧
      decodeFlag root block.flags[(Row053From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row053From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row053From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows048From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16177 v16231 v16261 v16438 v16261 v1643\
    8 v17668 v17752 v16334 v17680 v16551 v17787 v16551 v17787 v17852 v21573;v16180 v16235 v16265 v\
    16443 v16269 v16448 v17671 v17756 v16337 v17684 v16555 v17792 v16562 v17798 v17856 v21577;v161\
    88 v16307 v16307 v16487 v16356 v16589 v17701 v17826 v16356 v17701 v16589 v17826 v16625 v17875 \
    v17875 v21595;v16188 v16307 v16307 v16487 v16356 v16589 v17701 v17826 v16356 v17701 v16589 v17\
    826 v16625 v17875 v17875 v21595"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16177/m3647 v16231/m3653 v16261/m3659 v\
    16438/m3663 v16261/m3667 v16438/m3671 v17668/m3675 v17752/m3684 v16334/m3694 v17680/m3699 v165\
    51/m3705 v17787/m3709 v16551/m3713 v17787/m3717 v17852/m3721 v21573/m3730;v16180/m3647 v16235/\
    m3653 v16265/m3659 v16443/m3663 v16269/m3667 v16448/m3671 v17671/m3676 v17756/m3685 v16337/m36\
    93 v17684/m3699 v16555/m3705 v17792/m3709 v16562/m3713 v17798/m3717 v17856/m3722 v21577/m3731;\
    v16188/m3651 v16307/m3657 v16307/m3661 v16487/m3665 v16356/m3669 v16589/m3673 v17701/m3682 v17\
    826/m3691 v16356/m3697 v17701/m3703 v16589/m3707 v17826/m3711 v16625/m3715 v17875/m3719 v17875\
    /m3728 v21595/m3737;v16188/m3652 v16307/m3658 v16307/m3662 v16487/m3666 v16356/m3670 v16589/m3\
    674 v17701/m3683 v17826/m3692 v16356/m3698 v17701/m3704 v16589/m3708 v17826/m3712 v16625/m371\
    6 v17875/m3720 v17875/m3729 v21595/m3738"

/-- The block column at an offset from column 000 in row 054. -/
noncomputable def Row054From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 054 from column 000. -/
def Row054From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 54) (Row054From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row054From000Witnesses[j.val]?.getD []) (Row054From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 054 from column 000. -/
abbrev Row054From000Claim (j : Fin 58) : Prop := Row054From000Test j = true

theorem Row054From000Tail : ∀ j : Fin 4, Row054From000Claim (indexAfter (n := 58) 54 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row054From000Test (indexAfter (n := 58) 54 j))
    (by checked_rfl)

theorem Row054From000Check : ∀ j : Fin 58, 54 ≤ j.val + 0 → Row054From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 54) Row054From000Tail j hupper


theorem Row054From000OK (j : Fin 58) (hupper : 54 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 54).val] = some F ∧
      decodeFlag root block.flags[(Row054From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row054From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row054From000Check j hupper)



/-- The pattern keys and flag relabelings for row 055 starting at column 000. -/
noncomputable def Row055From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16185 v16243 v16280 v16464 v16280 v164\
    64 v17678 v17766 v16346 v17695 v16577 v17818 v16577 v17818 v17866 v21590;v16198 v16325 v16325 \
    v16501 v16369 v16605 v17713 v17841 v16369 v17713 v16605 v17841 v16632 v17885 v17885 v21603;v16\
    198 v16325 v16325 v16501 v16369 v16605 v17713 v17841 v16369 v17713 v16605 v17841 v16632 v1788\
    5 v17885 v21603"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16185/m3647 v16243/m3653 v16280/m\
      3659 v16464/m3663 v16280/m3667 v16464/m3671 v17678/m3675 v17766/m3684 v16346/m3694 v1769\
      5/m3699 v16577/m3705 v17818/m3709 v16577/m3713 v17818/m3717 v17866/m3721 v21590/m3730;v1\
      6198/m3651 v16325/m3657 v16325/m3661 v16501/m3665 v16369/m3669 v16605/m3673 v17713/m368\
      2 v17841/m3691 v16369/m3697 v17713/m3703 v16605/m3707 v17841/m3711 v16632/m3715 v17885/m\
      3719 v17885/m3728 v21603/m3737;v16198/m3652 v16325/m3658 v16325/m3662 v16501/m3666 v1636\
      9/m3670 v16605/m3674 v17713/m3683 v17841/m3692 v16369/m3698 v17713/m3704 v16605/m3708 v1\
      7841/m3712 v16632/m3716 v17885/m3720 v17885/m3729 v21603/m3738"

/-- The block column at an offset from column 000 in row 055. -/
noncomputable def Row055From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 055 from column 000. -/
def Row055From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 55) (Row055From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row055From000Witnesses[j.val]?.getD []) (Row055From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 055 from column 000. -/
abbrev Row055From000Claim (j : Fin 58) : Prop := Row055From000Test j = true

theorem Row055From000Tail : ∀ j : Fin 3, Row055From000Claim (indexAfter (n := 58) 55 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row055From000Test (indexAfter (n := 58) 55 j))
    (by checked_rfl)

theorem Row055From000Check : ∀ j : Fin 58, 55 ≤ j.val + 0 → Row055From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 55) Row055From000Tail j hupper


theorem Row055From000OK (j : Fin 58) (hupper : 55 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 55).val] = some F ∧
      decodeFlag root block.flags[(Row055From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row055From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row055From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows056From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16209 v16390 v16390 v16661 v16390 v16\
    661 v17726 v17908 v16390 v17726 v16661 v17908 v16661 v17908 v17908 v21615;v16210 v16391 v1639\
    1 v16662 v16391 v16662 v17727 v17909 v16391 v17727 v16662 v17909 v16662 v17909 v17909 v21616"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16209/m3739 v16390/m3741 v16390/m374\
    3 v16661/m3745 v16390/m3747 v16661/m3749 v17726/m3751 v17908/m3753 v16390/m3755 v17726/m3757 v\
    16661/m3759 v17908/m3761 v16661/m3763 v17908/m3765 v17908/m3767 v21615/m3769;v16210/m3739 v163\
    91/m3741 v16391/m3743 v16662/m3745 v16391/m3747 v16662/m3749 v17727/m3751 v17909/m3753 v16391/\
    m3755 v17727/m3757 v16662/m3759 v17909/m3761 v16662/m3763 v17909/m3765 v17909/m3767 v21616/m37\
    69"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 056 from column 000. -/
def Row056From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 56) (Row056From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row056From000Witnesses[j.val]?.getD []) (Row056From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 056 from column 000. -/
abbrev Row056From000Claim (j : Fin 58) : Prop := Row056From000Test j = true

theorem Row056From000Tail : ∀ j : Fin 2, Row056From000Claim (indexAfter (n := 58) 56 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row056From000Test (indexAfter (n := 58) 56 j))
    (by checked_rfl)

theorem Row056From000Check : ∀ j : Fin 58, 56 ≤ j.val + 0 → Row056From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 56) Row056From000Tail j hupper


theorem Row056From000OK (j : Fin 58) (hupper : 56 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 56).val] = some F ∧
      decodeFlag root block.flags[(Row056From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row056From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16209 v16390 v16390 v16661 v16390 v1\
    6661 v17726 v17908 v16390 v17726 v16661 v17908 v16661 v17908 v17908 v21615"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16209/m3740 v16390/m3742 v16390/m374\
    4 v16661/m3746 v16390/m3748 v16661/m3750 v17726/m3752 v17908/m3754 v16390/m3756 v17726/m3758 v\
    16661/m3760 v17908/m3762 v16661/m3764 v17908/m3766 v17908/m3768 v21615/m3770"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 057 from column 000. -/
def Row057From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 57) (Row057From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row057From000Witnesses[j.val]?.getD []) (Row057From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 057 from column 000. -/
abbrev Row057From000Claim (j : Fin 58) : Prop := Row057From000Test j = true

theorem Row057From000Tail : ∀ j : Fin 1, Row057From000Claim (indexAfter (n := 58) 57 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row057From000Test (indexAfter (n := 58) 57 j))
    (by checked_rfl)

theorem Row057From000Check : ∀ j : Fin 58, 57 ≤ j.val + 0 → Row057From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 57) Row057From000Tail j hupper


theorem Row057From000OK (j : Fin 58) (hupper : 57 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 57).val] = some F ∧
      decodeFlag root block.flags[(Row057From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row057From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block022.Rows056From000
end
end
end
