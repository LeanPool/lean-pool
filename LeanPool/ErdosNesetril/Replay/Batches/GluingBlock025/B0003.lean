/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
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
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P008
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P012
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P072

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock025.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows032From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18294 v18732 v19219 v19754 v19219 v19754 v20891 v21039 v2\
    5660 v26313 v26157 v27107 v26157 v27107 v30656 v31182;v18295 v18733 v19220 v19755 v19222 v1975\
    7 v20892 v21040 v25662 v26310 v26148 v27105 v26159 v27111 v30653 v31179;v09771 v10330 v10969 v\
    11242;v19048 v19138 v21093 v21113 v19222 v19290 v21184 v21221 v27781 v27963 v33327 v33428 v278\
    12 v28029 v33572 v33728;v09748 v10297 v10941 v11222;v19041 v19131 v21092 v21112 v19219 v19287 \
    v21182 v21219 v27779 v27960 v33321 v33423 v27810 v28027 v33567 v33723;v09775 v10396 v10970 v11\
    195;v19030 v19120 v21093 v21110 v19211 v19279 v21175 v21207 v27772 v27951 v33327 v33410 v2780\
    3 v28002 v33554 v33710;v09766 v10390 v10942 v11162;v19023 v19113 v21092 v21109 v19205 v19273 v\
    21170 v21199 v27765 v27943 v33321 v33402 v27796 v27985 v33546 v33702;v19036 v19126 v21094 v211\
    11 v19215 v19283 v21177 v21212 v27777 v27951 v33313 v33393 v27808 v28009 v33537 v33693;v20223 \
    v20484 v21175 v21285 v20668 v20717 v21396 v21440 v29732 v30018 v33554 v34066 v29935 v30138 v34\
    413 v34512;v20210 v20469 v21170 v21279 v20662 v20713 v21392 v21437 v29717 v30013 v33546 v3405\
    7 v29923 v30129 v34408 v34508;v20223 v20484 v21171 v21280 v20668 v20717 v21393 v21438 v29725 v\
    30006 v33527 v34036 v29930 v30134 v34401 v34503;v20231 v20497 v21184 v21297 v20668 v20709 v213\
    96 v21433 v29747 v30019 v33572 v34092 v29935 v30116 v34413 v34495;v20227 v20493 v21182 v21295 \
    v20662 v20702 v21392 v21428 v29738 v30007 v33567 v34087 v29923 v30099 v34408 v34488;v20231 v20\
    497 v21183 v21296 v20668 v20709 v21393 v21429 v29743 v30014 v33561 v34081 v29930 v30108 v3440\
    1 v34480;v27455 v28445 v27775 v29096 v29672 v34950 v35674 v35885 v27772 v33326 v27959 v33426 v\
    29747 v39152 v35724 v39915;v27445 v28437 v27763 v29087 v29662 v34954 v35679 v35891 v27758 v333\
    12 v27953 v33415 v29735 v39143 v35720 v39908;v27451 v28466 v27775 v29125 v29671 v34959 v35674 \
    v35907 v27768 v33325 v27947 v33408 v29745 v39173 v35697 v39933;v27450 v28467 v27779 v29126 v29\
    662 v34945 v35682 v35905 v27767 v33332 v27957 v33433 v29740 v39185 v35723 v39942;v27452 v2846\
    5 v27770 v29124 v29672 v34938 v35680 v35901 v27769 v33311 v27949 v33391 v29746 v39160 v35706 v\
    39924"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18294/m5177 v18732/m5190 v19219/m5203 v19754/m5223 v19219\
    /m5240 v19754/m5263 v20891/m5278 v21039/m5318 v25660/m5348 v26313/m5362 v26157/m5376 v27107/m5\
    388 v26157/m5397 v27107/m5410 v30656/m5419 v31182/m5438;v18295/m5177 v18733/m5190 v19220/m520\
    3 v19755/m5223 v19222/m5240 v19757/m5263 v20892/m5279 v21040/m5319 v25662/m5347 v26310/m5363 v\
    26148/m5376 v27105/m5388 v26159/m5397 v27111/m5410 v30653/m5422 v31179/m5441;v09771/m5138 v103\
    30/m5141 v10969/m5153 v11242/m5172;v19048/m5179 v19138/m5192 v21093/m5207 v21113/m5225 v19222/\
    m5242 v19290/m5265 v21184/m5288 v21221/m5326 v27781/m5350 v27963/m5364 v33327/m5377 v33428/m53\
    89 v27812/m5399 v28029/m5411 v33572/m5423 v33728/m5442;v09748/m5138 v10297/m5141 v10941/m5153 \
    v11222/m5172;v19041/m5179 v19131/m5192 v21092/m5205 v21112/m5225 v19219/m5242 v19287/m5265 v21\
    182/m5286 v21219/m5326 v27779/m5350 v27960/m5364 v33321/m5377 v33423/m5389 v27810/m5399 v28027\
    /m5411 v33567/m5423 v33723/m5442;v09775/m5138 v10396/m5141 v10970/m5155 v11195/m5172;v19030/m5\
    179 v19120/m5192 v21093/m5209 v21110/m5225 v19211/m5242 v19279/m5265 v21175/m5288 v21207/m532\
    6 v27772/m5349 v27951/m5365 v33327/m5378 v33410/m5389 v27803/m5398 v28002/m5411 v33554/m5423 v\
    33710/m5442;v09766/m5138 v10390/m5141 v10942/m5155 v11162/m5172;v19023/m5179 v19113/m5192 v210\
    92/m5210 v21109/m5225 v19205/m5242 v19273/m5265 v21170/m5288 v21199/m5326 v27765/m5349 v27943/\
    m5365 v33321/m5378 v33402/m5389 v27796/m5398 v27985/m5411 v33546/m5423 v33702/m5442;v19036/m51\
    79 v19126/m5192 v21094/m5209 v21111/m5225 v19215/m5242 v19283/m5265 v21177/m5286 v21212/m5326 \
    v27777/m5349 v27951/m5364 v33313/m5378 v33393/m5389 v27808/m5398 v28009/m5411 v33537/m5423 v33\
    693/m5442;v20223/m5180 v20484/m5193 v21175/m5211 v21285/m5227 v20668/m5244 v20717/m5267 v21396\
    /m5290 v21440/m5328 v29732/m5351 v30018/m5366 v33554/m5379 v34066/m5390 v29935/m5400 v30138/m5\
    412 v34413/m5424 v34512/m5443;v20210/m5180 v20469/m5193 v21170/m5211 v21279/m5227 v20662/m524\
    4 v20713/m5267 v21392/m5290 v21437/m5328 v29717/m5351 v30013/m5366 v33546/m5379 v34057/m5390 v\
    29923/m5400 v30129/m5412 v34408/m5424 v34508/m5443;v20223/m5181 v20484/m5194 v21171/m5212 v212\
    80/m5228 v20668/m5246 v20717/m5269 v21393/m5293 v21438/m5331 v29725/m5351 v30006/m5366 v33527/\
    m5379 v34036/m5390 v29930/m5400 v30134/m5412 v34401/m5425 v34503/m5444;v20231/m5180 v20497/m51\
    93 v21184/m5211 v21297/m5227 v20668/m5248 v20709/m5267 v21396/m5296 v21433/m5328 v29747/m5351 \
    v30019/m5367 v33572/m5379 v34092/m5390 v29935/m5401 v30116/m5412 v34413/m5426 v34495/m5443;v20\
    227/m5180 v20493/m5193 v21182/m5211 v21295/m5227 v20662/m5248 v20702/m5267 v21392/m5296 v21428\
    /m5328 v29738/m5351 v30007/m5367 v33567/m5379 v34087/m5390 v29923/m5401 v30099/m5412 v34408/m5\
    426 v34488/m5443;v20231/m5181 v20497/m5194 v21183/m5211 v21296/m5227 v20668/m5250 v20709/m526\
    9 v21393/m5298 v21429/m5331 v29743/m5351 v30014/m5367 v33561/m5379 v34081/m5390 v29930/m5401 v\
    30108/m5412 v34401/m5427 v34480/m5444;v27455/m5187 v28445/m5200 v27775/m5219 v29096/m5237 v296\
    72/m5259 v34950/m5275 v35674/m5309 v35885/m5342 v27772/m5359 v33326/m5373 v27959/m5386 v33426/\
    m5395 v29747/m5407 v39152/m5417 v35724/m5435 v39915/m5452;v27445/m5187 v28437/m5200 v27763/m52\
    19 v29087/m5237 v29662/m5257 v34954/m5275 v35679/m5309 v35891/m5342 v27758/m5359 v33312/m5373 \
    v27953/m5386 v33415/m5395 v29735/m5407 v39143/m5417 v35720/m5435 v39908/m5452;v27451/m5187 v28\
    466/m5200 v27775/m5220 v29125/m5237 v29671/m5259 v34959/m5275 v35674/m5313 v35907/m5342 v27768\
    /m5359 v33325/m5374 v27947/m5386 v33408/m5395 v29745/m5407 v39173/m5417 v35697/m5435 v39933/m5\
    452;v27450/m5187 v28467/m5200 v27779/m5220 v29126/m5237 v29662/m5259 v34945/m5275 v35682/m531\
    3 v35905/m5342 v27767/m5359 v33332/m5374 v27957/m5386 v33433/m5395 v29740/m5407 v39185/m5417 v\
    35723/m5435 v39942/m5452;v27452/m5187 v28465/m5200 v27770/m5220 v29124/m5237 v29672/m5257 v349\
    38/m5275 v35680/m5314 v35901/m5343 v27769/m5359 v33311/m5374 v27949/m5385 v33391/m5395 v29746/\
    m5407 v39160/m5417 v35706/m5436 v39924/m5453"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18297 v18735 v19222 v19757 v19222 v19757 v20892 v21040 v\
    25667 v26309 v26149 v27109 v26149 v27109 v30652 v31178;v09778 v10337 v10969 v11242;v19049 v191\
    39 v21098 v21120 v19222 v19290 v21184 v21221 v27772 v27959 v33326 v33426 v27803 v28019 v33570 \
    v33726;v09756 v10304 v10951 v11229;v19042 v19132 v21094 v21119 v19220 v19288 v21183 v21220 v27\
    770 v27958 v33320 v33421 v27801 v28018 v33565 v33721;v09797 v10409 v10970 v11195;v19031 v1912\
    1 v21097 v21117 v19211 v19279 v21175 v21207 v27768 v27947 v33325 v33408 v27799 v27998 v33552 v\
    33708;v09776 v10397 v10952 v11169;v19024 v19114 v21093 v21110 v19206 v19274 v21171 v21200 v277\
    61 v27939 v33319 v33400 v27792 v27981 v33544 v33700;v19037 v19127 v21098 v21118 v19215 v19283 \
    v21177 v21212 v27769 v27949 v33311 v33391 v27800 v28005 v33535 v33691;v20224 v20485 v21176 v21\
    286 v20668 v20717 v21396 v21440 v29730 v30017 v33553 v34065 v29933 v30136 v34412 v34511;v2021\
    1 v20470 v21172 v21281 v20663 v20714 v21393 v21438 v29715 v30012 v33545 v34056 v29921 v30127 v\
    34407 v34507;v20224 v20485 v21172 v21281 v20668 v20717 v21393 v21438 v29723 v30005 v33526 v340\
    35 v29928 v30132 v34400 v34502;v20232 v20498 v21186 v21299 v20668 v20709 v21396 v21433 v29745 \
    v30017 v33571 v34091 v29933 v30114 v34412 v34494;v20228 v20494 v21184 v21297 v20663 v20703 v21\
    393 v21429 v29736 v30005 v33566 v34086 v29921 v30097 v34407 v34487;v20232 v20498 v21184 v2129\
    7 v20668 v20709 v21393 v21429 v29741 v30012 v33560 v34080 v29928 v30106 v34400 v34479;v27459 v\
    28446 v27776 v29097 v29672 v34950 v35674 v35885 v27781 v33327 v27963 v33428 v29732 v39151 v357\
    18 v39914;v27448 v28438 v27764 v29088 v29665 v34955 v35680 v35892 v27764 v33313 v27955 v33417 \
    v29727 v39142 v35715 v39907;v27463 v28470 v27777 v29129 v29671 v34959 v35674 v35907 v27772 v33\
    327 v27951 v33410 v29730 v39172 v35695 v39932;v27459 v28471 v27781 v29130 v29665 v34946 v3568\
    3 v35906 v27776 v33334 v27963 v33438 v29728 v39184 v35717 v39940;v27463 v28469 v27772 v29128 v\
    29672 v34938 v35680 v35901 v27777 v33313 v27951 v33393 v29731 v39159 v35703 v39923"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18297/m5177 v18735/m5190 v19222/m5204 v19757/m5224 v1922\
    2/m5241 v19757/m5264 v20892/m5283 v21040/m5323 v25667/m5348 v26309/m5362 v26149/m5376 v27109/m\
    5388 v26149/m5397 v27109/m5410 v30652/m5419 v31178/m5438;v09778/m5136 v10337/m5141 v10969/m515\
    4 v11242/m5173;v19049/m5179 v19139/m5192 v21098/m5205 v21120/m5225 v19222/m5243 v19290/m5266 v\
    21184/m5289 v21221/m5327 v27772/m5350 v27959/m5365 v33326/m5377 v33426/m5389 v27803/m5399 v280\
    19/m5411 v33570/m5423 v33726/m5442;v09756/m5139 v10304/m5141 v10951/m5153 v11229/m5172;v19042/\
    m5179 v19132/m5192 v21094/m5205 v21119/m5225 v19220/m5242 v19288/m5265 v21183/m5286 v21220/m53\
    27 v27770/m5350 v27958/m5364 v33320/m5377 v33421/m5389 v27801/m5399 v28018/m5411 v33565/m5423 \
    v33721/m5442;v09797/m5138 v10409/m5141 v10970/m5156 v11195/m5173;v19031/m5179 v19121/m5192 v21\
    097/m5210 v21117/m5225 v19211/m5243 v19279/m5266 v21175/m5289 v21207/m5327 v27768/m5350 v27947\
    /m5365 v33325/m5378 v33408/m5389 v27799/m5399 v27998/m5411 v33552/m5423 v33708/m5442;v09776/m5\
    139 v10397/m5142 v10952/m5155 v11169/m5172;v19024/m5179 v19114/m5192 v21093/m5210 v21110/m522\
    6 v19206/m5242 v19274/m5265 v21171/m5288 v21200/m5326 v27761/m5349 v27939/m5365 v33319/m5378 v\
    33400/m5389 v27792/m5398 v27981/m5411 v33544/m5423 v33700/m5442;v19037/m5179 v19127/m5192 v210\
    98/m5209 v21118/m5225 v19215/m5243 v19283/m5266 v21177/m5287 v21212/m5327 v27769/m5350 v27949/\
    m5364 v33311/m5378 v33391/m5389 v27800/m5399 v28005/m5411 v33535/m5423 v33691/m5442;v20224/m51\
    80 v20485/m5193 v21176/m5211 v21286/m5227 v20668/m5245 v20717/m5268 v21396/m5292 v21440/m5330 \
    v29730/m5351 v30017/m5366 v33553/m5379 v34065/m5390 v29933/m5400 v30136/m5412 v34412/m5424 v34\
    511/m5443;v20211/m5180 v20470/m5193 v21172/m5211 v21281/m5227 v20663/m5244 v20714/m5267 v21393\
    /m5290 v21438/m5328 v29715/m5351 v30012/m5366 v33545/m5379 v34056/m5390 v29921/m5400 v30127/m5\
    412 v34407/m5424 v34507/m5443;v20224/m5181 v20485/m5194 v21172/m5212 v21281/m5228 v20668/m524\
    7 v20717/m5270 v21393/m5295 v21438/m5332 v29723/m5351 v30005/m5366 v33526/m5379 v34035/m5390 v\
    29928/m5400 v30132/m5412 v34400/m5425 v34502/m5444;v20232/m5180 v20498/m5193 v21186/m5211 v212\
    99/m5227 v20668/m5249 v20709/m5268 v21396/m5297 v21433/m5330 v29745/m5351 v30017/m5367 v33571/\
    m5379 v34091/m5390 v29933/m5401 v30114/m5412 v34412/m5426 v34494/m5443;v20228/m5180 v20494/m51\
    93 v21184/m5213 v21297/m5229 v20663/m5248 v20703/m5267 v21393/m5296 v21429/m5328 v29736/m5351 \
    v30005/m5367 v33566/m5379 v34086/m5390 v29921/m5401 v30097/m5412 v34407/m5426 v34487/m5443;v20\
    232/m5181 v20498/m5194 v21184/m5214 v21297/m5230 v20668/m5251 v20709/m5270 v21393/m5299 v21429\
    /m5332 v29741/m5351 v30012/m5367 v33560/m5379 v34080/m5390 v29928/m5401 v30106/m5412 v34400/m5\
    427 v34479/m5444;v27459/m5186 v28446/m5200 v27776/m5219 v29097/m5237 v29672/m5260 v34950/m527\
    6 v35674/m5311 v35885/m5344 v27781/m5359 v33327/m5373 v27963/m5385 v33428/m5395 v29732/m5407 v\
    39151/m5417 v35718/m5435 v39914/m5452;v27448/m5186 v28438/m5200 v27764/m5219 v29088/m5237 v296\
    65/m5257 v34955/m5275 v35680/m5309 v35892/m5342 v27764/m5359 v33313/m5373 v27955/m5385 v33417/\
    m5395 v29727/m5407 v39142/m5417 v35715/m5435 v39907/m5452;v27463/m5187 v28470/m5200 v27777/m52\
    20 v29129/m5237 v29671/m5260 v34959/m5276 v35674/m5315 v35907/m5344 v27772/m5358 v33327/m5374 \
    v27951/m5386 v33410/m5395 v29730/m5407 v39172/m5417 v35695/m5435 v39932/m5452;v27459/m5187 v28\
    471/m5200 v27781/m5219 v29130/m5237 v29665/m5259 v34946/m5275 v35683/m5314 v35906/m5344 v27776\
    /m5359 v33334/m5373 v27963/m5386 v33438/m5395 v29728/m5407 v39184/m5417 v35717/m5435 v39940/m5\
    452;v27463/m5186 v28469/m5200 v27772/m5220 v29128/m5237 v29672/m5258 v34938/m5276 v35680/m531\
    6 v35901/m5345 v27777/m5358 v33313/m5374 v27951/m5385 v33393/m5395 v29731/m5407 v39159/m5417 v\
    35703/m5436 v39923/m5453"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows032From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01697 v03224;v07439 v08468 v10958 v11070;v01729 v03240;\
    v07452 v08475 v10964 v11075;v01714 v03134;v07414 v08374 v10941 v11038;v01742 v03184;v07426 v08\
    388 v10951 v11045;v07463 v08434 v10969 v11063;v10930 v11200 v11762 v11826;v10936 v11206 v1176\
    7 v11831;v10943 v11213 v11767 v11831;v10934 v11139 v11765 v11813;v10947 v11146 v11770 v11820;v\
    10953 v11180 v11770 v11820;v07595 v10310 v10402 v13570;v07608 v10350 v10350 v13576;v07571 v103\
    16 v10369 v13530;v07582 v10322 v10336 v13542;v07617 v10336 v10408 v13596"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01697/m357 v03224/m398;v07439/m5038 v08468/m5056 v10958\
    /m5075 v11070/m5107;v01729/m357 v03240/m398;v07452/m5038 v08475/m5056 v10964/m5075 v11075/m510\
    7;v01714/m358 v03134/m399;v07414/m5038 v08374/m5056 v10941/m5075 v11038/m5107;v01742/m358 v031\
    84/m401;v07426/m5039 v08388/m5057 v10951/m5077 v11045/m5109;v07463/m5038 v08434/m5056 v10969/m\
    5075 v11063/m5107;v10930/m3454 v11200/m5060 v11762/m5090 v11826/m5113;v10936/m3452 v11206/m506\
    0 v11767/m5080 v11831/m5113;v10943/m3452 v11213/m5060 v11767/m5081 v11831/m5166;v10934/m3454 v\
    11139/m5060 v11765/m5090 v11813/m5113;v10947/m3454 v11146/m5061 v11770/m5161 v11820/m5116;v109\
    53/m3452 v11180/m5060 v11770/m5090 v11820/m5117;v07595/m5048 v10310/m5064 v10402/m5101 v13570/\
    m5127;v07608/m5049 v10350/m5064 v10350/m5100 v13576/m5128;v07571/m5048 v10316/m5065 v10369/m51\
    01 v13530/m5127;v07582/m5049 v10322/m5064 v10336/m5101 v13542/m5128;v07617/m5048 v10336/m5064 \
    v10408/m5101 v13596/m5127"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18840 v18857 v19223 v19257 v19223 v19257 v20669 v2068\
    8 v29669 v34923 v33103 v35041 v33103 v35041 v35470 v35494;v07452 v08475 v10964 v11075;v18841 v\
    18858 v19224 v19258 v19224 v19258 v20670 v20689 v29670 v34924 v33104 v35042 v33104 v35042 v354\
    71 v35495;v07446 v08448 v10942 v11039;v18835 v18852 v19219 v19253 v19205 v19239 v20662 v20681 \
    v29662 v34920 v33096 v35038 v33087 v35029 v35467 v35491;v07458 v08461 v10952 v11046;v18836 v18\
    853 v19220 v19254 v19206 v19240 v20663 v20682 v29665 v34921 v33098 v35039 v33090 v35030 v3546\
    8 v35492;v18839 v18856 v19222 v19256 v19215 v19249 v20668 v20687 v29672 v34914 v33107 v35034 v\
    33108 v35022 v35461 v35485;v20815 v20853 v20889 v20912 v21179 v21225 v21397 v21414 v35681 v357\
    22 v35771 v35821 v36159 v36212 v36412 v36450;v20816 v20854 v20890 v20913 v21180 v21226 v21398 \
    v21415 v35682 v35723 v35772 v35822 v36160 v36213 v36413 v36451;v20817 v20855 v20890 v20913 v21\
    181 v21227 v21398 v21415 v35679 v35720 v35769 v35819 v36155 v36210 v36410 v36448;v20818 v2084\
    7 v20891 v20910 v21170 v21202 v21392 v21409 v35682 v35716 v35772 v35815 v36151 v36195 v36406 v\
    36444;v20819 v20848 v20892 v20911 v21171 v21203 v21393 v21410 v35683 v35717 v35773 v35816 v361\
    52 v36196 v36407 v36445;v20820 v20851 v20892 v20911 v21177 v21209 v21393 v21410 v35680 v35711 \
    v35770 v35810 v36146 v36180 v36392 v36430;v24641 v25659 v25666 v25722 v27766 v27853 v29748 v29\
    814 v27780 v29753 v27867 v29819 v33323 v39144 v39168 v40952;v24642 v25663 v25663 v25723 v2777\
    1 v27857 v29750 v29816 v27771 v29750 v27857 v29816 v33324 v39147 v39147 v40953;v24636 v25660 v\
    25665 v25718 v27767 v27854 v29749 v29815 v27765 v29738 v27831 v29804 v33307 v39135 v39155 v409\
    47;v24638 v25661 v25662 v25720 v27761 v27827 v29736 v29802 v27776 v29752 v27861 v29818 v33310 \
    v39145 v39138 v40946;v24644 v25662 v25667 v25724 v27769 v27842 v29741 v29807 v27777 v29743 v27\
    846 v29809 v33328 v39150 v39171 v40941"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18840/m5182 v18857/m5195 v19223/m5215 v19257/m523\
      1 v19223/m5252 v19257/m5271 v20669/m5300 v20688/m5333 v29669/m5353 v34923/m5368 v33103/m\
      5380 v35041/m5391 v33103/m5402 v35041/m5413 v35470/m5428 v35494/m5445;v07452/m5140 v0847\
      5/m5143 v10964/m5157 v11075/m5174;v18841/m5182 v18858/m5195 v19224/m5215 v19258/m5231 v1\
      9224/m5252 v19258/m5271 v20670/m5300 v20689/m5333 v29670/m5353 v34924/m5368 v33104/m538\
      0 v35042/m5391 v33104/m5402 v35042/m5413 v35471/m5428 v35495/m5445;v07446/m5140 v08448/m\
      5143 v10942/m5158 v11039/m5175;v18835/m5183 v18852/m5196 v19219/m5215 v19253/m5231 v1920\
      5/m5252 v19239/m5271 v20662/m5301 v20681/m5334 v29662/m5353 v34920/m5369 v33096/m5380 v3\
      5038/m5391 v33087/m5402 v35029/m5413 v35467/m5429 v35491/m5446;v07458/m5140 v08461/m514\
      4 v10952/m5159 v11046/m5176;v18836/m5184 v18853/m5197 v19220/m5216 v19254/m5232 v19206/m\
      5253 v19240/m5272 v20663/m5303 v20682/m5336 v29665/m5354 v34921/m5370 v33098/m5381 v3503\
      9/m5392 v33090/m5403 v35030/m5414 v35468/m5431 v35492/m5448;v18839/m5183 v18856/m5196 v1\
      9222/m5215 v19256/m5231 v19215/m5252 v19249/m5271 v20668/m5302 v20687/m5335 v29672/m535\
      2 v34914/m5369 v33107/m5380 v35034/m5391 v33108/m5402 v35022/m5413 v35461/m5430 v35485/m\
      5447;v20815/m5185 v20853/m5198 v20889/m5217 v20912/m5233 v21179/m5254 v21225/m5273 v2139\
      7/m5304 v21414/m5337 v35681/m5356 v35722/m5371 v35771/m5383 v35821/m5393 v36159/m5404 v3\
      6212/m5415 v36412/m5432 v36450/m5449;v20816/m5185 v20854/m5198 v20890/m5217 v20913/m523\
      3 v21180/m5254 v21226/m5273 v21398/m5304 v21415/m5337 v35682/m5355 v35723/m5371 v35772/m\
      5382 v35822/m5393 v36160/m5404 v36213/m5415 v36413/m5432 v36451/m5449;v20817/m5185 v2085\
      5/m5198 v20890/m5218 v20913/m5234 v21181/m5254 v21227/m5273 v21398/m5306 v21415/m5339 v3\
      5679/m5356 v35720/m5371 v35769/m5383 v35819/m5393 v36155/m5404 v36210/m5415 v36410/m543\
      2 v36448/m5449;v20818/m5185 v20847/m5198 v20891/m5217 v20910/m5233 v21170/m5254 v21202/m\
      5273 v21392/m5305 v21409/m5338 v35682/m5356 v35716/m5371 v35772/m5383 v35815/m5393 v3615\
      1/m5404 v36195/m5415 v36406/m5433 v36444/m5450;v20819/m5185 v20848/m5199 v20892/m5217 v2\
      0911/m5235 v21171/m5255 v21203/m5274 v21393/m5307 v21410/m5340 v35683/m5356 v35717/m537\
      2 v35773/m5383 v35816/m5394 v36152/m5405 v36196/m5416 v36407/m5434 v36445/m5451;v20820/m\
      5185 v20851/m5198 v20892/m5218 v20911/m5236 v21177/m5256 v21209/m5273 v21393/m5308 v2141\
      0/m5341 v35680/m5357 v35711/m5371 v35770/m5384 v35810/m5393 v36146/m5406 v36180/m5415 v3\
      6392/m5433 v36430/m5450;v24641/m5188 v25659/m5201 v25666/m5222 v25722/m5238 v27766/m526\
      2 v27853/m5277 v29748/m5317 v29814/m5346 v27780/m5361 v29753/m5375 v27867/m5387 v29819/m\
      5396 v33323/m5408 v39144/m5418 v39168/m5437 v40952/m5454;v24642/m5189 v25663/m5201 v2566\
      3/m5221 v25723/m5239 v27771/m5262 v27857/m5277 v29750/m5317 v29816/m5346 v27771/m5361 v2\
      9750/m5375 v27857/m5387 v29816/m5396 v33324/m5409 v39147/m5418 v39147/m5437 v40953/m5454\
      \x3bv24636/m5188 v25660/m5202 v25665/m5222 v25718/m5238 v27767/m5262 v27854/m5277 v29749\
      /m5317 v29815/m5346 v27765/m5360 v29738/m5375 v27831/m5387 v29804/m5396 v33307/m5408 v39\
      135/m5418 v39155/m5437 v40947/m5455;v24638/m5189 v25661/m5201 v25662/m5222 v25720/m5239 \
      v27761/m5261 v27827/m5277 v29736/m5317 v29802/m5346 v27776/m5361 v29752/m5375 v27861/m53\
      87 v29818/m5396 v33310/m5409 v39145/m5418 v39138/m5437 v40946/m5454;v24644/m5188 v25662/\
      m5201 v25667/m5222 v25724/m5238 v27769/m5262 v27842/m5277 v29741/m5317 v29807/m5346 v277\
      77/m5360 v29743/m5375 v27846/m5387 v29809/m5396 v33328/m5408 v39150/m5418 v39171/m5437 v\
      40941/m5454"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows040From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01697 v03224;v07439 v08468 v10958 v11070;v01742 v0318\
    4;v07426 v08388 v10951 v11045;v01714 v03134;v07414 v08374 v10941 v11038;v07463 v08434 v10969 v\
    11063;v10936 v11206 v11767 v11831;v10930 v11200 v11762 v11826;v10943 v11213 v11767 v11831;v109\
    47 v11146 v11770 v11820;v10934 v11139 v11765 v11813;v10953 v11180 v11770 v11820;v07608 v10350 \
    v10350 v13576;v07595 v10402 v10310 v13570;v07582 v10336 v10322 v13542;v07571 v10369 v10316 v13\
    530;v07617 v10408 v10336 v13596"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01697/m359 v03224/m400;v07439/m5039 v08468/m5057 v109\
    58/m5077 v11070/m5109;v01742/m360 v03184/m399;v07426/m5038 v08388/m5056 v10951/m5075 v11045/m5\
    107;v01714/m360 v03134/m401;v07414/m5039 v08374/m5057 v10941/m5077 v11038/m5109;v07463/m5039 v\
    08434/m5057 v10969/m5077 v11063/m5109;v10936/m3452 v11206/m5060 v11767/m5080 v11831/m5113;v109\
    30/m3455 v11200/m5061 v11762/m5091 v11826/m5116;v10943/m3453 v11213/m5061 v11767/m5458 v11831/\
    m5120;v10947/m5044 v11146/m5060 v11770/m5459 v11820/m5113;v10934/m3455 v11139/m5061 v11765/m50\
    91 v11813/m5116;v10953/m3453 v11180/m5061 v11770/m5091 v11820/m5120;v07608/m5049 v10350/m5064 \
    v10350/m5100 v13576/m5128;v07595/m5049 v10402/m5065 v10310/m5100 v13570/m5128;v07582/m5048 v10\
    336/m5065 v10322/m5100 v13542/m5127;v07571/m5049 v10369/m5065 v10316/m5101 v13530/m5128;v07617\
    /m5049 v10408/m5065 v10336/m5100 v13596/m5128"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18840 v18857 v19223 v19257 v19223 v19257 v20669 v206\
    88 v29669 v34923 v33103 v35041 v33103 v35041 v35470 v35494;v07458 v08461 v10952 v11046;v18836 \
    v18853 v19220 v19254 v19206 v19240 v20663 v20682 v29665 v34921 v33098 v35039 v33090 v35030 v35\
    468 v35492;v07446 v08448 v10942 v11039;v18835 v18852 v19219 v19253 v19205 v19239 v20662 v2068\
    1 v29662 v34920 v33096 v35038 v33087 v35029 v35467 v35491;v18839 v18856 v19222 v19256 v19215 v\
    19249 v20668 v20687 v29672 v34914 v33107 v35034 v33108 v35022 v35461 v35485;v20816 v20854 v208\
    90 v20913 v21180 v21226 v21398 v21415 v35682 v35723 v35772 v35822 v36160 v36213 v36413 v36451;\
    v20815 v20853 v20889 v20912 v21179 v21225 v21397 v21414 v35681 v35722 v35771 v35821 v36159 v36\
    212 v36412 v36450;v20817 v20855 v20890 v20913 v21181 v21227 v21398 v21415 v35679 v35720 v3576\
    9 v35819 v36155 v36210 v36410 v36448;v20819 v20848 v20892 v20911 v21171 v21203 v21393 v21410 v\
    35683 v35717 v35773 v35816 v36152 v36196 v36407 v36445;v20818 v20847 v20891 v20910 v21170 v212\
    02 v21392 v21409 v35682 v35716 v35772 v35815 v36151 v36195 v36406 v36444;v20820 v20851 v20892 \
    v20911 v21177 v21209 v21393 v21410 v35680 v35711 v35770 v35810 v36146 v36180 v36392 v36430;v24\
    642 v25663 v25663 v25723 v27771 v27857 v29750 v29816 v27771 v29750 v27857 v29816 v33324 v3914\
    7 v39147 v40953;v24641 v25666 v25659 v25722 v27780 v27867 v29753 v29819 v27766 v29748 v27853 v\
    29814 v33323 v39168 v39144 v40952;v24638 v25662 v25661 v25720 v27776 v27861 v29752 v29818 v277\
    61 v29736 v27827 v29802 v33310 v39138 v39145 v40946;v24636 v25665 v25660 v25718 v27765 v27831 \
    v29738 v29804 v27767 v29749 v27854 v29815 v33307 v39155 v39135 v40947;v24644 v25667 v25662 v25\
    724 v27777 v27846 v29743 v29809 v27769 v29741 v27842 v29807 v33328 v39171 v39150 v40941"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18840/m5467 v18857/m5474 v19223/m5216 v19257/m5232 v\
    19223/m5253 v19257/m5272 v20669/m5503 v20688/m5517 v29669/m5354 v34923/m5541 v33103/m5381 v350\
    41/m5392 v33103/m5403 v35041/m5414 v35470/m5564 v35494/m5572;v07458/m5456 v08461/m5143 v10952/\
    m5158 v11046/m5175;v18836/m5183 v18853/m5196 v19220/m5215 v19254/m5231 v19206/m5252 v19240/m52\
    71 v20663/m5301 v20682/m5334 v29665/m5353 v34921/m5369 v33098/m5380 v35039/m5391 v33090/m5402 \
    v35030/m5413 v35468/m5429 v35492/m5446;v07446/m5456 v08448/m5144 v10942/m5159 v11039/m5176;v18\
    835/m5184 v18852/m5197 v19219/m5216 v19253/m5232 v19205/m5253 v19239/m5272 v20662/m5303 v20681\
    /m5336 v29662/m5354 v34920/m5370 v33096/m5381 v35038/m5392 v33087/m5403 v35029/m5414 v35467/m5\
    431 v35491/m5448;v18839/m5184 v18856/m5197 v19222/m5216 v19256/m5232 v19215/m5253 v19249/m527\
    2 v20668/m5505 v20687/m5519 v29672/m5531 v34914/m5370 v33107/m5381 v35034/m5392 v33108/m5403 v\
    35022/m5414 v35461/m5565 v35485/m5573;v20816/m5185 v20854/m5198 v20890/m5217 v20913/m5233 v211\
    80/m5254 v21226/m5273 v21398/m5304 v21415/m5337 v35682/m5355 v35723/m5371 v35772/m5382 v35822/\
    m5393 v36160/m5404 v36213/m5415 v36413/m5432 v36451/m5449;v20815/m5468 v20853/m5199 v20889/m54\
    78 v20912/m5235 v21179/m5255 v21225/m5274 v21397/m5506 v21414/m5520 v35681/m5535 v35722/m5372 \
    v35771/m5549 v35821/m5394 v36159/m5405 v36212/m5416 v36412/m5566 v36450/m5574;v20817/m5468 v20\
    855/m5199 v20890/m5481 v20913/m5491 v21181/m5255 v21227/m5274 v21398/m5509 v21415/m5523 v35679\
    /m5535 v35720/m5372 v35769/m5549 v35819/m5394 v36155/m5405 v36210/m5416 v36410/m5566 v36448/m5\
    574;v20819/m5468 v20848/m5198 v20892/m5478 v20911/m5233 v21171/m5254 v21203/m5273 v21393/m530\
    5 v21410/m5338 v35683/m5357 v35717/m5371 v35773/m5384 v35816/m5393 v36152/m5404 v36196/m5415 v\
    36407/m5433 v36445/m5450;v20818/m5468 v20847/m5199 v20891/m5478 v20910/m5235 v21170/m5255 v212\
    02/m5274 v21392/m5307 v21409/m5340 v35682/m5535 v35716/m5372 v35772/m5549 v35815/m5394 v36151/\
    m5405 v36195/m5416 v36406/m5434 v36444/m5451;v20820/m5468 v20851/m5199 v20892/m5480 v20911/m54\
    91 v21177/m5495 v21209/m5274 v21393/m5510 v21410/m5524 v35680/m5536 v35711/m5372 v35770/m5550 \
    v35810/m5394 v36146/m5555 v36180/m5416 v36392/m5434 v36430/m5451;v24642/m5189 v25663/m5201 v25\
    663/m5221 v25723/m5239 v27771/m5262 v27857/m5277 v29750/m5317 v29816/m5346 v27771/m5361 v29750\
    /m5375 v27857/m5387 v29816/m5396 v33324/m5409 v39147/m5418 v39147/m5437 v40953/m5454;v24641/m5\
    189 v25666/m5202 v25659/m5221 v25722/m5239 v27780/m5262 v27867/m5277 v29753/m5317 v29819/m534\
    6 v27766/m5361 v29748/m5375 v27853/m5387 v29814/m5396 v33323/m5409 v39168/m5418 v39144/m5437 v\
    40952/m5455;v24638/m5188 v25662/m5202 v25661/m5221 v25720/m5238 v27776/m5262 v27861/m5277 v297\
    52/m5317 v29818/m5346 v27761/m5360 v29736/m5375 v27827/m5387 v29802/m5396 v33310/m5408 v39138/\
    m5418 v39145/m5437 v40946/m5455;v24636/m5189 v25665/m5202 v25660/m5222 v25718/m5239 v27765/m52\
    61 v27831/m5277 v29738/m5317 v29804/m5346 v27767/m5361 v29749/m5375 v27854/m5387 v29815/m5396 \
    v33307/m5409 v39155/m5418 v39135/m5437 v40947/m5454;v24644/m5189 v25667/m5202 v25662/m5221 v25\
    724/m5239 v27777/m5261 v27846/m5277 v29743/m5317 v29809/m5346 v27769/m5361 v29741/m5375 v27842\
    /m5387 v29807/m5396 v33328/m5409 v39171/m5418 v39150/m5437 v40941/m5455"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows040From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01716 v03116;v07415 v08367 v10935 v11020;v01744 v03\
    169;v07427 v08381 v10948 v11025;v07464 v08427 v10955 v11032;v10940 v11220 v11766 v11814;v1095\
    0 v11227 v11771 v11821;v10968 v11240 v11771 v11821;v10940 v11160 v11766 v11803;v10950 v11167 v\
    11771 v11808;v10968 v11193 v11771 v11808;v07602 v10284 v10383 v13476;v07613 v10303 v10343 v134\
    95;v07572 v10284 v10362 v13469;v07583 v10290 v10329 v13488;v07618 v10303 v10395 v13516"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01716/m363 v03116/m398;v07415/m5040 v08367/m5056 v1\
    0935/m5075 v11020/m5107;v01744/m362 v03169/m398;v07427/m5041 v08381/m5057 v10948/m5077 v11025/\
    m5109;v07464/m5040 v08427/m5056 v10955/m5072 v11032/m5106;v10940/m3454 v11220/m5060 v11766/m34\
    62 v11814/m5112;v10950/m3455 v11227/m5061 v11771/m3463 v11821/m5112;v10968/m3454 v11240/m5060 \
    v11771/m5460 v11821/m5114;v10940/m5044 v11160/m5060 v11766/m5462 v11803/m5113;v10950/m5045 v11\
    167/m5061 v11771/m5463 v11808/m5116;v10968/m5044 v11193/m5060 v11771/m5464 v11808/m5117;v07602\
    /m5048 v10284/m5064 v10383/m5101 v13476/m5127;v07613/m5049 v10303/m5065 v10343/m5100 v13495/m5\
    127;v07572/m5050 v10284/m5065 v10362/m5101 v13469/m5127;v07583/m5051 v10290/m5065 v10329/m510\
    1 v13488/m5127;v07618/m5050 v10303/m5064 v10395/m5101 v13516/m5127"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18832 v18849 v19202 v19236 v19202 v19236 v20659 v2\
    0678 v29661 v34918 v33086 v35027 v33086 v35027 v35465 v35489;v07427 v08381 v10948 v11025;v1883\
    3 v18850 v19203 v19237 v19203 v19237 v20660 v20679 v29664 v34919 v33089 v35028 v33089 v35028 v\
    35466 v35490;v18834 v18851 v19204 v19238 v19213 v19247 v20661 v20680 v29667 v34913 v33093 v350\
    26 v33102 v35021 v35460 v35484;v20809 v20836 v20885 v20903 v21182 v21219 v21392 v21409 v35679 \
    v35705 v35769 v35804 v36161 v36206 v36406 v36444;v20810 v20837 v20886 v20904 v21183 v21220 v21\
    393 v21410 v35680 v35706 v35770 v35805 v36162 v36207 v36407 v36445;v20811 v20838 v20886 v2090\
    4 v21184 v21221 v21393 v21410 v35678 v35704 v35768 v35803 v36157 v36205 v36405 v36443;v20809 v\
    20833 v20885 v20901 v21170 v21199 v21389 v21406 v35679 v35702 v35769 v35801 v36151 v36192 v364\
    03 v36441;v20810 v20834 v20886 v20902 v21171 v21200 v21390 v21407 v35680 v35703 v35770 v35802 \
    v36152 v36193 v36404 v36442;v20811 v20835 v20886 v20902 v21175 v21207 v21390 v21407 v35678 v35\
    701 v35768 v35800 v36144 v36178 v36390 v36428;v24629 v25644 v25653 v25701 v27758 v27848 v2970\
    6 v29772 v27779 v29717 v27864 v29783 v33316 v39125 v39162 v40931;v24632 v25646 v25651 v25703 v\
    27764 v27852 v29708 v29774 v27770 v29715 v27855 v29781 v33318 v39128 v39146 v40932;v24628 v256\
    44 v25652 v25700 v27759 v27849 v29707 v29773 v27763 v29712 v27829 v29778 v33306 v39124 v39154 \
    v40929;v24631 v25645 v25650 v25702 v27760 v27826 v29703 v29769 v27775 v29716 v27859 v29782 v33\
    309 v39126 v39137 v40927;v24634 v25646 v25654 v25704 v27762 v27841 v29704 v29770 v27775 v2971\
    3 v27844 v29779 v33322 v39131 v39165 v40926"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18832/m5182 v18849/m5195 v19202/m5215 v19236/m523\
    1 v19202/m5252 v19236/m5271 v20659/m5300 v20678/m5333 v29661/m5353 v34918/m5368 v33086/m5380 v\
    35027/m5391 v33086/m5402 v35027/m5413 v35465/m5428 v35489/m5445;v07427/m5457 v08381/m5143 v109\
    48/m5157 v11025/m5174;v18833/m5182 v18850/m5195 v19203/m5215 v19237/m5231 v19203/m5253 v19237/\
    m5272 v20660/m5300 v20679/m5333 v29664/m5352 v34919/m5368 v33089/m5380 v35028/m5391 v33089/m54\
    03 v35028/m5414 v35466/m5428 v35490/m5445;v18834/m5182 v18851/m5195 v19204/m5215 v19238/m5231 \
    v19213/m5252 v19247/m5271 v20661/m5502 v20680/m5516 v29667/m5352 v34913/m5369 v33093/m5380 v35\
    026/m5391 v33102/m5402 v35021/m5413 v35460/m5430 v35484/m5447;v20809/m5185 v20836/m5198 v20885\
    /m5217 v20903/m5233 v21182/m5256 v21219/m5273 v21392/m5304 v21409/m5337 v35679/m5355 v35705/m5\
    371 v35769/m5382 v35804/m5393 v36161/m5406 v36206/m5415 v36406/m5432 v36444/m5449;v20810/m518\
    5 v20837/m5198 v20886/m5217 v20904/m5233 v21183/m5256 v21220/m5273 v21393/m5304 v21410/m5337 v\
    35680/m5355 v35706/m5371 v35770/m5382 v35805/m5393 v36162/m5406 v36207/m5415 v36407/m5432 v364\
    45/m5449;v20811/m5185 v20838/m5198 v20886/m5218 v20904/m5234 v21184/m5256 v21221/m5273 v21393/\
    m5306 v21410/m5339 v35678/m5356 v35704/m5371 v35768/m5383 v35803/m5393 v36157/m5404 v36205/m54\
    15 v36405/m5432 v36443/m5449;v20809/m5469 v20833/m5198 v20885/m5482 v20901/m5233 v21170/m5256 \
    v21199/m5273 v21389/m5304 v21406/m5337 v35679/m5533 v35702/m5371 v35769/m5547 v35801/m5393 v36\
    151/m5406 v36192/m5415 v36403/m5432 v36441/m5449;v20810/m5469 v20834/m5198 v20886/m5482 v20902\
    /m5233 v21171/m5495 v21200/m5274 v21390/m5304 v21407/m5337 v35680/m5533 v35703/m5371 v35770/m5\
    547 v35802/m5393 v36152/m5555 v36193/m5416 v36404/m5432 v36442/m5449;v20811/m5469 v20835/m519\
    8 v20886/m5483 v20902/m5234 v21175/m5256 v21207/m5273 v21390/m5306 v21407/m5339 v35678/m5357 v\
    35701/m5371 v35768/m5384 v35800/m5393 v36144/m5406 v36178/m5415 v36390/m5433 v36428/m5450;v246\
    29/m5188 v25644/m5201 v25653/m5222 v25701/m5238 v27758/m5262 v27848/m5277 v29706/m5317 v29772/\
    m5346 v27779/m5361 v29717/m5375 v27864/m5387 v29783/m5396 v33316/m5408 v39125/m5418 v39162/m54\
    37 v40931/m5454;v24632/m5188 v25646/m5202 v25651/m5222 v25703/m5238 v27764/m5262 v27852/m5277 \
    v29708/m5317 v29774/m5346 v27770/m5361 v29715/m5375 v27855/m5387 v29781/m5396 v33318/m5408 v39\
    128/m5418 v39146/m5437 v40932/m5454;v24628/m5188 v25644/m5202 v25652/m5222 v25700/m5238 v27759\
    /m5262 v27849/m5277 v29707/m5317 v29773/m5346 v27763/m5360 v29712/m5375 v27829/m5387 v29778/m5\
    396 v33306/m5408 v39124/m5418 v39154/m5437 v40929/m5454;v24631/m5188 v25645/m5202 v25650/m522\
    2 v25702/m5238 v27760/m5262 v27826/m5277 v29703/m5317 v29769/m5346 v27775/m5361 v29716/m5375 v\
    27859/m5387 v29782/m5396 v33309/m5409 v39126/m5418 v39137/m5437 v40927/m5454;v24634/m5188 v256\
    46/m5201 v25654/m5222 v25704/m5238 v27762/m5262 v27841/m5277 v29704/m5317 v29770/m5346 v27775/\
    m5360 v29713/m5375 v27844/m5387 v29779/m5396 v33322/m5408 v39131/m5418 v39165/m5437 v40926/m54\
    54"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows040From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01716 v03116;v07415 v08367 v10935 v11020;v07464 v\
    08427 v10955 v11032;v10950 v11227 v11771 v11821;v10940 v11220 v11766 v11814;v10968 v11240 v117\
    71 v11821;v10950 v11167 v11771 v11808;v10940 v11160 v11766 v11803;v10968 v11193 v11771 v11808;\
    v07613 v10343 v10303 v13495;v07602 v10383 v10284 v13476;v07583 v10329 v10290 v13488;v07572 v10\
    362 v10284 v13469;v07618 v10395 v10303 v13516"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01716/m364 v03116/m400;v07415/m5041 v08367/m5057 \
    v10935/m5077 v11020/m5109;v07464/m5041 v08427/m5057 v10955/m5073 v11032/m5108;v10950/m3454 v11\
    227/m5060 v11771/m3462 v11821/m5115;v10940/m3455 v11220/m5061 v11766/m3463 v11814/m5115;v10968\
    /m3455 v11240/m5061 v11771/m5461 v11821/m5118;v10950/m5044 v11167/m5060 v11771/m5462 v11808/m5\
    113;v10940/m5045 v11160/m5061 v11766/m5465 v11803/m5116;v10968/m5045 v11193/m5061 v11771/m546\
    6 v11808/m5120;v07613/m5048 v10343/m5064 v10303/m5101 v13495/m5128;v07602/m5049 v10383/m5065 v\
    10284/m5100 v13476/m5128;v07583/m5050 v10329/m5065 v10290/m5101 v13488/m5128;v07572/m5051 v103\
    62/m5065 v10284/m5101 v13469/m5128;v07618/m5051 v10395/m5065 v10303/m5100 v13516/m5128"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18832 v18849 v19202 v19236 v19202 v19236 v20659 \
    v20678 v29661 v34918 v33086 v35027 v33086 v35027 v35465 v35489;v18834 v18851 v19204 v19238 v19\
    213 v19247 v20661 v20680 v29667 v34913 v33093 v35026 v33102 v35021 v35460 v35484;v20810 v2083\
    7 v20886 v20904 v21183 v21220 v21393 v21410 v35680 v35706 v35770 v35805 v36162 v36207 v36407 v\
    36445;v20809 v20836 v20885 v20903 v21182 v21219 v21392 v21409 v35679 v35705 v35769 v35804 v361\
    61 v36206 v36406 v36444;v20811 v20838 v20886 v20904 v21184 v21221 v21393 v21410 v35678 v35704 \
    v35768 v35803 v36157 v36205 v36405 v36443;v20810 v20834 v20886 v20902 v21171 v21200 v21390 v21\
    407 v35680 v35703 v35770 v35802 v36152 v36193 v36404 v36442;v20809 v20833 v20885 v20901 v2117\
    0 v21199 v21389 v21406 v35679 v35702 v35769 v35801 v36151 v36192 v36403 v36441;v20811 v20835 v\
    20886 v20902 v21175 v21207 v21390 v21407 v35678 v35701 v35768 v35800 v36144 v36178 v36390 v364\
    28;v24632 v25651 v25646 v25703 v27770 v27855 v29715 v29781 v27764 v29708 v27852 v29774 v33318 \
    v39146 v39128 v40932;v24629 v25653 v25644 v25701 v27779 v27864 v29717 v29783 v27758 v29706 v27\
    848 v29772 v33316 v39162 v39125 v40931;v24631 v25650 v25645 v25702 v27775 v27859 v29716 v2978\
    2 v27760 v29703 v27826 v29769 v33309 v39137 v39126 v40927;v24628 v25652 v25644 v25700 v27763 v\
    27829 v29712 v29778 v27759 v29707 v27849 v29773 v33306 v39154 v39124 v40929;v24634 v25654 v256\
    46 v25704 v27775 v27844 v29713 v29779 v27762 v29704 v27841 v29770 v33322 v39165 v39131 v40926"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18832/m5467 v18849/m5474 v19202/m5216 v19236/m52\
    32 v19202/m5253 v19236/m5272 v20659/m5503 v20678/m5517 v29661/m5354 v34918/m5541 v33086/m5381 \
    v35027/m5392 v33086/m5403 v35027/m5414 v35465/m5564 v35489/m5572;v18834/m5467 v18851/m5474 v19\
    204/m5216 v19238/m5232 v19213/m5253 v19247/m5272 v20661/m5504 v20680/m5518 v29667/m5531 v34913\
    /m5370 v33093/m5381 v35026/m5392 v33102/m5403 v35021/m5414 v35460/m5565 v35484/m5573;v20810/m5\
    468 v20837/m5199 v20886/m5478 v20904/m5235 v21183/m5495 v21220/m5274 v21393/m5506 v21410/m552\
    0 v35680/m5532 v35706/m5372 v35770/m5546 v35805/m5394 v36162/m5555 v36207/m5416 v36407/m5566 v\
    36445/m5574;v20809/m5468 v20836/m5199 v20885/m5478 v20903/m5235 v21182/m5495 v21219/m5274 v213\
    92/m5506 v21409/m5520 v35679/m5532 v35705/m5372 v35769/m5546 v35804/m5394 v36161/m5555 v36206/\
    m5416 v36406/m5566 v36444/m5574;v20811/m5468 v20838/m5199 v20886/m5480 v20904/m5490 v21184/m54\
    95 v21221/m5274 v21393/m5508 v21410/m5522 v35678/m5535 v35704/m5372 v35768/m5549 v35803/m5394 \
    v36157/m5405 v36205/m5416 v36405/m5566 v36443/m5574;v20810/m5470 v20834/m5199 v20886/m5484 v20\
    902/m5235 v21171/m5256 v21200/m5273 v21390/m5506 v21407/m5520 v35680/m5534 v35703/m5372 v35770\
    /m5548 v35802/m5394 v36152/m5406 v36193/m5415 v36404/m5566 v36442/m5574;v20809/m5470 v20833/m5\
    199 v20885/m5484 v20901/m5235 v21170/m5495 v21199/m5274 v21389/m5506 v21406/m5520 v35679/m553\
    4 v35702/m5372 v35769/m5548 v35801/m5394 v36151/m5555 v36192/m5416 v36403/m5566 v36441/m5574;v\
    20811/m5470 v20835/m5199 v20886/m5486 v20902/m5490 v21175/m5495 v21207/m5274 v21390/m5508 v214\
    07/m5522 v35678/m5536 v35701/m5372 v35768/m5550 v35800/m5394 v36144/m5555 v36178/m5416 v36390/\
    m5434 v36428/m5451;v24632/m5189 v25651/m5202 v25646/m5222 v25703/m5239 v27770/m5262 v27855/m52\
    77 v29715/m5317 v29781/m5346 v27764/m5361 v29708/m5375 v27852/m5387 v29774/m5396 v33318/m5409 \
    v39146/m5418 v39128/m5437 v40932/m5455;v24629/m5189 v25653/m5202 v25644/m5221 v25701/m5239 v27\
    779/m5262 v27864/m5277 v29717/m5317 v29783/m5346 v27758/m5361 v29706/m5375 v27848/m5387 v29772\
    /m5396 v33316/m5409 v39162/m5418 v39125/m5437 v40931/m5455;v24631/m5189 v25650/m5202 v25645/m5\
    222 v25702/m5239 v27775/m5262 v27859/m5277 v29716/m5317 v29782/m5346 v27760/m5361 v29703/m537\
    5 v27826/m5387 v29769/m5396 v33309/m5408 v39137/m5418 v39126/m5437 v40927/m5455;v24628/m5189 v\
    25652/m5202 v25644/m5222 v25700/m5239 v27763/m5261 v27829/m5277 v29712/m5317 v29778/m5346 v277\
    59/m5361 v29707/m5375 v27849/m5387 v29773/m5396 v33306/m5409 v39154/m5418 v39124/m5437 v40929/\
    m5455;v24634/m5189 v25654/m5202 v25646/m5221 v25704/m5239 v27775/m5261 v27844/m5277 v29713/m53\
    17 v29779/m5346 v27762/m5361 v29704/m5375 v27841/m5387 v29770/m5396 v33322/m5409 v39165/m5418 \
    v39131/m5437 v40926/m5455"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows040From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18838 v18855 v19214 v19248 v19214 v19248 v2066\
    7 v20686 v29676 v34912 v33117 v35020 v33117 v35020 v35459 v35483;v20813 v20842 v20888 v20907 v\
    21184 v21223 v21396 v21413 v35674 v35697 v35764 v35796 v36157 v36201 v36399 v36437;v20813 v208\
    42 v20888 v20907 v21184 v21223 v21396 v21413 v35674 v35697 v35764 v35796 v36157 v36201 v36399 \
    v36437;v20814 v20843 v20888 v20907 v21186 v21224 v21396 v21413 v35673 v35696 v35763 v35795 v36\
    156 v36200 v36398 v36436;v20813 v20840 v20888 v20906 v21172 v21201 v21391 v21408 v35674 v3569\
    5 v35764 v35794 v36150 v36191 v36397 v36435;v20813 v20840 v20888 v20906 v21172 v21201 v21391 v\
    21408 v35674 v35695 v35764 v35794 v36150 v36191 v36397 v36435;v20814 v20841 v20888 v20906 v211\
    76 v21208 v21391 v21408 v35673 v35694 v35763 v35793 v36143 v36177 v36389 v36427;v24643 v25656 \
    v25658 v25715 v27772 v27856 v29730 v29796 v27781 v29732 v27866 v29798 v33327 v39151 v39172 v40\
    937;v24643 v25658 v25656 v25715 v27781 v27866 v29732 v29798 v27772 v29730 v27856 v29796 v3332\
    7 v39172 v39151 v40937;v24639 v25656 v25657 v25714 v27777 v27860 v29731 v29797 v27764 v29727 v\
    27830 v29793 v33313 v39142 v39159 v40935;v24639 v25657 v25656 v25714 v27764 v27830 v29727 v297\
    93 v27777 v29731 v27860 v29797 v33313 v39159 v39142 v40935;v24646 v25658 v25658 v25716 v27776 \
    v27845 v29728 v29794 v27776 v29728 v27845 v29794 v33334 v39184 v39184 v40934"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18838/m5182 v18855/m5195 v19214/m5215 v19248/m5\
    231 v19214/m5252 v19248/m5271 v20667/m5300 v20686/m5333 v29676/m5353 v34912/m5368 v33117/m538\
    0 v35020/m5391 v33117/m5402 v35020/m5413 v35459/m5428 v35483/m5445;v20813/m5185 v20842/m5198 v\
    20888/m5217 v20907/m5233 v21184/m5254 v21223/m5273 v21396/m5304 v21413/m5337 v35674/m5355 v356\
    97/m5371 v35764/m5382 v35796/m5393 v36157/m5406 v36201/m5415 v36399/m5432 v36437/m5449;v20813/\
    m5468 v20842/m5199 v20888/m5478 v20907/m5235 v21184/m5255 v21223/m5274 v21396/m5506 v21413/m55\
    20 v35674/m5532 v35697/m5372 v35764/m5546 v35796/m5394 v36157/m5555 v36201/m5416 v36399/m5566 \
    v36437/m5574;v20814/m5185 v20843/m5198 v20888/m5479 v20907/m5236 v21186/m5256 v21224/m5273 v21\
    396/m5507 v21413/m5521 v35673/m5355 v35696/m5371 v35763/m5382 v35795/m5393 v36156/m5406 v36200\
    /m5415 v36398/m5432 v36436/m5449;v20813/m5469 v20840/m5198 v20888/m5482 v20906/m5233 v21172/m5\
    256 v21201/m5273 v21391/m5305 v21408/m5338 v35674/m5533 v35695/m5371 v35764/m5547 v35794/m539\
    3 v36150/m5406 v36191/m5415 v36397/m5432 v36435/m5449;v20813/m5470 v20840/m5199 v20888/m5484 v\
    20906/m5235 v21172/m5495 v21201/m5274 v21391/m5307 v21408/m5340 v35674/m5534 v35695/m5372 v357\
    64/m5548 v35794/m5394 v36150/m5555 v36191/m5416 v36397/m5566 v36435/m5574;v20814/m5469 v20841/\
    m5198 v20888/m5485 v20906/m5236 v21176/m5256 v21208/m5273 v21391/m5308 v21408/m5341 v35673/m55\
    33 v35694/m5371 v35763/m5547 v35793/m5393 v36143/m5406 v36177/m5415 v36389/m5433 v36427/m5450;\
    v24643/m5188 v25656/m5201 v25658/m5222 v25715/m5238 v27772/m5262 v27856/m5277 v29730/m5317 v29\
    796/m5346 v27781/m5361 v29732/m5375 v27866/m5387 v29798/m5396 v33327/m5408 v39151/m5418 v39172\
    /m5437 v40937/m5454;v24643/m5189 v25658/m5202 v25656/m5221 v25715/m5239 v27781/m5262 v27866/m5\
    277 v29732/m5317 v29798/m5346 v27772/m5361 v29730/m5375 v27856/m5387 v29796/m5396 v33327/m540\
    9 v39172/m5418 v39151/m5437 v40937/m5455;v24639/m5188 v25656/m5202 v25657/m5222 v25714/m5238 v\
    27777/m5262 v27860/m5277 v29731/m5317 v29797/m5346 v27764/m5360 v29727/m5375 v27830/m5387 v297\
    93/m5396 v33313/m5408 v39142/m5418 v39159/m5437 v40935/m5455;v24639/m5189 v25657/m5202 v25656/\
    m5222 v25714/m5239 v27764/m5261 v27830/m5277 v29727/m5317 v29793/m5346 v27777/m5361 v29731/m53\
    75 v27860/m5387 v29797/m5396 v33313/m5409 v39159/m5418 v39142/m5437 v40935/m5454;v24646/m5189 \
    v25658/m5201 v25658/m5221 v25716/m5239 v27776/m5261 v27845/m5277 v29728/m5317 v29794/m5346 v27\
    776/m5360 v29728/m5375 v27845/m5387 v29794/m5396 v33334/m5409 v39184/m5418 v39184/m5437 v40934\
    /m5454"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21167 v21275 v21386 v21434 v21386 v21434 v2152\
    2 v21535 v36148 v36260 v36401 v36502 v36401 v36502 v36686 v36720;v21168 v21276 v21387 v21435 v\
    21387 v21435 v21523 v21536 v36149 v36261 v36402 v36503 v36402 v36503 v36687 v36721;v21169 v212\
    77 v21387 v21435 v21388 v21436 v21523 v21536 v36142 v36253 v36387 v36493 v36395 v36498 v36681 \
    v36718;v21170 v21279 v21392 v21437 v21389 v21425 v21524 v21533 v36151 v36264 v36406 v36505 v36\
    403 v36485 v36688 v36713;v21171 v21280 v21393 v21438 v21390 v21426 v21525 v21534 v36152 v3626\
    5 v36407 v36506 v36404 v36486 v36689 v36714;v21172 v21281 v21393 v21438 v21391 v21431 v21525 v\
    21534 v36150 v36263 v36405 v36504 v36397 v36477 v36684 v36706;v29660 v29733 v29739 v29845 v356\
    76 v35719 v36154 v36209 v35681 v36159 v35722 v36212 v36159 v42123 v42126 v42258;v29661 v29734 \
    v29734 v29846 v35679 v35720 v36155 v36210 v35679 v36155 v35720 v36210 v36161 v42124 v42124 v42\
    259;v29668 v29738 v29742 v29850 v35672 v35721 v36158 v36211 v35679 v36161 v35705 v36206 v3615\
    5 v42124 v42128 v42264;v29667 v29737 v29743 v29849 v35678 v35704 v36157 v36205 v35674 v36163 v\
    35724 v36214 v36157 v42125 v42129 v42262;v29666 v29736 v29741 v29848 v35673 v35696 v36156 v362\
    00 v35674 v36157 v35697 v36201 v36163 v42125 v42127 v42260"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21167/m5471 v21275/m5475 v21386/m5487 v21434/m\
    5492 v21386/m5496 v21434/m5499 v21522/m5511 v21535/m5525 v36148/m5537 v36260/m5542 v36401/m555\
    1 v36502/m5553 v36401/m5556 v36502/m5560 v36686/m5567 v36720/m5575;v21168/m5471 v21276/m5475 v\
    21387/m5487 v21435/m5492 v21387/m5496 v21435/m5499 v21523/m5511 v21536/m5525 v36149/m5537 v362\
    61/m5542 v36402/m5551 v36503/m5553 v36402/m5556 v36503/m5560 v36687/m5567 v36721/m5575;v21169/\
    m5471 v21277/m5475 v21387/m5488 v21435/m5493 v21388/m5496 v21436/m5499 v21523/m5513 v21536/m55\
    27 v36142/m5537 v36253/m5542 v36387/m5551 v36493/m5553 v36395/m5556 v36498/m5560 v36681/m5568 \
    v36718/m5576;v21170/m5472 v21279/m5476 v21392/m5487 v21437/m5492 v21389/m5496 v21425/m5499 v21\
    524/m5512 v21533/m5526 v36151/m5538 v36264/m5543 v36406/m5551 v36505/m5553 v36403/m5556 v36485\
    /m5560 v36688/m5569 v36713/m5577;v21171/m5472 v21280/m5476 v21393/m5487 v21438/m5492 v21390/m5\
    496 v21426/m5500 v21525/m5512 v21534/m5528 v36152/m5538 v36265/m5543 v36407/m5551 v36506/m555\
    3 v36404/m5556 v36486/m5561 v36689/m5569 v36714/m5579;v21172/m5472 v21281/m5476 v21393/m5488 v\
    21438/m5493 v21391/m5496 v21431/m5499 v21525/m5514 v21534/m5529 v36150/m5538 v36263/m5543 v364\
    05/m5551 v36504/m5553 v36397/m5557 v36477/m5560 v36684/m5570 v36706/m5578;v29660/m5473 v29733/\
    m5477 v29739/m5489 v29845/m5494 v35676/m5498 v35719/m5501 v36154/m5515 v36209/m5530 v35681/m55\
    39 v36159/m5544 v35722/m5552 v36212/m5554 v36159/m5558 v42123/m5562 v42126/m5571 v42258/m5580;\
    v29661/m5473 v29734/m5477 v29734/m5489 v29846/m5494 v35679/m5498 v35720/m5501 v36155/m5515 v36\
    210/m5530 v35679/m5540 v36155/m5544 v35720/m5552 v36210/m5554 v36161/m5559 v42124/m5562 v42124\
    /m5571 v42259/m5580;v29668/m5473 v29738/m5477 v29742/m5489 v29850/m5494 v35672/m5498 v35721/m5\
    501 v36158/m5515 v36211/m5530 v35679/m5539 v36161/m5544 v35705/m5552 v36206/m5554 v36155/m555\
    8 v42124/m5563 v42128/m5571 v42264/m5580;v29667/m5473 v29737/m5477 v29743/m5489 v29849/m5494 v\
    35678/m5497 v35704/m5501 v36157/m5515 v36205/m5530 v35674/m5540 v36163/m5544 v35724/m5552 v362\
    14/m5554 v36157/m5559 v42125/m5563 v42129/m5571 v42262/m5580;v29666/m5473 v29736/m5477 v29741/\
    m5489 v29848/m5494 v35673/m5497 v35696/m5501 v36156/m5515 v36200/m5530 v35674/m5539 v36157/m55\
    45 v35697/m5552 v36201/m5554 v36163/m5558 v42125/m5562 v42127/m5571 v42260/m5580"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock025.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows048From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21167 v21275 v21386 v21434 v21386 v21434 v215\
    22 v21535 v36148 v36260 v36401 v36502 v36401 v36502 v36686 v36720;v21169 v21277 v21387 v21435 \
    v21388 v21436 v21523 v21536 v36142 v36253 v36387 v36493 v36395 v36498 v36681 v36718;v21171 v21\
    280 v21393 v21438 v21390 v21426 v21525 v21534 v36152 v36265 v36407 v36506 v36404 v36486 v3668\
    9 v36714;v21170 v21279 v21392 v21437 v21389 v21425 v21524 v21533 v36151 v36264 v36406 v36505 v\
    36403 v36485 v36688 v36713;v21172 v21281 v21393 v21438 v21391 v21431 v21525 v21534 v36150 v362\
    63 v36405 v36504 v36397 v36477 v36684 v36706;v29661 v29734 v29734 v29846 v35679 v35720 v36155 \
    v36210 v35679 v36155 v35720 v36210 v36161 v42124 v42124 v42259;v29660 v29739 v29733 v29845 v35\
    681 v35722 v36159 v36212 v35676 v36154 v35719 v36209 v36159 v42126 v42123 v42258;v29667 v2974\
    3 v29737 v29849 v35674 v35724 v36163 v36214 v35678 v36157 v35704 v36205 v36157 v42129 v42125 v\
    42262;v29668 v29742 v29738 v29850 v35679 v35705 v36161 v36206 v35672 v36158 v35721 v36211 v361\
    55 v42128 v42124 v42264;v29666 v29741 v29736 v29848 v35674 v35697 v36157 v36201 v35673 v36156 \
    v35696 v36200 v36163 v42127 v42125 v42260"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21167/m5581 v21275/m5590 v21386/m5598 v2\
      1434/m5609 v21386/m5615 v21434/m5500 v21522/m5634 v21535/m5658 v36148/m5670 v36260/m568\
      2 v36401/m5690 v36502/m5695 v36401/m5699 v36502/m5561 v36686/m5706 v36720/m5719;v21169/m\
      5581 v21277/m5590 v21387/m5601 v21435/m5612 v21388/m5615 v21436/m5500 v21523/m5638 v2153\
      6/m5661 v36142/m5670 v36253/m5682 v36387/m5690 v36493/m5695 v36395/m5699 v36498/m5561 v3\
      6681/m5707 v36718/m5720;v21171/m5582 v21280/m5591 v21393/m5598 v21438/m5609 v21390/m561\
      5 v21426/m5499 v21525/m5635 v21534/m5526 v36152/m5671 v36265/m5683 v36407/m5690 v36506/m\
      5695 v36404/m5699 v36486/m5560 v36689/m5708 v36714/m5577;v21170/m5582 v21279/m5591 v2139\
      2/m5598 v21437/m5609 v21389/m5615 v21425/m5500 v21524/m5635 v21533/m5528 v36151/m5671 v3\
      6264/m5683 v36406/m5690 v36505/m5695 v36403/m5699 v36485/m5561 v36688/m5708 v36713/m5579\
      \x3bv21172/m5582 v21281/m5591 v21393/m5600 v21438/m5611 v21391/m5615 v21431/m5500 v21525\
      /m5637 v21534/m5662 v36150/m5671 v36263/m5683 v36405/m5690 v36504/m5695 v36397/m5700 v36\
      477/m5561 v36684/m5709 v36706/m5721;v29661/m5473 v29734/m5477 v29734/m5489 v29846/m5494 \
      v35679/m5498 v35720/m5501 v36155/m5515 v36210/m5530 v35679/m5540 v36155/m5544 v35720/m55\
      52 v36210/m5554 v36161/m5559 v42124/m5562 v42124/m5571 v42259/m5580;v29660/m5583 v29739/\
      m5477 v29733/m5489 v29845/m5613 v35681/m5497 v35722/m5501 v36159/m5515 v36212/m5530 v356\
      76/m5540 v36154/m5544 v35719/m5552 v36209/m5554 v36159/m5559 v42126/m5562 v42123/m5571 v\
      42258/m5722;v29667/m5583 v29743/m5477 v29737/m5489 v29849/m5613 v35674/m5498 v35724/m550\
      1 v36163/m5515 v36214/m5530 v35678/m5539 v36157/m5544 v35704/m5552 v36205/m5554 v36157/m\
      5558 v42129/m5562 v42125/m5714 v42262/m5722;v29668/m5583 v29742/m5477 v29738/m5489 v2985\
      0/m5613 v35679/m5497 v35705/m5501 v36161/m5515 v36206/m5530 v35672/m5540 v36158/m5544 v3\
      5721/m5552 v36211/m5554 v36155/m5559 v42128/m5562 v42124/m5714 v42264/m5722;v29666/m558\
      3 v29741/m5477 v29736/m5489 v29848/m5613 v35674/m5497 v35697/m5501 v36157/m5648 v36201/m\
      5530 v35673/m5539 v36156/m5544 v35696/m5552 v36200/m5554 v36163/m5559 v42127/m5562 v4212\
      5/m5571 v42260/m5722"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21174 v21283 v21388 v21436 v21388 v21436 v21\
    523 v21536 v36141 v36252 v36386 v36492 v36386 v36492 v36680 v36717;v21175 v21285 v21396 v2144\
    0 v21390 v21426 v21525 v21534 v36144 v36256 v36399 v36500 v36390 v36483 v36684 v36712;v21175 v\
    21285 v21396 v21440 v21390 v21426 v21525 v21534 v36144 v36256 v36399 v36500 v36390 v36483 v366\
    84 v36712;v21176 v21286 v21396 v21440 v21391 v21431 v21525 v21534 v36143 v36255 v36398 v36499 \
    v36389 v36475 v36683 v36705;v29662 v29735 v29740 v29847 v35679 v35720 v36155 v36210 v35682 v36\
    160 v35723 v36213 v36151 v42110 v42115 v42254;v29662 v29740 v29735 v29847 v35682 v35723 v3616\
    0 v36213 v35679 v36155 v35720 v36210 v36151 v42115 v42110 v42254;v29672 v29747 v29746 v29853 v\
    35674 v35724 v36163 v36214 v35680 v36162 v35706 v36207 v36150 v42111 v42112 v42257;v29672 v297\
    46 v29747 v29853 v35680 v35706 v36162 v36207 v35674 v36163 v35724 v36214 v36150 v42112 v42111 \
    v42257;v29671 v29745 v29745 v29852 v35674 v35697 v36157 v36201 v35674 v36157 v35697 v36201 v36\
    153 v42113 v42113 v42255"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21174/m5471 v21283/m5475 v21388/m5599 v21436\
    /m5610 v21388/m5616 v21436/m5630 v21523/m5640 v21536/m5663 v36141/m5537 v36252/m5542 v36386/m5\
    551 v36492/m5553 v36386/m5556 v36492/m5560 v36680/m5567 v36717/m5575;v21175/m5472 v21285/m547\
    6 v21396/m5487 v21440/m5492 v21390/m5616 v21426/m5629 v21525/m5636 v21534/m5657 v36144/m5538 v\
    36256/m5543 v36399/m5551 v36500/m5553 v36390/m5556 v36483/m5560 v36684/m5569 v36712/m5577;v211\
    75/m5582 v21285/m5591 v21396/m5598 v21440/m5609 v21390/m5617 v21426/m5631 v21525/m5639 v21534/\
    m5660 v36144/m5671 v36256/m5683 v36399/m5690 v36500/m5695 v36390/m5699 v36483/m5561 v36684/m57\
    08 v36712/m5579;v21176/m5472 v21286/m5476 v21396/m5599 v21440/m5610 v21391/m5616 v21431/m5630 \
    v21525/m5641 v21534/m5664 v36143/m5538 v36255/m5543 v36398/m5551 v36499/m5553 v36389/m5556 v36\
    475/m5560 v36683/m5569 v36705/m5578;v29662/m5473 v29735/m5477 v29740/m5489 v29847/m5494 v35679\
    /m5624 v35720/m5632 v36155/m5647 v36210/m5665 v35682/m5539 v36160/m5544 v35723/m5552 v36213/m5\
    554 v36151/m5558 v42110/m5563 v42115/m5714 v42254/m5580;v29662/m5583 v29740/m5477 v29735/m548\
    9 v29847/m5613 v35682/m5497 v35723/m5501 v36160/m5515 v36213/m5530 v35679/m5675 v36155/m5684 v\
    35720/m5693 v36210/m5696 v36151/m5559 v42115/m5563 v42110/m5714 v42254/m5722;v29672/m5583 v297\
    47/m5477 v29746/m5489 v29853/m5613 v35674/m5624 v35724/m5632 v36163/m5647 v36214/m5665 v35680/\
    m5539 v36162/m5684 v35706/m5552 v36207/m5554 v36150/m5558 v42111/m5563 v42112/m5714 v42257/m57\
    22;v29672/m5473 v29746/m5477 v29747/m5489 v29853/m5494 v35680/m5497 v35706/m5501 v36162/m5647 \
    v36207/m5530 v35674/m5675 v36163/m5684 v35724/m5693 v36214/m5696 v36150/m5559 v42112/m5563 v42\
    111/m5714 v42257/m5580;v29671/m5473 v29745/m5477 v29745/m5489 v29852/m5494 v35674/m5621 v35697\
    /m5632 v36157/m5649 v36201/m5665 v35674/m5672 v36157/m5685 v35697/m5693 v36201/m5696 v36153/m5\
    559 v42113/m5563 v42113/m5714 v42255/m5580"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows048From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21182 v21295 v21392 v21428 v21392 v21428 v2\
    1524 v21531 v36161 v36278 v36406 v36488 v36406 v36488 v36688 v36710;v21183 v21296 v21393 v2142\
    9 v21393 v21429 v21525 v21532 v36162 v36279 v36407 v36489 v36407 v36489 v36689 v36711;v21184 v\
    21297 v21393 v21429 v21396 v21433 v21525 v21532 v36157 v36274 v36405 v36487 v36399 v36479 v366\
    84 v36703;v29663 v29712 v29721 v29834 v35677 v35710 v36145 v36179 v35682 v36151 v35716 v36195 \
    v36160 v42110 v42118 v42246;v29664 v29713 v29720 v29835 v35680 v35711 v36146 v36180 v35680 v36\
    150 v35715 v36194 v36162 v42111 v42117 v42247;v29668 v29717 v29724 v29839 v35672 v35712 v3614\
    7 v36181 v35679 v36151 v35702 v36192 v36155 v42115 v42120 v42252;v29667 v29716 v29725 v29838 v\
    35678 v35701 v36144 v36178 v35674 v36153 v35718 v36197 v36157 v42113 v42122 v42250;v29666 v297\
    15 v29723 v29837 v35673 v35694 v36143 v36177 v35674 v36150 v35695 v36191 v36163 v42112 v42119 \
    v42248"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21182/m5471 v21295/m5475 v21392/m5602 v2142\
    8/m5492 v21392/m5618 v21428/m5499 v21524/m5642 v21531/m5525 v36161/m5537 v36278/m5542 v36406/m\
    5691 v36488/m5553 v36406/m5557 v36488/m5560 v36688/m5710 v36710/m5575;v21183/m5471 v21296/m547\
    5 v21393/m5602 v21429/m5492 v21393/m5619 v21429/m5500 v21525/m5643 v21532/m5525 v36162/m5537 v\
    36279/m5542 v36407/m5691 v36489/m5553 v36407/m5700 v36489/m5561 v36689/m5712 v36711/m5575;v211\
    84/m5471 v21297/m5475 v21393/m5603 v21429/m5493 v21396/m5618 v21433/m5499 v21525/m5644 v21532/\
    m5527 v36157/m5538 v36274/m5543 v36405/m5691 v36487/m5553 v36399/m5557 v36479/m5560 v36684/m57\
    11 v36703/m5578;v29663/m5473 v29712/m5477 v29721/m5489 v29834/m5494 v35677/m5498 v35710/m5501 \
    v36145/m5648 v36179/m5530 v35682/m5540 v36151/m5544 v35716/m5552 v36195/m5554 v36160/m5558 v42\
    110/m5562 v42118/m5571 v42246/m5580;v29664/m5583 v29713/m5477 v29720/m5489 v29835/m5494 v35680\
    /m5625 v35711/m5501 v36146/m5648 v36180/m5530 v35680/m5540 v36150/m5544 v35715/m5552 v36194/m5\
    554 v36162/m5559 v42111/m5562 v42117/m5571 v42247/m5580;v29668/m5584 v29717/m5477 v29724/m548\
    9 v29839/m5494 v35672/m5626 v35712/m5501 v36147/m5648 v36181/m5530 v35679/m5673 v36151/m5545 v\
    35702/m5552 v36192/m5554 v36155/m5701 v42115/m5562 v42120/m5571 v42252/m5580;v29667/m5584 v297\
    16/m5477 v29725/m5489 v29838/m5494 v35678/m5622 v35701/m5501 v36144/m5648 v36178/m5530 v35674/\
    m5676 v36153/m5544 v35718/m5552 v36197/m5554 v36157/m5702 v42113/m5562 v42122/m5571 v42250/m55\
    80;v29666/m5584 v29715/m5477 v29723/m5489 v29837/m5494 v35673/m5622 v35694/m5501 v36143/m5648 \
    v36177/m5530 v35674/m5673 v36150/m5545 v35695/m5552 v36191/m5554 v36163/m5701 v42112/m5562 v42\
    119/m5571 v42248/m5580"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21182 v21295 v21392 v21428 v21392 v21428 v\
    21524 v21531 v36161 v36278 v36406 v36488 v36406 v36488 v36688 v36710;v21184 v21297 v21393 v214\
    29 v21396 v21433 v21525 v21532 v36157 v36274 v36405 v36487 v36399 v36479 v36684 v36703;v29664 \
    v29720 v29713 v29835 v35680 v35715 v36150 v36194 v35680 v36146 v35711 v36180 v36162 v42117 v42\
    111 v42247;v29663 v29721 v29712 v29834 v35682 v35716 v36151 v36195 v35677 v36145 v35710 v3617\
    9 v36160 v42118 v42110 v42246;v29667 v29725 v29716 v29838 v35674 v35718 v36153 v36197 v35678 v\
    36144 v35701 v36178 v36157 v42122 v42113 v42250;v29668 v29724 v29717 v29839 v35679 v35702 v361\
    51 v36192 v35672 v36147 v35712 v36181 v36155 v42120 v42115 v42252;v29666 v29723 v29715 v29837 \
    v35674 v35695 v36150 v36191 v35673 v36143 v35694 v36177 v36163 v42119 v42112 v42248"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21182/m5581 v21295/m5590 v21392/m5604 v214\
    28/m5609 v21392/m5619 v21428/m5500 v21524/m5643 v21531/m5658 v36161/m5670 v36278/m5682 v36406/\
    m5692 v36488/m5695 v36406/m5700 v36488/m5561 v36688/m5712 v36710/m5719;v21184/m5581 v21297/m55\
    90 v21393/m5606 v21429/m5611 v21396/m5619 v21433/m5500 v21525/m5645 v21532/m5659 v36157/m5671 \
    v36274/m5683 v36405/m5692 v36487/m5695 v36399/m5700 v36479/m5561 v36684/m5713 v36703/m5721;v29\
    664/m5473 v29720/m5477 v29713/m5489 v29835/m5613 v35680/m5498 v35715/m5501 v36150/m5515 v36194\
    /m5530 v35680/m5676 v36146/m5545 v35711/m5552 v36180/m5554 v36162/m5702 v42117/m5562 v42111/m5\
    571 v42247/m5722;v29663/m5583 v29721/m5477 v29712/m5489 v29834/m5613 v35682/m5498 v35716/m550\
    1 v36151/m5515 v36195/m5530 v35677/m5540 v36145/m5545 v35710/m5552 v36179/m5554 v36160/m5559 v\
    42118/m5562 v42110/m5571 v42246/m5722;v29667/m5585 v29725/m5477 v29716/m5489 v29838/m5613 v356\
    74/m5625 v35718/m5501 v36153/m5515 v36197/m5530 v35678/m5673 v36144/m5545 v35701/m5552 v36178/\
    m5554 v36157/m5701 v42122/m5562 v42113/m5571 v42250/m5722;v29668/m5585 v29724/m5477 v29717/m54\
    89 v29839/m5613 v35679/m5622 v35702/m5501 v36151/m5648 v36192/m5530 v35672/m5677 v36147/m5545 \
    v35712/m5552 v36181/m5554 v36155/m5702 v42120/m5562 v42115/m5571 v42252/m5722;v29666/m5585 v29\
    723/m5477 v29715/m5489 v29837/m5613 v35674/m5622 v35695/m5501 v36150/m5648 v36191/m5530 v35673\
    /m5673 v36143/m5545 v35694/m5552 v36177/m5554 v36163/m5702 v42119/m5562 v42112/m5571 v42248/m5\
    722"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows048From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21186 v21299 v21396 v21433 v21396 v21433 \
    v21525 v21532 v36156 v36273 v36398 v36478 v36398 v36478 v36683 v36702;v29665 v29727 v29728 v29\
    841 v35680 v35715 v36150 v36194 v35683 v36152 v35717 v36196 v36152 v42104 v42105 v42239;v2966\
    5 v29728 v29727 v29841 v35683 v35717 v36152 v36196 v35680 v36150 v35715 v36194 v36152 v42105 v\
    42104 v42239;v29672 v29732 v29731 v29844 v35674 v35718 v36153 v36197 v35680 v36152 v35703 v361\
    93 v36150 v42105 v42106 v42242;v29672 v29731 v29732 v29844 v35680 v35703 v36152 v36193 v35674 \
    v36153 v35718 v36197 v36150 v42106 v42105 v42242;v29671 v29730 v29730 v29843 v35674 v35695 v36\
    150 v36191 v35674 v36150 v35695 v36191 v36153 v42106 v42106 v42240"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21186/m5471 v21299/m5475 v21396/m5605 v21\
    433/m5610 v21396/m5620 v21433/m5630 v21525/m5646 v21532/m5663 v36156/m5537 v36273/m5542 v36398\
    /m5691 v36478/m5553 v36398/m5557 v36478/m5560 v36683/m5711 v36702/m5575;v29665/m5473 v29727/m5\
    477 v29728/m5489 v29841/m5494 v35680/m5624 v35715/m5632 v36150/m5647 v36194/m5665 v35683/m553\
    9 v36152/m5684 v35717/m5693 v36196/m5696 v36152/m5701 v42104/m5562 v42105/m5571 v42239/m5580;v\
    29665/m5583 v29728/m5477 v29727/m5489 v29841/m5613 v35683/m5497 v35717/m5632 v36152/m5647 v361\
    96/m5665 v35680/m5675 v36150/m5684 v35715/m5693 v36194/m5696 v36152/m5702 v42105/m5562 v42104/\
    m5571 v42239/m5722;v29672/m5585 v29732/m5477 v29731/m5489 v29844/m5613 v35674/m5626 v35718/m56\
    32 v36153/m5647 v36197/m5665 v35680/m5673 v36152/m5685 v35703/m5552 v36193/m5696 v36150/m5701 \
    v42105/m5563 v42106/m5714 v42242/m5722;v29672/m5584 v29731/m5477 v29732/m5489 v29844/m5494 v35\
    680/m5622 v35703/m5501 v36152/m5649 v36193/m5665 v35674/m5677 v36153/m5684 v35718/m5693 v36197\
    /m5696 v36150/m5702 v42106/m5563 v42105/m5714 v42242/m5580;v29671/m5584 v29730/m5477 v29730/m5\
    489 v29843/m5494 v35674/m5623 v35695/m5632 v36150/m5649 v36191/m5665 v35674/m5674 v36150/m568\
    5 v35695/m5693 v36191/m5696 v36153/m5702 v42106/m5562 v42106/m5571 v42240/m5580"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24864 v27290 v27773 v29092 v27773 v2909\
    2 v35671 v35881 v27300 v37215 v29134 v38895 v29134 v38895 v35908 v44303;v24865 v27295 v27774 v\
    29099 v27774 v29099 v35675 v35886 v27295 v37216 v29099 v38896 v29099 v38896 v35886 v44304;v248\
    58 v27291 v27759 v29083 v27767 v29093 v35672 v35882 v27298 v37207 v29114 v38877 v29132 v38887 \
    v35902 v44296;v24861 v27293 v27769 v29098 v27762 v29094 v35673 v35884 v27294 v37210 v29107 v38\
    889 v29090 v38880 v35893 v44298;v24866 v27294 v27777 v29100 v27776 v29097 v35674 v35885 v2730\
    1 v37218 v29129 v38900 v29135 v38899 v35907 v44306"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24864/m5587 v27290/m5592 v27773/m5607 v2\
    9092/m5614 v27773/m5627 v29092/m5633 v35671/m5650 v35881/m5666 v27300/m5681 v37215/m5687 v2913\
    4/m5694 v38895/m5697 v29134/m5703 v38895/m5704 v35908/m5715 v44303/m5723;v24865/m5589 v27295/m\
    5592 v27774/m5608 v29099/m5614 v27774/m5628 v29099/m5633 v35675/m5650 v35886/m5666 v27295/m567\
    8 v37216/m5689 v29099/m5694 v38896/m5698 v29099/m5703 v38896/m5705 v35886/m5715 v44304/m5726;v\
    24858/m5586 v27291/m5594 v27759/m5607 v29083/m5614 v27767/m5627 v29093/m5633 v35672/m5651 v358\
    82/m5667 v27298/m5680 v37207/m5686 v29114/m5694 v38877/m5697 v29132/m5703 v38887/m5704 v35902/\
    m5716 v44296/m5725;v24861/m5589 v27293/m5593 v27769/m5608 v29098/m5614 v27762/m5628 v29094/m56\
    33 v35673/m5652 v35884/m5668 v27294/m5681 v37210/m5689 v29107/m5694 v38889/m5698 v29090/m5703 \
    v38880/m5705 v35893/m5717 v44298/m5727;v24866/m5587 v27294/m5593 v27777/m5607 v29100/m5614 v27\
    776/m5627 v29097/m5633 v35674/m5653 v35885/m5669 v27301/m5680 v37218/m5687 v29129/m5694 v38900\
    /m5697 v29135/m5703 v38899/m5704 v35907/m5718 v44306/m5725"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows048From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24864 v27300 v27773 v29134 v27773 v2913\
    4 v35671 v35908 v27290 v37215 v29092 v38895 v29092 v38895 v35881 v44303;v24861 v27294 v27762 v\
    29090 v27769 v29107 v35673 v35893 v27293 v37210 v29094 v38880 v29098 v38889 v35884 v44298;v248\
    58 v27298 v27767 v29132 v27759 v29114 v35672 v35902 v27291 v37207 v29093 v38887 v29083 v38877 \
    v35882 v44296;v24866 v27301 v27776 v29135 v27777 v29129 v35674 v35907 v27294 v37218 v29097 v38\
    899 v29100 v38900 v35885 v44306"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24864/m5589 v27300/m5596 v27773/m5608 v\
    29134/m5614 v27773/m5628 v29134/m5633 v35671/m5654 v35908/m5666 v27290/m5678 v37215/m5689 v290\
    92/m5694 v38895/m5698 v29092/m5703 v38895/m5705 v35881/m5715 v44303/m5726;v24861/m5586 v27294/\
    m5596 v27762/m5607 v29090/m5614 v27769/m5627 v29107/m5633 v35673/m5655 v35893/m5667 v27293/m56\
    78 v37210/m5686 v29094/m5694 v38880/m5697 v29098/m5703 v38889/m5704 v35884/m5716 v44298/m5725;\
    v24858/m5589 v27298/m5597 v27767/m5608 v29132/m5614 v27759/m5628 v29114/m5633 v35672/m5656 v35\
    902/m5668 v27291/m5679 v37207/m5689 v29093/m5694 v38887/m5698 v29083/m5703 v38877/m5705 v35882\
    /m5717 v44296/m5727;v24866/m5588 v27301/m5595 v27776/m5608 v29135/m5614 v27777/m5628 v29129/m5\
    633 v35674/m5656 v35907/m5669 v27294/m5678 v37218/m5688 v29097/m5694 v38899/m5698 v29100/m570\
    3 v38900/m5705 v35885/m5718 v44306/m5728"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24857 v27291 v27758 v29084 v27758 v290\
    84 v35677 v35888 v27297 v37206 v29113 v38876 v29113 v38876 v35900 v44295;v24859 v27292 v27768 \
    v29106 v27760 v29085 v35678 v35890 v27292 v37208 v29106 v38888 v29085 v38878 v35890 v44297;v24\
    862 v27294 v27772 v29108 v27764 v29088 v35680 v35892 v27299 v37212 v29128 v38893 v29115 v3888\
    3 v35901 v44301"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24857/m5587 v27291/m5596 v27758/m\
      5607 v29084/m5614 v27758/m5627 v29084/m5633 v35677/m5650 v35888/m5666 v27297/m5681 v3720\
      6/m5687 v29113/m5694 v38876/m5697 v29113/m5703 v38876/m5704 v35900/m5715 v44295/m5723;v2\
      4859/m5589 v27292/m5595 v27768/m5608 v29106/m5614 v27760/m5628 v29085/m5633 v35678/m565\
      2 v35890/m5668 v27292/m5681 v37208/m5689 v29106/m5694 v38888/m5698 v29085/m5703 v38878/m\
      5705 v35890/m5717 v44297/m5727;v24862/m5587 v27294/m5595 v27772/m5607 v29108/m5614 v2776\
      4/m5627 v29088/m5633 v35680/m5652 v35892/m5668 v27299/m5681 v37212/m5687 v29128/m5694 v3\
      8893/m5697 v29115/m5703 v38883/m5704 v35901/m5717 v44301/m5724"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows056From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24857 v27297 v27758 v29113 v27758 v29\
    113 v35677 v35900 v27291 v37206 v29084 v38876 v29084 v38876 v35888 v44295;v24862 v27299 v2776\
    4 v29115 v27772 v29128 v35680 v35901 v27294 v37212 v29088 v38883 v29108 v38893 v35892 v44301"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24857/m5589 v27297/m5596 v27758/m560\
    8 v29113/m5614 v27758/m5628 v29113/m5633 v35677/m5654 v35900/m5666 v27291/m5681 v37206/m5689 v\
    29084/m5694 v38876/m5698 v29084/m5703 v38876/m5705 v35888/m5715 v44295/m5726;v24862/m5588 v272\
    99/m5594 v27764/m5608 v29115/m5614 v27772/m5628 v29128/m5633 v35680/m5655 v35901/m5667 v27294/\
    m5729 v37212/m5688 v29088/m5694 v38883/m5698 v29108/m5703 v38893/m5705 v35892/m5716 v44301/m57\
    30"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24868 v27301 v27781 v29130 v27781 v2\
    9130 v35683 v35906 v27301 v37224 v29130 v38910 v29130 v38910 v35906 v44313"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24868/m5589 v27301/m5592 v27781/m560\
    8 v29130/m5614 v27781/m5628 v29130/m5633 v35683/m5650 v35906/m5666 v27301/m5678 v37224/m5689 v\
    29130/m5694 v38910/m5698 v29130/m5703 v38910/m5705 v35906/m5715 v44313/m5726"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows056From000
end
end
end
