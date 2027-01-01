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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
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
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007866
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007930
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P010
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P012
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock024.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows032From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24136 v24542 v24542 v25122 v24542 v25122 v34699 v34777 v2\
    4542 v34699 v25122 v34777 v25122 v34777 v34777 v43648;v24137 v24524 v24535 v25107 v24524 v2509\
    2 v34691 v34757 v24535 v34691 v25112 v34768 v25107 v34757 v34768 v43649;v24138 v24541 v24541 v\
    25123 v24541 v25120 v34698 v34776 v24541 v34698 v25120 v34776 v25123 v34776 v34776 v43650;v018\
    49;v05988 v09570 v09570 v12809;v22040 v22167 v27408 v27439 v22167 v22347 v28473 v28528 v27408 \
    v28473 v31297 v38276 v27439 v28528 v38276 v38378;v01902;v05969 v09602 v09602 v12821;v22043 v22\
    171 v27417 v27443 v22171 v22350 v28475 v28530 v27417 v28475 v31292 v38280 v27443 v28530 v3828\
    0 v38382;v05975 v09609 v09609 v12811;v22031 v22156 v27416 v27439 v22156 v22338 v28448 v28503 v\
    27416 v28448 v31293 v38276 v27439 v28503 v38276 v38373;v22036 v22162 v27418 v27442 v22162 v223\
    43 v28455 v28510 v27418 v28455 v31295 v38269 v27442 v28510 v38269 v38367;v12293 v12554 v12554 \
    v12971;v22069 v22212 v28278 v28309 v22212 v22386 v28583 v28649 v28278 v28583 v38239 v38326 v28\
    309 v28649 v38326 v38429;v12287 v12571 v12571 v12990;v22072 v22216 v28279 v28310 v22216 v2238\
    9 v28585 v28651 v28279 v28585 v38245 v38332 v28310 v28651 v38332 v38433;v12299 v12533 v12533 v\
    12860;v22054 v22186 v28263 v28294 v22186 v22362 v28541 v28607 v28263 v28541 v38235 v38292 v282\
    94 v28607 v38292 v38400;v12304 v12577 v12577 v12946;v22060 v22201 v28270 v28301 v22201 v22377 \
    v28558 v28624 v28270 v28558 v38246 v38319 v28301 v28624 v38319 v38424;v22065 v22207 v28275 v28\
    306 v22207 v22382 v28565 v28631 v28275 v28565 v38241 v38311 v28306 v28631 v38311 v38418;v2348\
    3 v23649 v32130 v32589 v23649 v23792 v33307 v33414 v32130 v33307 v32357 v39135 v32589 v33414 v\
    39135 v39902"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24136/m4484 v24542/m4494 v24542/m4505 v25122/m4519 v24542\
    /m4532 v25122/m4540 v34699/m4550 v34777/m4565 v24542/m4578 v34699/m4591 v25122/m4603 v34777/m4\
    614 v25122/m4626 v34777/m4638 v34777/m4650 v43648/m4665;v24137/m4484 v24524/m4495 v24535/m450\
    5 v25107/m4519 v24524/m4531 v25092/m4540 v34691/m4552 v34757/m4567 v24535/m4578 v34691/m4592 v\
    25112/m4603 v34768/m4615 v25107/m4626 v34757/m4639 v34768/m4652 v43649/m4668;v24138/m4484 v245\
    41/m4495 v24541/m4506 v25123/m4519 v24541/m4531 v25120/m4540 v34698/m4553 v34776/m4568 v24541/\
    m4577 v34698/m4593 v25120/m4603 v34776/m4616 v25123/m4626 v34776/m4640 v34776/m4653 v43650/m46\
    69;v01849/m155;v05988/m4449 v09570/m4459 v09570/m4469 v12809/m4480;v22040/m4490 v22167/m4501 v\
    27408/m4514 v27439/m4526 v22167/m4536 v22347/m4544 v28473/m4559 v28528/m4573 v27408/m4584 v284\
    73/m4599 v31297/m4607 v38276/m4621 v27439/m4632 v28528/m4644 v38276/m4659 v38378/m4674;v01902/\
    m155;v05969/m4449 v09602/m4458 v09602/m4468 v12821/m4480;v22043/m4490 v22171/m4501 v27417/m451\
    4 v27443/m4526 v22171/m4536 v22350/m4544 v28475/m4559 v28530/m4573 v27417/m4584 v28475/m4599 v\
    31292/m4607 v38280/m4621 v27443/m4632 v28530/m4644 v38280/m4659 v38382/m4674;v05975/m4449 v096\
    09/m4458 v09609/m4468 v12811/m4479;v22031/m4490 v22156/m4501 v27416/m4514 v27439/m4525 v22156/\
    m4536 v22338/m4544 v28448/m4559 v28503/m4573 v27416/m4584 v28448/m4599 v31293/m4608 v38276/m46\
    20 v27439/m4631 v28503/m4644 v38276/m4658 v38373/m4674;v22036/m4490 v22162/m4501 v27418/m4514 \
    v27442/m4525 v22162/m4536 v22343/m4544 v28455/m4559 v28510/m4573 v27418/m4584 v28455/m4599 v31\
    295/m4607 v38269/m4620 v27442/m4631 v28510/m4644 v38269/m4658 v38367/m4674;v12293/m4450 v12554\
    /m4460 v12554/m4470 v12971/m4481;v22069/m4491 v22212/m4502 v28278/m4515 v28309/m4527 v22212/m4\
    537 v22386/m4545 v28583/m4560 v28649/m4574 v28278/m4585 v28583/m4600 v38239/m4609 v38326/m462\
    2 v28309/m4633 v28649/m4645 v38326/m4660 v38429/m4675;v12287/m4450 v12571/m4460 v12571/m4470 v\
    12990/m4481;v22072/m4491 v22216/m4502 v28279/m4515 v28310/m4527 v22216/m4537 v22389/m4545 v285\
    85/m4560 v28651/m4574 v28279/m4585 v28585/m4600 v38245/m4609 v38332/m4622 v28310/m4633 v28651/\
    m4645 v38332/m4660 v38433/m4675;v12299/m4450 v12533/m4460 v12533/m4470 v12860/m4481;v22054/m44\
    91 v22186/m4502 v28263/m4515 v28294/m4527 v22186/m4537 v22362/m4545 v28541/m4560 v28607/m4574 \
    v28263/m4585 v28541/m4600 v38235/m4609 v38292/m4622 v28294/m4633 v28607/m4645 v38292/m4660 v38\
    400/m4675;v12304/m4450 v12577/m4460 v12577/m4470 v12946/m4481;v22060/m4491 v22201/m4502 v28270\
    /m4515 v28301/m4527 v22201/m4537 v22377/m4545 v28558/m4560 v28624/m4574 v28270/m4585 v28558/m4\
    600 v38246/m4609 v38319/m4622 v28301/m4633 v28624/m4645 v38319/m4660 v38424/m4675;v22065/m449\
    1 v22207/m4502 v28275/m4515 v28306/m4527 v22207/m4537 v22382/m4545 v28565/m4560 v28631/m4574 v\
    28275/m4585 v28565/m4600 v38241/m4610 v38311/m4622 v28306/m4633 v28631/m4645 v38311/m4660 v384\
    18/m4675;v23483/m4492 v23649/m4503 v32130/m4517 v32589/m4529 v23649/m4538 v23792/m4546 v33307/\
    m4561 v33414/m4575 v32130/m4587 v33307/m4601 v32357/m4611 v39135/m4623 v32589/m4635 v33414/m46\
    46 v39135/m4661 v39902/m4676"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24140 v24517 v24519 v25088 v24519 v25088 v34686 v34751 v\
    24531 v34688 v25103 v34753 v25103 v34753 v34764 v43652;v24143 v24523 v24523 v25093 v24533 v251\
    06 v34690 v34756 v24533 v34690 v25106 v34756 v25113 v34767 v34767 v43654;v01865;v06038 v09516 \
    v09544 v12763;v22041 v22168 v27399 v27423 v22169 v22348 v28460 v28515 v27404 v28474 v31301 v38\
    258 v27436 v28529 v38267 v38380;v01918;v05981 v09529 v09596 v12777;v22044 v22172 v27402 v2742\
    7 v22173 v22351 v28461 v28516 v27413 v28476 v31296 v38260 v27442 v28531 v38269 v38384;v06006 v\
    09530 v09589 v12770;v22032 v22157 v27401 v27425 v22158 v22339 v28444 v28499 v27412 v28449 v312\
    94 v38259 v27438 v28504 v38268 v38375;v22037 v22163 v27402 v27426 v22164 v22344 v28451 v28506 \
    v27414 v28456 v31304 v38264 v27441 v28511 v38272 v38369;v12294 v12525 v12553 v12978;v22070 v22\
    213 v28262 v28293 v22214 v22387 v28570 v28636 v28278 v28584 v38244 v38328 v28309 v28650 v3833\
    0 v38431;v12310 v12541 v12585 v12997;v22073 v22217 v28264 v28295 v22218 v22390 v28571 v28637 v\
    28280 v28586 v38249 v38334 v28311 v28652 v38336 v38435;v12311 v12537 v12544 v12867;v22055 v221\
    87 v28259 v28290 v22188 v22363 v28537 v28603 v28264 v28542 v38237 v38294 v28295 v28608 v38296 \
    v38402;v12315 v12542 v12581 v12953;v22061 v22202 v28260 v28291 v22203 v22378 v28554 v28620 v28\
    271 v28559 v38248 v38321 v28302 v28625 v38323 v38426;v22066 v22208 v28261 v28292 v22209 v2238\
    3 v28561 v28627 v28276 v28566 v38243 v38313 v28307 v28632 v38315 v38420;v23485 v23652 v32133 v\
    32593 v23654 v23793 v33312 v33415 v32136 v33314 v32365 v39141 v32596 v33418 v39143 v39908"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24140/m4484 v24517/m4494 v24519/m4505 v25088/m4519 v2451\
    9/m4531 v25088/m4540 v34686/m4550 v34751/m4565 v24531/m4578 v34688/m4592 v25103/m4603 v34753/m\
    4615 v25103/m4626 v34753/m4639 v34764/m4650 v43652/m4666;v24143/m4483 v24523/m4494 v24523/m450\
    5 v25093/m4519 v24533/m4531 v25106/m4540 v34690/m4551 v34756/m4566 v24533/m4577 v34690/m4590 v\
    25106/m4603 v34756/m4615 v25113/m4626 v34767/m4639 v34767/m4651 v43654/m4667;v01865/m155;v0603\
    8/m4449 v09516/m4459 v09544/m4469 v12763/m4480;v22041/m4490 v22168/m4501 v27399/m4514 v27423/m\
    4526 v22169/m4536 v22348/m4544 v28460/m4559 v28515/m4573 v27404/m4584 v28474/m4599 v31301/m460\
    8 v38258/m4621 v27436/m4632 v28529/m4644 v38267/m4659 v38380/m4674;v01918/m155;v05981/m4449 v0\
    9529/m4458 v09596/m4469 v12777/m4480;v22044/m4490 v22172/m4501 v27402/m4514 v27427/m4526 v2217\
    3/m4536 v22351/m4544 v28461/m4559 v28516/m4573 v27413/m4584 v28476/m4599 v31296/m4607 v38260/m\
    4621 v27442/m4632 v28531/m4644 v38269/m4659 v38384/m4674;v06006/m4449 v09530/m4459 v09589/m446\
    9 v12770/m4480;v22032/m4490 v22157/m4501 v27401/m4514 v27425/m4526 v22158/m4536 v22339/m4544 v\
    28444/m4559 v28499/m4573 v27412/m4584 v28449/m4599 v31294/m4608 v38259/m4621 v27438/m4631 v285\
    04/m4644 v38268/m4659 v38375/m4674;v22037/m4490 v22163/m4501 v27402/m4513 v27426/m4526 v22164/\
    m4536 v22344/m4544 v28451/m4559 v28506/m4573 v27414/m4584 v28456/m4599 v31304/m4608 v38264/m46\
    21 v27441/m4632 v28511/m4644 v38272/m4659 v38369/m4674;v12294/m4452 v12525/m4462 v12553/m4473 \
    v12978/m4481;v22070/m4491 v22213/m4502 v28262/m4516 v28293/m4528 v22214/m4537 v22387/m4545 v28\
    570/m4560 v28636/m4574 v28278/m4586 v28584/m4600 v38244/m4609 v38328/m4622 v28309/m4634 v28650\
    /m4645 v38330/m4660 v38431/m4675;v12310/m4450 v12541/m4461 v12585/m4473 v12997/m4481;v22073/m4\
    491 v22217/m4502 v28264/m4516 v28295/m4528 v22218/m4537 v22390/m4545 v28571/m4560 v28637/m457\
    4 v28280/m4586 v28586/m4600 v38249/m4609 v38334/m4622 v28311/m4634 v28652/m4645 v38336/m4660 v\
    38435/m4675;v12311/m4453 v12537/m4461 v12544/m4471 v12867/m4481;v22055/m4491 v22187/m4502 v282\
    59/m4516 v28290/m4528 v22188/m4537 v22363/m4545 v28537/m4560 v28603/m4574 v28264/m4585 v28542/\
    m4600 v38237/m4610 v38294/m4622 v28295/m4633 v28608/m4645 v38296/m4660 v38402/m4675;v12315/m44\
    52 v12542/m4462 v12581/m4473 v12953/m4481;v22061/m4491 v22202/m4502 v28260/m4516 v28291/m4528 \
    v22203/m4537 v22378/m4545 v28554/m4560 v28620/m4574 v28271/m4585 v28559/m4600 v38248/m4610 v38\
    321/m4622 v28302/m4633 v28625/m4645 v38323/m4660 v38426/m4675;v22066/m4491 v22208/m4502 v28261\
    /m4516 v28292/m4528 v22209/m4537 v22383/m4545 v28561/m4560 v28627/m4574 v28276/m4585 v28566/m4\
    600 v38243/m4610 v38313/m4622 v28307/m4633 v28632/m4645 v38315/m4660 v38420/m4675;v23485/m449\
    2 v23652/m4503 v32133/m4517 v32593/m4529 v23654/m4538 v23793/m4546 v33312/m4561 v33415/m4575 v\
    32136/m4587 v33314/m4601 v32365/m4611 v39141/m4623 v32596/m4635 v33418/m4646 v39143/m4661 v399\
    08/m4676"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows032From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24145 v24540 v24540 v25121 v24540 v25121 v34697 v34775 \
    v24540 v34697 v25121 v34775 v25121 v34775 v34775 v43657;v01886;v06058 v09556 v09556 v12815;v22\
    042 v22170 v27406 v27432 v22170 v22349 v28465 v28520 v27406 v28465 v31308 v38278 v27432 v2852\
    0 v38278 v38379;v01939;v05994 v09588 v09588 v12825;v22045 v22174 v27414 v27434 v22174 v22352 v\
    28466 v28521 v27414 v28466 v31298 v38281 v27434 v28521 v38281 v38383;v06019 v09595 v09595 v128\
    17;v22033 v22159 v27412 v27430 v22159 v22340 v28445 v28500 v27412 v28445 v31298 v38277 v27430 \
    v28500 v38277 v38374;v22038 v22165 v27413 v27431 v22165 v22345 v28452 v28507 v27413 v28452 v31\
    308 v38270 v27431 v28507 v38270 v38368;v12324 v12563 v12563 v12984;v22071 v22215 v28269 v2830\
    0 v22215 v22388 v28575 v28641 v28269 v28575 v38242 v38327 v28300 v28641 v38327 v38430;v12314 v\
    12580 v12580 v13003;v22074 v22219 v28271 v28302 v22219 v22391 v28576 v28642 v28271 v28576 v382\
    47 v38333 v28302 v28642 v38333 v38434;v12317 v12543 v12543 v12873;v22056 v22189 v28260 v28291 \
    v22189 v22364 v28538 v28604 v28260 v28538 v38236 v38293 v28291 v28604 v38293 v38401;v12333 v12\
    584 v12584 v12959;v22062 v22204 v28267 v28298 v22204 v22379 v28555 v28621 v28267 v28555 v3824\
    7 v38320 v28298 v28621 v38320 v38425;v22067 v22210 v28268 v28299 v22210 v22384 v28562 v28628 v\
    28268 v28562 v38242 v38312 v28299 v28628 v38312 v38419;v23486 v23653 v32134 v32594 v23653 v237\
    94 v33311 v33416 v32134 v33311 v32368 v39139 v32594 v33416 v39139 v39906"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24145/m4484 v24540/m4494 v24540/m4505 v25121/m4519 v245\
    40/m4532 v25121/m4540 v34697/m4550 v34775/m4565 v24540/m4578 v34697/m4591 v25121/m4603 v34775/\
    m4614 v25121/m4626 v34775/m4638 v34775/m4650 v43657/m4665;v01886/m155;v06058/m4449 v09556/m445\
    9 v09556/m4469 v12815/m4480;v22042/m4490 v22170/m4501 v27406/m4514 v27432/m4525 v22170/m4536 v\
    22349/m4544 v28465/m4559 v28520/m4573 v27406/m4584 v28465/m4599 v31308/m4608 v38278/m4621 v274\
    32/m4631 v28520/m4644 v38278/m4659 v38379/m4674;v01939/m155;v05994/m4449 v09588/m4458 v09588/m\
    4468 v12825/m4480;v22045/m4490 v22174/m4501 v27414/m4513 v27434/m4525 v22174/m4536 v22352/m454\
    4 v28466/m4559 v28521/m4573 v27414/m4583 v28466/m4599 v31298/m4607 v38281/m4620 v27434/m4631 v\
    28521/m4644 v38281/m4658 v38383/m4674;v06019/m4449 v09595/m4458 v09595/m4468 v12817/m4479;v220\
    33/m4490 v22159/m4501 v27412/m4513 v27430/m4525 v22159/m4536 v22340/m4544 v28445/m4559 v28500/\
    m4573 v27412/m4583 v28445/m4599 v31298/m4608 v38277/m4620 v27430/m4631 v28500/m4644 v38277/m46\
    58 v38374/m4674;v22038/m4490 v22165/m4501 v27413/m4513 v27431/m4525 v22165/m4536 v22345/m4544 \
    v28452/m4559 v28507/m4573 v27413/m4583 v28452/m4599 v31308/m4607 v38270/m4620 v27431/m4631 v28\
    507/m4644 v38270/m4658 v38368/m4674;v12324/m4452 v12563/m4462 v12563/m4473 v12984/m4481;v22071\
    /m4491 v22215/m4502 v28269/m4516 v28300/m4528 v22215/m4537 v22388/m4545 v28575/m4560 v28641/m4\
    574 v28269/m4586 v28575/m4600 v38242/m4609 v38327/m4622 v28300/m4634 v28641/m4645 v38327/m466\
    0 v38430/m4675;v12314/m4450 v12580/m4461 v12580/m4472 v13003/m4481;v22074/m4491 v22219/m4502 v\
    28271/m4516 v28302/m4528 v22219/m4537 v22391/m4545 v28576/m4560 v28642/m4574 v28271/m4586 v285\
    76/m4600 v38247/m4609 v38333/m4622 v28302/m4634 v28642/m4645 v38333/m4660 v38434/m4675;v12317/\
    m4451 v12543/m4460 v12543/m4470 v12873/m4481;v22056/m4491 v22189/m4502 v28260/m4515 v28291/m45\
    27 v22189/m4537 v22364/m4545 v28538/m4560 v28604/m4574 v28260/m4585 v28538/m4600 v38236/m4609 \
    v38293/m4622 v28291/m4633 v28604/m4645 v38293/m4660 v38401/m4675;v12333/m4450 v12584/m4461 v12\
    584/m4472 v12959/m4481;v22062/m4491 v22204/m4502 v28267/m4516 v28298/m4528 v22204/m4537 v22379\
    /m4545 v28555/m4560 v28621/m4574 v28267/m4586 v28555/m4600 v38247/m4610 v38320/m4622 v28298/m4\
    634 v28621/m4645 v38320/m4660 v38425/m4675;v22067/m4491 v22210/m4502 v28268/m4516 v28299/m452\
    8 v22210/m4537 v22384/m4545 v28562/m4560 v28628/m4574 v28268/m4586 v28562/m4600 v38242/m4610 v\
    38312/m4622 v28299/m4634 v28628/m4645 v38312/m4660 v38419/m4675;v23486/m4492 v23653/m4503 v321\
    34/m4517 v32594/m4529 v23653/m4538 v23794/m4546 v33311/m4561 v33416/m4575 v32134/m4587 v33311/\
    m4601 v32368/m4611 v39139/m4623 v32594/m4635 v33416/m4646 v39139/m4661 v39906/m4676"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00014;v00228;v01079;v00049;v00193;v01024;v00259;v\
      01058;v01098;v00408;v01244;v00341;v01189;v00341;v01147;v00432;v01223;v01263;v01375"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00014/m0;v00228/m12;v01079/m4253;v00049/m0;v00193/m12;\
    v01024/m4253;v00259/m12;v01058/m4254;v01098/m4253;v00408/m14;v01244/m4255;v00341/m14;v01189/m4\
    255;v00341/m15;v01147/m4255;v00432/m14;v01223/m4256;v01263/m4255;v01375/m268"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows040From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00863 v01907;v04740 v05195 v07092 v08574;v00193;v0078\
    9 v01854;v04714 v05181 v07032 v08548;v00843 v01925;v04721 v05097 v07065 v08586;v04747 v05160 v\
    07085 v08593;v01246 v02157;v04928 v05391 v08276 v08765;v01149 v02073;v04916 v05377 v08241 v087\
    23;v01191 v02077;v04917 v05251 v08243 v08674;v01224 v02173;v04922 v05293 v08281 v08779;v04933 \
    v05356 v08288 v08786;v05046 v06301 v07470 v09128"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00863/m253 v01907/m281;v04740/m4345 v05195/m4363 v070\
    92/m4378 v08574/m4391;v00193/m12;v00789/m253 v01854/m281;v04714/m4345 v05181/m4363 v07032/m437\
    8 v08548/m4391;v00843/m254 v01925/m282;v04721/m4346 v05097/m4363 v07065/m4378 v08586/m4391;v04\
    747/m4345 v05160/m4363 v07085/m4378 v08593/m4391;v01246/m255 v02157/m283;v04928/m4348 v05391/m\
    4367 v08276/m4381 v08765/m4393;v01149/m255 v02073/m283;v04916/m4348 v05377/m4367 v08241/m4381 \
    v08723/m4393;v01191/m255 v02077/m284;v04917/m4349 v05251/m4367 v08243/m4382 v08674/m4393;v0122\
    4/m256 v02173/m283;v04922/m4351 v05293/m4367 v08281/m4381 v08779/m4393;v04933/m4349 v05356/m43\
    67 v08288/m4382 v08786/m4393;v05046/m4354 v06301/m4371 v07470/m4687 v09128/m4688"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17922 v17941 v18077 v18149 v18077 v18149 v20012 v200\
    32 v24479 v25964 v24708 v26506 v24708 v26506 v30402 v30871;v01024;v04714 v05181 v07032 v08548;\
    v17919 v17940 v18074 v18146 v18074 v18146 v20011 v20031 v24466 v25959 v24699 v26498 v24699 v26\
    498 v30398 v30866;v04733 v05202 v07066 v08587;v17921 v17934 v18078 v18150 v18059 v18131 v2000\
    3 v20023 v24472 v25967 v24706 v26513 v24703 v26509 v30404 v30874;v17923 v17938 v18079 v18151 v\
    18070 v18142 v20009 v20029 v24478 v25966 v24694 v26511 v24709 v26510 v30403 v30873;v05146 v058\
    67 v08277 v08766;v17935 v17961 v18461 v18551 v18113 v18194 v20063 v20102 v25628 v25999 v25847 \
    v26737 v25755 v26561 v30432 v30908;v05083 v05837 v08242 v08724;v17930 v17958 v18458 v18548 v18\
    110 v18191 v20062 v20101 v25622 v25992 v25840 v26729 v25748 v26553 v30426 v30901;v05118 v0583\
    8 v08244 v08675;v17926 v17947 v18454 v18544 v18088 v18161 v20039 v20078 v25622 v25984 v25840 v\
    26720 v25740 v26544 v30419 v30893;v05167 v05877 v08282 v08780;v17932 v17953 v18462 v18552 v180\
    95 v18176 v20045 v20084 v25630 v26002 v25851 v26744 v25759 v26564 v30434 v30911;v17936 v17956 \
    v18463 v18553 v18106 v18187 v20052 v20091 v25631 v26001 v25849 v26742 v25760 v26565 v30433 v30\
    910;v18068 v18446 v18837 v18882 v19032 v19522 v20812 v20938 v24645 v26078 v24798 v26616 v2607\
    8 v26993 v30498 v30990"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17922/m4692 v17941/m4700 v18077/m4705 v18149/m4709 v\
    18077/m4712 v18149/m4715 v20012/m4718 v20032/m4725 v24479/m4733 v25964/m4737 v24708/m4741 v265\
    06/m4745 v24708/m4748 v26506/m4751 v30402/m4755 v30871/m4761;v01024/m4253;v04714/m4677 v05181/\
    m4679 v07032/m4683 v08548/m4689;v17919/m4692 v17940/m4700 v18074/m4705 v18146/m4709 v18074/m47\
    12 v18146/m4715 v20011/m4718 v20031/m4725 v24466/m4733 v25959/m4737 v24699/m4741 v26498/m4745 \
    v24699/m4748 v26498/m4751 v30398/m4755 v30866/m4761;v04733/m4677 v05202/m4679 v07066/m4684 v08\
    587/m4690;v17921/m4694 v17934/m4701 v18078/m4705 v18150/m4709 v18059/m4712 v18131/m4715 v20003\
    /m4720 v20023/m4727 v24472/m4733 v25967/m4738 v24706/m4741 v26513/m4745 v24703/m4748 v26509/m4\
    751 v30404/m4756 v30874/m4762;v17923/m4693 v17938/m4701 v18079/m4705 v18151/m4709 v18070/m471\
    2 v18142/m4715 v20009/m4721 v20029/m4728 v24478/m4732 v25966/m4738 v24694/m4741 v26511/m4745 v\
    24709/m4748 v26510/m4751 v30403/m4757 v30873/m4763;v05146/m4678 v05867/m4680 v08277/m4685 v087\
    66/m4691;v17935/m4697 v17961/m4702 v18461/m4706 v18551/m4710 v18113/m4713 v18194/m4716 v20063/\
    m4722 v20102/m4729 v25628/m4734 v25999/m4739 v25847/m4743 v26737/m4746 v25755/m4749 v26561/m47\
    52 v30432/m4758 v30908/m4764;v05083/m4678 v05837/m4680 v08242/m4685 v08724/m4691;v17930/m4697 \
    v17958/m4702 v18458/m4706 v18548/m4710 v18110/m4713 v18191/m4716 v20062/m4722 v20101/m4729 v25\
    622/m4734 v25992/m4739 v25840/m4742 v26729/m4746 v25748/m4749 v26553/m4752 v30426/m4758 v30901\
    /m4764;v05118/m4678 v05838/m4681 v08244/m4686 v08675/m4691;v17926/m4697 v17947/m4702 v18454/m4\
    706 v18544/m4710 v18088/m4713 v18161/m4716 v20039/m4722 v20078/m4729 v25622/m4735 v25984/m473\
    9 v25840/m4743 v26720/m4746 v25740/m4749 v26544/m4752 v30419/m4758 v30893/m4764;v05167/m4678 v\
    05877/m4680 v08282/m4685 v08780/m4691;v17932/m4698 v17953/m4702 v18462/m4706 v18552/m4710 v180\
    95/m4713 v18176/m4716 v20045/m4722 v20084/m4729 v25630/m4734 v26002/m4739 v25851/m4743 v26744/\
    m4746 v25759/m4749 v26564/m4752 v30434/m4758 v30911/m4764;v17936/m4697 v17956/m4702 v18463/m47\
    06 v18553/m4710 v18106/m4713 v18187/m4716 v20052/m4723 v20091/m4730 v25631/m4735 v26001/m4739 \
    v25849/m4742 v26742/m4746 v25760/m4749 v26565/m4752 v30433/m4759 v30910/m4765;v18068/m4699 v18\
    446/m4704 v18837/m4707 v18882/m4711 v19032/m4714 v19522/m4717 v20812/m4724 v20938/m4731 v24645\
    /m4736 v26078/m4740 v24798/m4744 v26616/m4747 v26078/m4750 v26993/m4754 v30498/m4760 v30990/m4\
    766"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows040From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00021;v00170;v01003;v00201;v01043;v01058;v00341;v01\
    189;v00282;v01168;v00314;v01126;v00376;v01208;v01223;v01315"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00021/m1;v00170/m12;v01003/m4253;v00201/m13;v01043/\
    m4253;v01058/m4253;v00341/m14;v01189/m4255;v00282/m14;v01168/m4255;v00314/m14;v01126/m4255;v00\
    376/m14;v01208/m4255;v01223/m4255;v01315/m267"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00752 v01838;v04695 v05174 v07012 v08542;v00769 v0\
    1872;v04702 v05090 v07018 v08560;v04721 v05153 v07025 v08567;v01149 v02073;v04916 v05377 v0824\
    1 v08723;v01112 v02036;v04905 v05370 v08229 v08716;v01128 v02057;v04911 v05244 v08236 v08667;v\
    01127 v02094;v04910 v05286 v08248 v08737;v04922 v05349 v08262 v08744;v05003 v06224 v07433 v091\
    03"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00752/m253 v01838/m281;v04695/m4345 v05174/m4363 v\
    07012/m4378 v08542/m4391;v00769/m254 v01872/m282;v04702/m4345 v05090/m4363 v07018/m4378 v08560\
    /m4391;v04721/m4345 v05153/m4363 v07025/m4378 v08567/m4391;v01149/m255 v02073/m283;v04916/m434\
    8 v05377/m4367 v08241/m4381 v08723/m4393;v01112/m256 v02036/m283;v04905/m4350 v05370/m4367 v08\
    229/m4381 v08716/m4393;v01128/m255 v02057/m283;v04911/m4348 v05244/m4367 v08236/m4381 v08667/m\
    4393;v01127/m256 v02094/m283;v04910/m4350 v05286/m4367 v08248/m4381 v08737/m4393;v04922/m4350 \
    v05349/m4367 v08262/m4381 v08744/m4393;v05003/m4354 v06224/m4371 v07433/m4687 v09103/m4688"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows040From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17918 v17939 v18073 v18145 v18073 v18145 v20010 v\
    20030 v24462 v25958 v24696 v26497 v24696 v26497 v30397 v30865;v04707 v05188 v07019 v08561;v179\
    20 v17933 v18075 v18147 v18058 v18130 v20002 v20022 v24463 v25962 v24698 v26505 v24697 v26501 \
    v30400 v30869;v17921 v17937 v18076 v18148 v18069 v18141 v20008 v20028 v24465 v25961 v24691 v26\
    503 v24700 v26502 v30399 v30868;v05083 v05837 v08242 v08724;v17930 v17958 v18458 v18548 v1811\
    0 v18191 v20062 v20101 v25622 v25992 v25840 v26729 v25748 v26553 v30426 v30901;v05069 v05824 v\
    08230 v08717;v17929 v17957 v18457 v18547 v18109 v18190 v20061 v20100 v25620 v25991 v25838 v267\
    28 v25747 v26552 v30425 v30900;v05076 v05831 v08237 v08668;v17925 v17946 v18453 v18543 v18087 \
    v18160 v20038 v20077 v25621 v25983 v25839 v26719 v25739 v26543 v30418 v30892;v05104 v05860 v08\
    249 v08738;v17931 v17952 v18459 v18549 v18094 v18175 v20044 v20083 v25625 v25995 v25846 v2673\
    6 v25752 v26556 v30428 v30904;v17932 v17955 v18460 v18550 v18105 v18186 v20051 v20090 v25627 v\
    25994 v25842 v26734 v25753 v26557 v30427 v30903;v18057 v18433 v18831 v18879 v19019 v19507 v208\
    08 v20933 v24633 v26071 v24789 v26608 v26063 v26985 v30493 v30984"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17918/m4692 v17939/m4700 v18073/m4705 v18145/m470\
    9 v18073/m4712 v18145/m4715 v20010/m4718 v20030/m4725 v24462/m4733 v25958/m4737 v24696/m4741 v\
    26497/m4745 v24696/m4748 v26497/m4751 v30397/m4755 v30865/m4761;v04707/m4677 v05188/m4679 v070\
    19/m4684 v08561/m4690;v17920/m4693 v17933/m4701 v18075/m4705 v18147/m4709 v18058/m4712 v18130/\
    m4715 v20002/m4720 v20022/m4727 v24463/m4733 v25962/m4738 v24698/m4741 v26505/m4745 v24697/m47\
    48 v26501/m4751 v30400/m4756 v30869/m4762;v17921/m4693 v17937/m4701 v18076/m4705 v18148/m4709 \
    v18069/m4712 v18141/m4715 v20008/m4721 v20028/m4728 v24465/m4732 v25961/m4738 v24691/m4741 v26\
    503/m4745 v24700/m4748 v26502/m4751 v30399/m4757 v30868/m4763;v05083/m4678 v05837/m4680 v08242\
    /m4685 v08724/m4691;v17930/m4697 v17958/m4702 v18458/m4706 v18548/m4710 v18110/m4713 v18191/m4\
    716 v20062/m4722 v20101/m4729 v25622/m4734 v25992/m4739 v25840/m4742 v26729/m4746 v25748/m474\
    9 v26553/m4752 v30426/m4758 v30901/m4764;v05069/m4678 v05824/m4680 v08230/m4685 v08717/m4691;v\
    17929/m4697 v17957/m4702 v18457/m4706 v18547/m4710 v18109/m4713 v18190/m4716 v20061/m4722 v201\
    00/m4729 v25620/m4734 v25991/m4739 v25838/m4742 v26728/m4746 v25747/m4749 v26552/m4752 v30425/\
    m4758 v30900/m4764;v05076/m4678 v05831/m4680 v08237/m4685 v08668/m4691;v17925/m4697 v17946/m47\
    02 v18453/m4706 v18543/m4710 v18087/m4713 v18160/m4716 v20038/m4722 v20077/m4729 v25621/m4734 \
    v25983/m4739 v25839/m4743 v26719/m4746 v25739/m4749 v26543/m4752 v30418/m4758 v30892/m4764;v05\
    104/m4678 v05860/m4680 v08249/m4685 v08738/m4691;v17931/m4697 v17952/m4702 v18459/m4706 v18549\
    /m4710 v18094/m4713 v18175/m4716 v20044/m4722 v20083/m4729 v25625/m4734 v25995/m4739 v25846/m4\
    742 v26736/m4746 v25752/m4749 v26556/m4752 v30428/m4758 v30904/m4764;v17932/m4697 v17955/m470\
    2 v18460/m4706 v18550/m4710 v18105/m4713 v18186/m4716 v20051/m4723 v20090/m4730 v25627/m4734 v\
    25994/m4739 v25842/m4742 v26734/m4746 v25753/m4749 v26557/m4752 v30427/m4759 v30903/m4765;v180\
    57/m4699 v18433/m4704 v18831/m4707 v18879/m4711 v19019/m4714 v19507/m4717 v20808/m4724 v20933/\
    m4731 v24633/m4736 v26071/m4740 v24789/m4744 v26608/m4747 v26063/m4750 v26985/m4753 v30493/m47\
    60 v30984/m4766"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00826 v01981;v04707 v05104 v07045 v08634;v0\
      4733 v05167 v07059 v08641;v01264 v02189;v04932 v05398 v08286 v08793;v01148 v02115;v0491\
      5 v05384 v08255 v08751;v01225 v02140;v04923 v05258 v08264 v08702;v01190 v02226;v04915 v0\
      5300 v08303 v08856;v04932 v05363 v08322 v08877;v05052 v06329 v07464 v09140"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00826/m253 v01981/m281;v04707/m4346 v05104/m436\
    3 v07045/m4378 v08634/m4391;v04733/m4346 v05167/m4363 v07059/m4377 v08641/m4390;v01264/m256 v0\
    2189/m283;v04932/m4350 v05398/m4367 v08286/m4381 v08793/m4393;v01148/m256 v02115/m283;v04915/m\
    4350 v05384/m4367 v08255/m4381 v08751/m4393;v01225/m255 v02140/m284;v04923/m4349 v05258/m4367 \
    v08264/m4382 v08702/m4393;v01190/m256 v02226/m283;v04915/m4351 v05300/m4367 v08303/m4381 v0885\
    6/m4393;v04932/m4351 v05363/m4367 v08322/m4381 v08877/m4393;v05052/m4355 v06329/m4371 v07464/m\
    4385 v09140/m4396"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows040From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17920 v17931 v18060 v18132 v18060 v18132 v2000\
    0 v20020 v24468 v25979 v24702 v26531 v24702 v26531 v30414 v30888;v17921 v17932 v18061 v18133 v\
    18071 v18143 v20001 v20021 v24470 v25976 v24692 v26529 v24707 v26535 v30411 v30885;v05153 v058\
    53 v08287 v08794;v17937 v17960 v18436 v18526 v18114 v18195 v20056 v20095 v25631 v26004 v25849 \
    v26740 v25761 v26568 v30436 v30913;v05090 v05843 v08256 v08752;v17933 v17959 v18435 v18525 v18\
    111 v18192 v20055 v20094 v25626 v25997 v25844 v26732 v25754 v26560 v30430 v30906;v05125 v0584\
    8 v08265 v08703;v17927 v17948 v18434 v18524 v18089 v18162 v20036 v20075 v25627 v25989 v25842 v\
    26723 v25746 v26551 v30423 v30898;v05188 v05860 v08304 v08857;v17933 v17952 v18437 v18527 v180\
    96 v18177 v20042 v20081 v25638 v26019 v25860 v26762 v25779 v26586 v30447 v30930;v17937 v17955 \
    v18438 v18528 v18107 v18188 v20048 v20087 v25640 v26015 v25858 v26760 v25781 v26590 v30443 v30\
    926;v18069 v18448 v18834 v18870 v19036 v19527 v20813 v20940 v24639 v26081 v24793 v26619 v2608\
    4 v26997 v30501 v30994"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17920/m4696 v17931/m4700 v18060/m4705 v181\
      32/m4709 v18060/m4712 v18132/m4715 v20000/m4718 v20020/m4725 v24468/m4733 v25979/m4737 v\
      24702/m4741 v26531/m4745 v24702/m4748 v26531/m4751 v30414/m4755 v30888/m4761;v17921/m469\
      5 v17932/m4700 v18061/m4705 v18133/m4709 v18071/m4712 v18143/m4715 v20001/m4719 v20021/m\
      4726 v24470/m4732 v25976/m4738 v24692/m4741 v26529/m4745 v24707/m4748 v26535/m4751 v3041\
      1/m4757 v30885/m4763;v05153/m4678 v05853/m4682 v08287/m4685 v08794/m4691;v17937/m4697 v1\
      7960/m4703 v18436/m4706 v18526/m4710 v18114/m4713 v18195/m4716 v20056/m4722 v20095/m472\
      9 v25631/m4734 v26004/m4739 v25849/m4743 v26740/m4746 v25761/m4749 v26568/m4752 v30436/m\
      4758 v30913/m4764;v05090/m4678 v05843/m4680 v08256/m4685 v08752/m4691;v17933/m4697 v1795\
      9/m4702 v18435/m4706 v18525/m4710 v18111/m4713 v18192/m4716 v20055/m4722 v20094/m4729 v2\
      5626/m4734 v25997/m4739 v25844/m4742 v26732/m4746 v25754/m4749 v26560/m4752 v30430/m475\
      8 v30906/m4764;v05125/m4678 v05848/m4682 v08265/m4686 v08703/m4691;v17927/m4697 v17948/m\
      4702 v18434/m4706 v18524/m4710 v18089/m4713 v18162/m4716 v20036/m4722 v20075/m4729 v2562\
      7/m4735 v25989/m4739 v25842/m4743 v26723/m4746 v25746/m4749 v26551/m4752 v30423/m4758 v3\
      0898/m4764;v05188/m4678 v05860/m4682 v08304/m4685 v08857/m4691;v17933/m4698 v17952/m470\
      3 v18437/m4706 v18527/m4710 v18096/m4713 v18177/m4716 v20042/m4722 v20081/m4729 v25638/m\
      4734 v26019/m4739 v25860/m4743 v26762/m4746 v25779/m4749 v26586/m4752 v30447/m4758 v3093\
      0/m4764;v17937/m4698 v17955/m4703 v18438/m4706 v18528/m4710 v18107/m4713 v18188/m4716 v2\
      0048/m4723 v20087/m4730 v25640/m4734 v26015/m4739 v25858/m4743 v26760/m4746 v25781/m474\
      9 v26590/m4752 v30443/m4759 v30926/m4765;v18069/m4699 v18448/m4704 v18834/m4708 v18870/m\
      4711 v19036/m4714 v19527/m4717 v20813/m4724 v20940/m4731 v24639/m4736 v26081/m4740 v2479\
      3/m4744 v26619/m4747 v26084/m4750 v26997/m4754 v30501/m4760 v30994/m4766"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17923 v17936 v18072 v18144 v18072 v18144 v2000\
    7 v20027 v24477 v25975 v24695 v26533 v24695 v26533 v30410 v30884;v05160 v05872 v08294 v08801;v\
    17938 v17962 v18449 v18539 v18115 v18196 v20060 v20099 v25629 v26003 v25850 v26741 v25757 v265\
    66 v30435 v30912;v05097 v05853 v08270 v08759;v17934 v17960 v18448 v18538 v18112 v18193 v20059 \
    v20098 v25624 v25996 v25845 v26733 v25750 v26558 v30429 v30905;v05132 v05854 v08272 v08710;v17\
    928 v17949 v18447 v18537 v18090 v18163 v20037 v20076 v25623 v25988 v25843 v26724 v25742 v2654\
    9 v30422 v30897;v05202 v05877 v08311 v08864;v17934 v17953 v18450 v18540 v18097 v18178 v20043 v\
    20082 v25634 v26018 v25863 v26766 v25770 v26584 v30446 v30929;v17938 v17956 v18451 v18541 v181\
    08 v18189 v20050 v20089 v25635 v26014 v25859 v26764 v25771 v26588 v30442 v30925;v18070 v18449 \
    v18838 v18875 v19037 v19528 v20814 v20941 v24646 v26080 v24799 v26620 v26080 v26996 v30500 v30\
    993"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17923/m4696 v17936/m4700 v18072/m4705 v18\
      144/m4709 v18072/m4712 v18144/m4715 v20007/m4718 v20027/m4725 v24477/m4733 v25975/m4737 \
      v24695/m4741 v26533/m4745 v24695/m4748 v26533/m4751 v30410/m4755 v30884/m4761;v05160/m46\
      78 v05872/m4680 v08294/m4685 v08801/m4691;v17938/m4697 v17962/m4702 v18449/m4706 v18539/\
      m4710 v18115/m4713 v18196/m4716 v20060/m4722 v20099/m4729 v25629/m4735 v26003/m4739 v258\
      50/m4743 v26741/m4746 v25757/m4749 v26566/m4752 v30435/m4758 v30912/m4764;v05097/m4678 v\
      05853/m4680 v08270/m4685 v08759/m4691;v17934/m4697 v17960/m4702 v18448/m4706 v18538/m471\
      0 v18112/m4713 v18193/m4716 v20059/m4722 v20098/m4729 v25624/m4734 v25996/m4739 v25845/m\
      4742 v26733/m4746 v25750/m4749 v26558/m4752 v30429/m4758 v30905/m4764;v05132/m4678 v0585\
      4/m4681 v08272/m4686 v08710/m4691;v17928/m4697 v17949/m4702 v18447/m4706 v18537/m4710 v1\
      8090/m4713 v18163/m4716 v20037/m4722 v20076/m4729 v25623/m4735 v25988/m4739 v25843/m474\
      3 v26724/m4746 v25742/m4749 v26549/m4752 v30422/m4758 v30897/m4764;v05202/m4678 v05877/m\
      4682 v08311/m4685 v08864/m4691;v17934/m4698 v17953/m4703 v18450/m4706 v18540/m4710 v1809\
      7/m4713 v18178/m4716 v20043/m4722 v20082/m4729 v25634/m4735 v26018/m4739 v25863/m4743 v2\
      6766/m4746 v25770/m4749 v26584/m4752 v30446/m4758 v30929/m4764;v17938/m4698 v17956/m470\
      3 v18451/m4706 v18541/m4710 v18108/m4713 v18189/m4716 v20050/m4723 v20089/m4730 v25635/m\
      4735 v26014/m4739 v25859/m4742 v26764/m4746 v25771/m4749 v26588/m4752 v30442/m4759 v3092\
      5/m4765;v18070/m4699 v18449/m4704 v18838/m4707 v18875/m4711 v19037/m4714 v19528/m4717 v2\
      0814/m4724 v20941/m4731 v24646/m4736 v26080/m4740 v24799/m4744 v26620/m4747 v26080/m475\
      0 v26996/m4754 v30500/m4760 v30993/m4766"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock024.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows048From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01626 v02367;v05342 v05951 v08422 v09006;v014\
    89 v02314;v05279 v05921 v08402 v08980;v01565 v02317;v05237 v05898 v08361 v08932;v01644 v02380;\
    v05349 v05937 v08428 v09018;v05356 v05956 v08435 v09025;v05618 v06744 v08421 v09276"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01626/m257 v02367/m285;v05342/m4353 v05951/m4\
    368 v08422/m4384 v09006/m4395;v01489/m257 v02314/m285;v05279/m4353 v05921/m4368 v08402/m4384 v\
    08980/m4395;v01565/m258 v02317/m288;v05237/m4353 v05898/m4368 v08361/m4384 v08932/m4395;v01644\
    /m258 v02380/m286;v05349/m4353 v05937/m4370 v08428/m4384 v09018/m4395;v05356/m4353 v05956/m436\
    8 v08435/m4384 v09025/m4395;v05618/m4356 v06744/m4372 v08421/m4386 v09276/m4397"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17954 v18384 v18506 v18606 v18506 v1860\
      6 v20384 v20413 v25682 v26043 v25892 v26803 v25892 v26803 v30470 v30955;v05279 v05921 v0\
      8402 v08980;v17951 v18381 v18503 v18603 v18503 v18603 v20383 v20412 v25678 v26038 v2588\
      5 v26795 v25885 v26795 v30466 v30950;v05314 v05922 v08362 v08933;v17945 v18377 v18499 v1\
      8599 v18473 v18564 v20369 v20398 v25671 v26030 v25877 v26786 v25868 v26776 v30459 v30942\
      \x3bv05363 v05961 v08429 v09019;v17955 v18383 v18507 v18607 v18481 v18581 v20375 v20404 \
      v25683 v26046 v25898 v26810 v25894 v26806 v30472 v30958;v17956 v18385 v18508 v18608 v184\
      94 v18594 v20381 v20410 v25684 v26045 v25896 v26808 v25895 v26807 v30471 v30957;v18104 v\
      18491 v18854 v18916 v19122 v19632 v20839 v20971 v25655 v26133 v25810 v26682 v26298 v2708\
      2 v30549 v31050"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17954/m4774 v18384/m4777 v18506/m4783 v18606\
    /m4786 v18506/m4788 v18606/m4790 v20384/m4792 v20413/m4797 v25682/m4802 v26043/m4806 v25892/m4\
    809 v26803/m4811 v25892/m4813 v26803/m4816 v30470/m4818 v30955/m4823;v05279/m4767 v05921/m476\
    8 v08402/m4770 v08980/m4772;v17951/m4774 v18381/m4777 v18503/m4783 v18603/m4786 v18503/m4788 v\
    18603/m4790 v20383/m4792 v20412/m4797 v25678/m4802 v26038/m4806 v25885/m4809 v26795/m4811 v258\
    85/m4813 v26795/m4816 v30466/m4818 v30950/m4823;v05314/m4767 v05922/m4769 v08362/m4771 v08933/\
    m4773;v17945/m4775 v18377/m4778 v18499/m4783 v18599/m4786 v18473/m4788 v18564/m4790 v20369/m47\
    94 v20398/m4799 v25671/m4803 v26030/m4807 v25877/m4809 v26786/m4811 v25868/m4813 v26776/m4816 \
    v30459/m4820 v30942/m4825;v05363/m4767 v05961/m4768 v08429/m4771 v09019/m4773;v17955/m4775 v18\
    383/m4779 v18507/m4783 v18607/m4786 v18481/m4788 v18581/m4790 v20375/m4794 v20404/m4799 v25683\
    /m4803 v26046/m4807 v25898/m4809 v26810/m4811 v25894/m4813 v26806/m4816 v30472/m4820 v30958/m4\
    825;v17956/m4775 v18385/m4778 v18508/m4783 v18608/m4786 v18494/m4788 v18594/m4790 v20381/m479\
    5 v20410/m4800 v25684/m4803 v26045/m4807 v25896/m4809 v26808/m4811 v25895/m4813 v26807/m4816 v\
    30471/m4821 v30957/m4826;v18104/m4776 v18491/m4782 v18854/m4784 v18916/m4787 v19122/m4789 v196\
    32/m4791 v20839/m4796 v20971/m4801 v25655/m4805 v26133/m4808 v25810/m4810 v26682/m4812 v26298/\
    m4815 v27082/m4817 v30549/m4822 v31050/m4827"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows048From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01452 v02282;v05265 v05908 v08396 v08974;v0\
    1470 v02300;v05223 v05891 v08354 v08925;v01507 v02332;v05286 v05927 v08408 v08992;v05293 v0593\
    7 v08415 v08999;v05513 v06678 v08360 v09235"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01452/m257 v02282/m285;v05265/m4353 v05908/\
    m4368 v08396/m4384 v08974/m4395;v01470/m258 v02300/m286;v05223/m4353 v05891/m4368 v08354/m438\
    4 v08925/m4395;v01507/m258 v02332/m286;v05286/m4353 v05927/m4368 v08408/m4384 v08992/m4395;v05\
    293/m4353 v05937/m4368 v08415/m4384 v08999/m4395;v05513/m4356 v06678/m4372 v08360/m4386 v09235\
    /m4397"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17950 v18380 v18502 v18602 v18502 v18602 v\
    20382 v20411 v25677 v26037 v25884 v26794 v25884 v26794 v30465 v30949;v05272 v05915 v08355 v089\
    26;v17944 v18376 v18498 v18598 v18472 v18563 v20368 v20397 v25670 v26029 v25876 v26785 v25867 \
    v26775 v30458 v30941;v05300 v05944 v08409 v08993;v17952 v18382 v18504 v18604 v18480 v18580 v20\
    374 v20403 v25679 v26041 v25891 v26802 v25887 v26798 v30468 v30953;v17953 v18383 v18505 v1860\
    5 v18493 v18593 v20380 v20409 v25680 v26040 v25889 v26800 v25888 v26799 v30467 v30952;v18093 v\
    18478 v18848 v18913 v19109 v19617 v20832 v20963 v25649 v26126 v25803 v26674 v26285 v27074 v305\
    41 v31041"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17950/m4774 v18380/m4777 v18502/m4783 v186\
    02/m4786 v18502/m4788 v18602/m4790 v20382/m4792 v20411/m4797 v25677/m4802 v26037/m4806 v25884/\
    m4809 v26794/m4811 v25884/m4813 v26794/m4816 v30465/m4818 v30949/m4823;v05272/m4767 v05915/m47\
    68 v08355/m4771 v08926/m4773;v17944/m4775 v18376/m4778 v18498/m4783 v18598/m4786 v18472/m4788 \
    v18563/m4790 v20368/m4794 v20397/m4799 v25670/m4803 v26029/m4807 v25876/m4809 v26785/m4811 v25\
    867/m4813 v26775/m4816 v30458/m4820 v30941/m4825;v05300/m4767 v05944/m4768 v08409/m4771 v08993\
    /m4773;v17952/m4775 v18382/m4778 v18504/m4783 v18604/m4786 v18480/m4788 v18580/m4790 v20374/m4\
    794 v20403/m4799 v25679/m4803 v26041/m4807 v25891/m4809 v26802/m4811 v25887/m4813 v26798/m481\
    6 v30468/m4820 v30953/m4825;v17953/m4775 v18383/m4778 v18505/m4783 v18605/m4786 v18493/m4788 v\
    18593/m4790 v20380/m4795 v20409/m4800 v25680/m4803 v26040/m4807 v25889/m4809 v26800/m4811 v258\
    88/m4813 v26799/m4816 v30467/m4821 v30952/m4826;v18093/m4776 v18478/m4782 v18848/m4784 v18913/\
    m4787 v19109/m4789 v19617/m4791 v20832/m4796 v20963/m4801 v25649/m4804 v26126/m4808 v25803/m48\
    10 v26674/m4812 v26285/m4814 v27074/m4817 v30541/m4822 v31041/m4827"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows048From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01547 v02302;v05230 v05892 v08348 v08919;\
    v01607 v02354;v05321 v05932 v08383 v08961;v05328 v05938 v08390 v08968;v05590 v06679 v08401 v09\
    195"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01547/m257 v02302/m289;v05230/m4353 v0589\
    2/m4369 v08348/m4384 v08919/m4395;v01607/m257 v02354/m287;v05321/m4353 v05932/m4370 v08383/m43\
    83 v08961/m4394;v05328/m4353 v05938/m4369 v08390/m4383 v08968/m4394;v05590/m4356 v06679/m4373 \
    v08401/m4386 v09195/m4397"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17943 v18375 v18471 v18562 v18471 v1856\
    2 v20365 v20394 v25669 v26028 v25866 v26774 v25866 v26774 v30457 v30940;v05258 v05903 v08382 v\
    08960;v17948 v18378 v18474 v18565 v18479 v18579 v20366 v20395 v25676 v26035 v25874 v26783 v258\
    79 v26789 v30463 v30947;v17949 v18379 v18475 v18566 v18492 v18592 v20367 v20396 v25674 v26034 \
    v25872 v26781 v25880 v26790 v30462 v30946;v18086 v18470 v18844 v18891 v19101 v19608 v20825 v20\
    955 v25649 v26109 v25795 v26655 v26285 v27055 v30522 v31020"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17943/m4774 v18375/m4777 v18471/m4783 v1\
    8562/m4786 v18471/m4788 v18562/m4790 v20365/m4792 v20394/m4797 v25669/m4802 v26028/m4806 v2586\
    6/m4809 v26774/m4811 v25866/m4813 v26774/m4816 v30457/m4818 v30940/m4823;v05258/m4767 v05903/m\
    4768 v08382/m4770 v08960/m4772;v17948/m4774 v18378/m4777 v18474/m4783 v18565/m4786 v18479/m478\
    8 v18579/m4790 v20366/m4792 v20395/m4797 v25676/m4802 v26035/m4806 v25874/m4809 v26783/m4811 v\
    25879/m4813 v26789/m4816 v30463/m4818 v30947/m4823;v17949/m4774 v18379/m4777 v18475/m4783 v185\
    66/m4786 v18492/m4788 v18592/m4790 v20367/m4793 v20396/m4798 v25674/m4802 v26034/m4806 v25872/\
    m4809 v26781/m4811 v25880/m4813 v26790/m4816 v30462/m4819 v30946/m4824;v18086/m4776 v18470/m47\
    82 v18844/m4784 v18891/m4787 v19101/m4789 v19608/m4791 v20825/m4796 v20955/m4801 v25649/m4805 \
    v26109/m4808 v25795/m4810 v26655/m4812 v26285/m4815 v27055/m4817 v30522/m4822 v31020/m4827"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows048From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01684 v02410;v05384 v05944 v08456 v0906\
    6;v05398 v05961 v08463 v09073;v05632 v06763 v08427 v09289"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01684/m257 v02410/m285;v05384/m4353 v05\
    944/m4370 v08456/m4384 v09066/m4395;v05398/m4353 v05961/m4370 v08463/m4383 v09073/m4394;v05632\
    /m4356 v06763/m4372 v08427/m4386 v09289/m4397"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17959 v18382 v18482 v18582 v18482 v185\
    82 v20372 v20401 v25690 v26058 v25909 v26828 v25909 v26828 v30482 v30972;v17960 v18383 v18483 \
    v18583 v18495 v18595 v20373 v20402 v25688 v26055 v25907 v26826 v25913 v26832 v30479 v30969;v18\
    105 v18493 v18851 v18904 v19126 v19637 v20840 v20973 v25657 v26136 v25814 v26685 v26302 v2708\
    8 v30552 v31054"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17959/m4774 v18382/m4781 v18482/m\
      4783 v18582/m4786 v18482/m4788 v18582/m4790 v20372/m4792 v20401/m4797 v25690/m4802 v2605\
      8/m4806 v25909/m4809 v26828/m4811 v25909/m4813 v26828/m4816 v30482/m4818 v30972/m4823;v1\
      7960/m4774 v18383/m4780 v18483/m4783 v18583/m4786 v18495/m4788 v18595/m4790 v20373/m479\
      3 v20402/m4798 v25688/m4802 v26055/m4807 v25907/m4809 v26826/m4811 v25913/m4813 v26832/m\
      4816 v30479/m4821 v30969/m4826;v18105/m4776 v18493/m4782 v18851/m4785 v18904/m4787 v1912\
      6/m4789 v19637/m4791 v20840/m4796 v20973/m4801 v25657/m4805 v26136/m4808 v25814/m4810 v2\
      6685/m4812 v26302/m4815 v27088/m4817 v30552/m4822 v31054/m4827"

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

end EN.Certificate.ReplayGluingRows.Block024.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows056From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17962 v18385 v18496 v18596 v18496 v18\
    596 v20379 v20408 v25692 v26054 v25911 v26830 v25911 v26830 v30478 v30968;v18106 v18494 v1885\
    5 v18909 v19127 v19638 v20841 v20974 v25658 v26135 v25815 v26686 v26300 v27087 v30551 v31053"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17962/0631524/0352641 v18385/2431506/\
    5302146 v18496/1530624/3052614 v18596/1530624/3052614 v18496/1532406/5032416 v18596/1532406/50\
    32416 v20379/2430516/3502146 v20408/2430516/3502146 v25692/0641532/0365241 v26054/0651423/0356\
    421 v25911/0641532/0365241 v26830/0641532/0365241 v25911/0643215/0543261 v26830/0643215/054326\
    1 v30478/0651324/0354621 v30968/0651324/0354621;v18106/0631524/0352641 v18494/0631524/0352641 \
    v18855/0631524/0352641 v18909/1530624/3052614 v19127/0632415/0532461 v19638/0632415/0532461 v2\
    0841/0631524/0352641 v20974/0631524/0352641 v25658/0632541/0632541 v26135/0651423/0356421 v258\
    15/0632541/0632541 v26686/0641532/0365241 v26300/0634125/0452361 v27087/0652314/0534621 v30551\
    /0651423/0356421 v31053/0651423/0356421"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 056 from column 000. -/
def Row056From000Test (j : Fin 58) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 56) (Row056From000Column j)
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
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18289 v18723 v19212 v19742 v19212 v1\
    9742 v20887 v21032 v25655 v26298 v26133 v27082 v26133 v27082 v30644 v31165"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18289/0631524/0352641 v18723/0631524\
    /0352641 v19212/0631524/0352641 v19742/0631524/0352641 v19212/0632415/0532461 v19742/0632415/0\
    532461 v20887/0631425/0352461 v21032/0631425/0352461 v25655/0615243/0246531 v26298/0651423/035\
    6421 v26133/0632541/0632541 v27082/0641532/0365241 v26133/0634125/0452361 v27082/0643215/05432\
    61 v30644/0651324/0354621 v31165/0651324/0354621"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 057 from column 000. -/
def Row057From000Test (j : Fin 58) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 57) (Row057From000Column j)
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
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows056From000
end
end
end
