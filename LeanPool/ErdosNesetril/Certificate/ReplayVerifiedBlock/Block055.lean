/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P020
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P022
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block055Matrix

/-! Check gluing witnesses and assemble the verified table for block 055. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock055.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows024From000

open EN.Certificate.ReplayGluingRows.Block055



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v19941 v23785 v27936 v33396 v27936 v33396 v41136 v41920 v23777 v44806 \
    v33375 v45131 v33375 v45131 v41915 v46381;v20480 v23968 v29995 v34044 v29361 v33948 v41204 v41\
    947 v32856 v44899 v41221 v45425 v39440 v45302 v46383 v46446;v20481 v23961 v30004 v34033 v2936\
    2 v33938 v41193 v41931 v32861 v44898 v41222 v45418 v39444 v45301 v46371 v46407;v20483 v23975 v\
    30011 v34054 v29364 v33957 v41214 v41938 v32860 v44900 v41220 v45414 v39445 v45303 v46376 v464\
    34;v20484 v23976 v30018 v34093 v29365 v33958 v41250 v41963 v32857 v44902 v41227 v45453 v39441 \
    v45306 v46384 v46425;v20465 v23958 v30009 v34078 v29348 v33934 v41231 v41956 v32854 v44894 v41\
    210 v45445 v39437 v45297 v46373 v46419;v20479 v23973 v30001 v34084 v29360 v33955 v41244 v4197\
    0 v32853 v44896 v41189 v45434 v39438 v45299 v46366 v46449;v17544 v25440 v25440 v35204 v20473 v\
    29370 v32872 v39470 v20473 v32872 v29370 v39470 v21284 v34060 v34060 v40630;v17545 v25432 v254\
    41 v35205 v20466 v29351 v32865 v39451 v20480 v32856 v29378 v39461 v21278 v34030 v34051 v40629;\
    v17543 v25430 v25439 v35203 v20487 v29386 v32882 v39482 v20488 v32881 v29388 v39483 v21290 v34\
    072 v34074 v40633"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v19941/m8707 v23785/m8717 v27936/m8729 v33396/m8737 v27936/m8743 v3339\
    6/m8751 v41136/m8759 v41920/m8767 v23777/m8774 v44806/m8785 v33375/m8795 v45131/m8802 v33375/m\
    8810 v45131/m8817 v41915/m8824 v46381/m8835;v20480/m8708 v23968/m8718 v29995/m8730 v34044/m873\
    8 v29361/m8744 v33948/m8752 v41204/m8760 v41947/m8768 v32856/m8775 v44899/m8786 v41221/m8796 v\
    45425/m8803 v39440/m8811 v45302/m8818 v46383/m8826 v46446/m8836;v20481/m8708 v23961/m8718 v300\
    04/m8730 v34033/m8738 v29362/m8744 v33938/m8752 v41193/m8760 v41931/m8768 v32861/m8775 v44898/\
    m8786 v41222/m8796 v45418/m8804 v39444/m8811 v45301/m8818 v46371/m8825 v46407/m8836;v20483/m87\
    08 v23975/m8719 v30011/m8730 v34054/m8738 v29364/m8744 v33957/m8753 v41214/m8760 v41938/m8768 \
    v32860/m8775 v44900/m8786 v41220/m8796 v45414/m8803 v39445/m8811 v45303/m8818 v46376/m8827 v46\
    434/m8836;v20484/m8708 v23976/m8719 v30018/m8731 v34093/m8738 v29365/m8744 v33958/m8753 v41250\
    /m8760 v41963/m8768 v32857/m8775 v44902/m8786 v41227/m8796 v45453/m8803 v39441/m8811 v45306/m8\
    818 v46384/m8826 v46425/m8836;v20465/m8708 v23958/m8719 v30009/m8731 v34078/m8738 v29348/m874\
    4 v33934/m8753 v41231/m8760 v41956/m8768 v32854/m8775 v44894/m8786 v41210/m8796 v45445/m8803 v\
    39437/m8811 v45297/m8818 v46373/m8826 v46419/m8836;v20479/m8708 v23973/m8719 v30001/m8731 v340\
    84/m8738 v29360/m8744 v33955/m8753 v41244/m8760 v41970/m8768 v32853/m8775 v44896/m8786 v41189/\
    m8796 v45434/m8803 v39438/m8811 v45299/m8818 v46366/m8826 v46449/m8836;v17544/m8712 v25440/m87\
    23 v25440/m8733 v35204/m8740 v20473/m8746 v29370/m8755 v32872/m8763 v39470/m8771 v20473/m8779 \
    v32872/m8790 v29370/m8798 v39470/m8806 v21284/m8813 v34060/m8820 v34060/m8830 v40630/m8843;v17\
    545/m8713 v25432/m8725 v25441/m8733 v35205/m8740 v20466/m8746 v29351/m8755 v32865/m8763 v39451\
    /m8771 v20480/m8780 v32856/m8791 v29378/m8798 v39461/m8806 v21278/m8813 v34030/m8820 v34051/m8\
    830 v40629/m8843;v17543/m8713 v25430/m8724 v25439/m8733 v35203/m8740 v20487/m8746 v29386/m875\
    5 v32882/m8763 v39482/m8771 v20488/m8780 v32881/m8791 v29388/m8798 v39483/m8806 v21290/m8813 v\
    34072/m8820 v34074/m8830 v40633/m8843"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v20690 v24026 v30079 v34220 v30079 v34220 v41368 v42001 v35498 v4498\
    6 v41650 v45506 v41650 v45506 v46420 v46594;v20691 v24018 v30080 v34209 v30068 v34197 v41357 v\
    41979 v35500 v44978 v41652 v45473 v41651 v45460 v46398 v46578;v20692 v24027 v30081 v34221 v300\
    82 v34222 v41369 v41991 v35499 v44968 v41638 v45485 v41653 v45496 v46410 v46585;v20695 v24031 \
    v30089 v34230 v30087 v34228 v41372 v42005 v35503 v44991 v41661 v45512 v41660 v45510 v46423 v46\
    595;v20693 v24028 v30084 v34224 v30083 v34223 v41370 v42003 v35502 v44988 v41656 v45511 v4165\
    5 v45508 v46421 v46588;v20694 v24029 v30085 v34225 v30086 v34226 v41371 v42006 v35501 v44987 v\
    41654 v45513 v41657 v45514 v46424 v46596;v20486 v29385 v29385 v35953 v29988 v37624 v41198 v421\
    95 v29988 v41198 v37624 v42195 v36251 v42478 v42478 v43189;v20488 v29387 v29388 v35954 v29990 \
    v37615 v41199 v42188 v29991 v41200 v37625 v42196 v36253 v42468 v42479 v43186;v20480 v29361 v29\
    378 v35932 v29994 v37607 v41203 v42198 v29995 v41204 v37627 v42199 v36256 v42483 v42484 v43190"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v20690/m8709 v24026/m8720 v30079/m8732 v34220/m8739 v30079/m8745 v342\
    20/m8754 v41368/m8762 v42001/m8770 v35498/m8776 v44986/m8787 v41650/m8797 v45506/m8805 v41650/\
    m8812 v45506/m8819 v46420/m8829 v46594/m8838;v20691/m8711 v24018/m8722 v30080/m8732 v34209/m87\
    39 v30068/m8745 v34197/m8754 v41357/m8762 v41979/m8770 v35500/m8778 v44978/m8789 v41652/m8797 \
    v45473/m8805 v41651/m8812 v45460/m8819 v46398/m8829 v46578/m8838;v20692/m8710 v24027/m8721 v30\
    081/m8732 v34221/m8739 v30082/m8745 v34222/m8754 v41369/m8762 v41991/m8770 v35499/m8777 v44968\
    /m8788 v41638/m8797 v45485/m8805 v41653/m8812 v45496/m8819 v46410/m8829 v46585/m8838;v20695/m8\
    711 v24031/m8722 v30089/m8732 v34230/m8739 v30087/m8745 v34228/m8754 v41372/m8762 v42005/m877\
    0 v35503/m8778 v44991/m8789 v41661/m8797 v45512/m8805 v41660/m8812 v45510/m8819 v46423/m8829 v\
    46595/m8840;v20693/m8711 v24028/m8722 v30084/m8732 v34224/m8739 v30083/m8745 v34223/m8754 v413\
    70/m8762 v42003/m8770 v35502/m8778 v44988/m8789 v41656/m8797 v45511/m8805 v41655/m8812 v45508/\
    m8819 v46421/m8829 v46588/m8840;v20694/m8710 v24029/m8721 v30085/m8732 v34225/m8739 v30086/m87\
    45 v34226/m8754 v41371/m8762 v42006/m8770 v35501/m8777 v44987/m8788 v41654/m8797 v45513/m8805 \
    v41657/m8812 v45514/m8819 v46424/m8829 v46596/m8838;v20486/m8714 v29385/m8726 v29385/m8734 v35\
    953/m8741 v29988/m8748 v37624/m8757 v41198/m8764 v42195/m8772 v29988/m8782 v41198/m8792 v37624\
    /m8800 v42195/m8807 v36251/m8814 v42478/m8821 v42478/m8831 v43189/m8844;v20488/m8714 v29387/m8\
    726 v29388/m8734 v35954/m8741 v29990/m8748 v37615/m8757 v41199/m8764 v42188/m8772 v29991/m878\
    2 v41200/m8792 v37625/m8800 v42196/m8807 v36253/m8814 v42468/m8821 v42479/m8831 v43186/m8844;v\
    20480/m8714 v29361/m8726 v29378/m8734 v35932/m8741 v29994/m8748 v37607/m8756 v41203/m8764 v421\
    98/m8772 v29995/m8782 v41204/m8792 v37627/m8800 v42199/m8807 v36256/m8814 v42483/m8821 v42484/\
    m8831 v43190/m8844"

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

end EN.Certificate.ReplayGluingRows.Block055.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows024From000

open EN.Certificate.ReplayGluingRows.Block055



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v20697 v24017 v30069 v34196 v30069 v34196 v41356 v41976 v35514 v4497\
    7 v41663 v45457 v41663 v45457 v46395 v46575;v20698 v24019 v30070 v34198 v30092 v34211 v41359 v\
    41978 v35507 v44967 v41639 v45458 v41674 v45472 v46397 v46577;v20703 v24025 v30078 v34207 v300\
    97 v34217 v41366 v41986 v35519 v44985 v41672 v45466 v41681 v45477 v46404 v46580;v20700 v24021 \
    v30073 v34201 v30093 v34212 v41361 v41984 v35517 v44981 v41667 v45465 v41676 v45475 v46402 v46\
    579;v20701 v24022 v30074 v34202 v30096 v34215 v41363 v41988 v35515 v44979 v41665 v45467 v4167\
    8 v45481 v46406 v46582;v20489 v29389 v29389 v35944 v29998 v37629 v41205 v42171 v29998 v41205 v\
    37629 v42171 v36259 v42486 v42486 v43164;v20497 v29400 v29404 v35945 v30014 v37621 v41215 v421\
    70 v30019 v41224 v37635 v42172 v36266 v42477 v42493 v43163;v20484 v29365 v29382 v35929 v30006 \
    v37612 v41245 v42174 v30018 v41250 v37636 v42175 v36280 v42500 v42502 v43165"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v20697/m8709 v24017/m8720 v30069/m8732 v34196/m8739 v30069/m8745 v34\
    196/m8754 v41356/m8762 v41976/m8770 v35514/m8776 v44977/m8787 v41663/m8797 v45457/m8805 v41663\
    /m8812 v45457/m8819 v46395/m8829 v46575/m8838;v20698/m8710 v24019/m8721 v30070/m8732 v34198/m8\
    739 v30092/m8745 v34211/m8754 v41359/m8761 v41978/m8769 v35507/m8777 v44967/m8788 v41639/m879\
    7 v45458/m8805 v41674/m8812 v45472/m8819 v46397/m8828 v46577/m8837;v20703/m8709 v24025/m8720 v\
    30078/m8732 v34207/m8739 v30097/m8745 v34217/m8754 v41366/m8761 v41986/m8769 v35519/m8776 v449\
    85/m8787 v41672/m8797 v45466/m8805 v41681/m8812 v45477/m8819 v46404/m8828 v46580/m8837;v20700/\
    m8709 v24021/m8720 v30073/m8732 v34201/m8739 v30093/m8745 v34212/m8754 v41361/m8761 v41984/m87\
    69 v35517/m8776 v44981/m8787 v41667/m8797 v45465/m8805 v41676/m8812 v45475/m8819 v46402/m8828 \
    v46579/m8837;v20701/m8710 v24022/m8721 v30074/m8732 v34202/m8739 v30096/m8745 v34215/m8754 v41\
    363/m8761 v41988/m8769 v35515/m8777 v44979/m8788 v41665/m8797 v45467/m8805 v41678/m8812 v45481\
    /m8819 v46406/m8828 v46582/m8837;v20489/m8714 v29389/m8726 v29389/m8734 v35944/m8741 v29998/m8\
    748 v37629/m8757 v41205/m8764 v42171/m8772 v29998/m8782 v41205/m8792 v37629/m8800 v42171/m880\
    7 v36259/m8814 v42486/m8821 v42486/m8831 v43164/m8844;v20497/m8714 v29400/m8726 v29404/m8734 v\
    35945/m8741 v30014/m8748 v37621/m8757 v41215/m8764 v42170/m8772 v30019/m8782 v41224/m8792 v376\
    35/m8800 v42172/m8807 v36266/m8815 v42477/m8821 v42493/m8831 v43163/m8844;v20484/m8714 v29365/\
    m8726 v29382/m8734 v35929/m8741 v30006/m8747 v37612/m8756 v41245/m8764 v42174/m8772 v30018/m87\
    81 v41250/m8792 v37636/m8799 v42175/m8807 v36280/m8814 v42500/m8821 v42502/m8831 v43165/m8844"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v20705 v24033 v30101 v34232 v30101 v34232 v41375 v41990 v35506 v449\
    69 v41641 v45484 v41641 v45484 v46409 v46584;v20709 v24038 v30116 v34249 v30106 v34238 v41382 \
    v41998 v35511 v44975 v41691 v45502 v41648 v45489 v46416 v46590;v20706 v24034 v30111 v34243 v30\
    102 v34233 v41377 v41996 v35510 v44971 v41686 v45501 v41643 v45487 v46414 v46587;v20708 v2403\
    6 v30112 v34244 v30105 v34236 v41379 v42000 v35509 v44972 v41684 v45503 v41645 v45493 v46418 v\
    46592;v20490 v29390 v29390 v35955 v29996 v37631 v41207 v42201 v29996 v41207 v37631 v42201 v362\
    57 v42480 v42480 v43182;v20498 v29401 v29405 v35958 v30012 v37623 v41217 v42194 v30017 v41226 \
    v37637 v42207 v36263 v42471 v42488 v43181;v20485 v29366 v29383 v35935 v30005 v37613 v41247 v42\
    216 v30017 v41252 v37637 v42219 v36274 v42492 v42493 v43183"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v20705/m8709 v24033/m8720 v30101/m8732 v34232/m8739 v30101/m8745 v3\
    4232/m8754 v41375/m8762 v41990/m8770 v35506/m8776 v44969/m8787 v41641/m8797 v45484/m8805 v4164\
    1/m8812 v45484/m8819 v46409/m8829 v46584/m8838;v20709/m8711 v24038/m8722 v30116/m8732 v34249/m\
    8739 v30106/m8745 v34238/m8754 v41382/m8761 v41998/m8769 v35511/m8778 v44975/m8789 v41691/m879\
    7 v45502/m8805 v41648/m8812 v45489/m8819 v46416/m8828 v46590/m8837;v20706/m8711 v24034/m8722 v\
    30111/m8732 v34243/m8739 v30102/m8745 v34233/m8754 v41377/m8761 v41996/m8769 v35510/m8778 v449\
    71/m8789 v41686/m8797 v45501/m8805 v41643/m8812 v45487/m8819 v46414/m8828 v46587/m8840;v20708/\
    m8709 v24036/m8720 v30112/m8732 v34244/m8739 v30105/m8745 v34236/m8754 v41379/m8761 v42000/m87\
    69 v35509/m8776 v44972/m8787 v41684/m8797 v45503/m8805 v41645/m8812 v45493/m8819 v46418/m8828 \
    v46592/m8837;v20490/m8714 v29390/m8726 v29390/m8734 v35955/m8741 v29996/m8748 v37631/m8757 v41\
    207/m8764 v42201/m8772 v29996/m8782 v41207/m8792 v37631/m8800 v42201/m8807 v36257/m8814 v42480\
    /m8821 v42480/m8831 v43182/m8844;v20498/m8714 v29401/m8726 v29405/m8734 v35958/m8741 v30012/m8\
    748 v37623/m8757 v41217/m8764 v42194/m8772 v30017/m8782 v41226/m8792 v37637/m8800 v42207/m880\
    7 v36263/m8815 v42471/m8821 v42488/m8831 v43181/m8844;v20485/m8714 v29366/m8726 v29383/m8734 v\
    35935/m8741 v30005/m8747 v37613/m8756 v41247/m8764 v42216/m8772 v30017/m8781 v41252/m8792 v376\
    37/m8799 v42219/m8807 v36274/m8815 v42492/m8822 v42493/m8832 v43183/m8844"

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

end EN.Certificate.ReplayGluingRows.Block055.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows024From000

open EN.Certificate.ReplayGluingRows.Block055



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v20719 v24052 v30141 v34282 v30141 v34282 v41400 v42027 v35532 v45\
    010 v41726 v45542 v41726 v45542 v46443 v46595;v20714 v24044 v30127 v34262 v30123 v34257 v4139\
    0 v42017 v35529 v45003 v41711 v45541 v41706 v45529 v46431 v46590;v20717 v24048 v30132 v34268 v\
    30138 v34275 v41396 v42029 v35524 v44997 v41698 v45543 v41717 v45553 v46445 v46597;v20487 v293\
    86 v29386 v35939 v29989 v37604 v41187 v42138 v29989 v41187 v37604 v42138 v36252 v42456 v42456 \
    v43136;v20492 v29393 v29394 v35940 v30000 v37603 v41188 v42137 v30001 v41189 v37605 v42139 v36\
    253 v42455 v42457 v43135;v20481 v29362 v29379 v35928 v30003 v37608 v41192 v42141 v30004 v4119\
    3 v37609 v42142 v36258 v42463 v42464 v43137"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v20719/m8709 v24052/m8720 v30141/m8732 v34282/m8739 v30141/m8745 v\
    34282/m8754 v41400/m8762 v42027/m8770 v35532/m8776 v45010/m8787 v41726/m8797 v45542/m8805 v417\
    26/m8812 v45542/m8819 v46443/m8829 v46595/m8842;v20714/m8711 v24044/m8722 v30127/m8732 v34262/\
    m8739 v30123/m8745 v34257/m8754 v41390/m8762 v42017/m8770 v35529/m8778 v45003/m8789 v41711/m87\
    97 v45541/m8805 v41706/m8812 v45529/m8819 v46431/m8829 v46590/m8840;v20717/m8710 v24048/m8721 \
    v30132/m8732 v34268/m8739 v30138/m8745 v34275/m8754 v41396/m8762 v42029/m8769 v35524/m8777 v44\
    997/m8788 v41698/m8797 v45543/m8805 v41717/m8812 v45553/m8819 v46445/m8828 v46597/m8841;v20487\
    /m8714 v29386/m8726 v29386/m8734 v35939/m8741 v29989/m8748 v37604/m8757 v41187/m8764 v42138/m8\
    772 v29989/m8782 v41187/m8792 v37604/m8800 v42138/m8807 v36252/m8815 v42456/m8821 v42456/m883\
    1 v43136/m8844;v20492/m8714 v29393/m8726 v29394/m8734 v35940/m8741 v30000/m8748 v37603/m8757 v\
    41188/m8764 v42137/m8772 v30001/m8782 v41189/m8792 v37605/m8800 v42139/m8807 v36253/m8815 v424\
    55/m8821 v42457/m8831 v43135/m8844;v20481/m8714 v29362/m8726 v29379/m8734 v35928/m8741 v30003/\
    m8748 v37608/m8757 v41192/m8764 v42141/m8772 v30004/m8782 v41193/m8792 v37609/m8800 v42142/m88\
    07 v36258/m8815 v42463/m8821 v42464/m8831 v43137/m8844"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20711 v24040 v30118 v34251 v30118 v34251 v41385 v42015 v35527 v4\
    4999 v41701 v45528 v41701 v45528 v46429 v46589;v20712 v24041 v30119 v34252 v30126 v34260 v4138\
    7 v42019 v35523 v44993 v41693 v45530 v41708 v45549 v46433 v46593;v20466 v29351 v29351 v35915 v\
    29993 v37618 v41201 v42150 v29993 v41201 v37618 v42150 v36255 v42482 v42482 v43145;v20468 v293\
    53 v29354 v35916 v30010 v37617 v41211 v42149 v30011 v41220 v37619 v42151 v36263 v42473 v42489 \
    v43144;v20465 v29348 v29350 v35911 v30000 v37603 v41230 v42153 v30009 v41231 v37616 v42154 v36\
    272 v42495 v42496 v43146"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20711/m8709 v24040/m8720 v30118/m8732 v34251/m8739 v30118/m8745 \
    v34251/m8754 v41385/m8762 v42015/m8770 v35527/m8776 v44999/m8787 v41701/m8797 v45528/m8805 v41\
    701/m8812 v45528/m8819 v46429/m8829 v46589/m8840;v20712/m8710 v24041/m8721 v30119/m8732 v34252\
    /m8739 v30126/m8745 v34260/m8754 v41387/m8761 v42019/m8769 v35523/m8777 v44993/m8788 v41693/m8\
    797 v45530/m8805 v41708/m8812 v45549/m8819 v46433/m8828 v46593/m8839;v20466/m8714 v29351/m872\
    6 v29351/m8734 v35915/m8741 v29993/m8748 v37618/m8756 v41201/m8764 v42150/m8772 v29993/m8782 v\
    41201/m8792 v37618/m8799 v42150/m8807 v36255/m8814 v42482/m8821 v42482/m8831 v43145/m8844;v204\
    68/m8714 v29353/m8726 v29354/m8734 v35916/m8741 v30010/m8748 v37617/m8757 v41211/m8764 v42149/\
    m8772 v30011/m8781 v41220/m8792 v37619/m8799 v42151/m8807 v36263/m8814 v42473/m8821 v42489/m88\
    31 v43144/m8844;v20465/m8714 v29348/m8726 v29350/m8734 v35911/m8741 v30000/m8747 v37603/m8756 \
    v41230/m8764 v42153/m8772 v30009/m8781 v41231/m8792 v37616/m8799 v42154/m8807 v36272/m8814 v42\
    495/m8821 v42496/m8831 v43146/m8844"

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

end EN.Certificate.ReplayGluingRows.Block055.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows024From000

open EN.Certificate.ReplayGluingRows.Block055



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20716 v24046 v30131 v34266 v30131 v34266 v41393 v42031 v35522 v\
    44994 v41695 v45556 v41695 v45556 v46448 v46599;v20473 v29370 v29370 v35923 v29992 v37626 v412\
    02 v42197 v29992 v41202 v37626 v42197 v36254 v42461 v42461 v43170;v20475 v29372 v29373 v35924 \
    v29993 v37618 v41212 v42190 v29995 v41221 v37627 v42203 v36262 v42459 v42460 v43169;v20472 v29\
    359 v29369 v35919 v29989 v37604 v41237 v42209 v29991 v41238 v37625 v42210 v36269 v42465 v4246\
    6 v43171"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20716/m8709 v24046/m8720 v30131/m8732 v34266/m8739 v30131/m874\
    5 v34266/m8754 v41393/m8762 v42031/m8770 v35522/m8776 v44994/m8787 v41695/m8797 v45556/m8805 v\
    41695/m8812 v45556/m8819 v46448/m8829 v46599/m8838;v20473/m8714 v29370/m8726 v29370/m8734 v359\
    23/m8741 v29992/m8748 v37626/m8757 v41202/m8764 v42197/m8772 v29992/m8781 v41202/m8792 v37626/\
    m8799 v42197/m8807 v36254/m8814 v42461/m8822 v42461/m8832 v43170/m8844;v20475/m8714 v29372/m87\
    26 v29373/m8734 v35924/m8741 v29993/m8747 v37618/m8757 v41212/m8764 v42190/m8772 v29995/m8781 \
    v41221/m8792 v37627/m8799 v42203/m8807 v36262/m8815 v42459/m8822 v42460/m8832 v43169/m8844;v20\
    472/m8714 v29359/m8726 v29369/m8734 v35919/m8741 v29989/m8747 v37604/m8756 v41237/m8764 v42209\
    /m8772 v29991/m8781 v41238/m8792 v37625/m8799 v42210/m8807 v36269/m8814 v42465/m8822 v42466/m8\
    832 v43171/m8844"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16113 v17406 v17406 v19826 v17406 v19826 v24421 v27218 v17406 \
    v24421 v19826 v27218 v19826 v27218 v27218 v36973;v16110 v17394 v17401 v19813 v17394 v19805 v24\
    415 v27200 v17401 v24415 v19821 v27210 v19813 v27200 v27210 v36967;v16114 v17407 v17408 v1982\
    8 v17407 v19827 v24422 v27219 v17408 v24422 v19829 v27220 v19828 v27219 v27220 v36974"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16113/m8715 v17406/m8727 v17406/m8735 v19826/m8742 v17406/m874\
    9 v19826/m8758 v24421/m8765 v27218/m8773 v17406/m8783 v24421/m8793 v19826/m8801 v27218/m8808 v\
    19826/m8816 v27218/m8823 v27218/m8833 v36973/m8845;v16110/m8716 v17394/m8728 v17401/m8736 v198\
    13/m8742 v17394/m8750 v19805/m8758 v24415/m8766 v27200/m8773 v17401/m8784 v24415/m8794 v19821/\
    m8801 v27210/m8809 v19813/m8816 v27200/m8823 v27210/m8834 v36967/m8846;v16114/m8716 v17407/m87\
    28 v17408/m8736 v19828/m8742 v17407/m8750 v19827/m8758 v24422/m8766 v27219/m8773 v17408/m8784 \
    v24422/m8794 v19829/m8801 v27220/m8809 v19828/m8816 v27219/m8823 v27220/m8834 v36974/m8846"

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

end EN.Certificate.ReplayGluingRows.Block055.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows032From000

open EN.Certificate.ReplayGluingRows.Block055



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16109 v17392 v17393 v19803 v17393 v19803 v24413 v27197 v1740\
    0 v24414 v19812 v27199 v19812 v27199 v27209 v36966;v16112 v17396 v17397 v19807 v17402 v19814 v\
    24417 v27202 v17404 v24418 v19817 v27204 v19823 v27212 v27214 v36970"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16109/m8847 v17392/m8727 v17393/m8736 v19803/m8742 v17393/m87\
    50 v19803/m8758 v24413/m8848 v27197/m8773 v17400/m8783 v24414/m8850 v19812/m8801 v27199/m8808 \
    v19812/m8816 v27199/m8823 v27209/m8833 v36966/m8845;v16112/m8847 v17396/m8727 v17397/m8736 v19\
    807/m8742 v17402/m8750 v19814/m8758 v24417/m8848 v27202/m8849 v17404/m8783 v24418/m8850 v19817\
    /m8801 v27204/m8808 v19823/m8816 v27212/m8851 v27214/m8833 v36970/m8845"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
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
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16116 v17411 v17412 v19832 v17412 v19832 v24425 v27224 v1741\
    5 v24426 v19837 v27226 v19837 v27226 v27231 v36978"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16116/m8847 v17411/m8727 v17412/m8736 v19832/m8742 v17412/m8\
    750 v19832/m8758 v24425/m8848 v27224/m8773 v17415/m8783 v24426/m8850 v19837/m8801 v27226/m880\
    8 v19837/m8816 v27226/m8823 v27231/m8833 v36978/m8845"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 34) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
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
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows032From000
end
end
end

/- EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Targets -/
section
/- EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows000From000


end EN.Certificate.ReplayGluingRows.Block055.Rows000From000
end

/- EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows008From000


end EN.Certificate.ReplayGluingRows.Block055.Rows008From000
end

/- EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows016From000


end EN.Certificate.ReplayGluingRows.Block055.Rows016From000
end
end

/- ENReplay.Batches.GluingBlock055.B0000 -/
section
/- ENReplay.Batches.GluingBlock055.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02526 v02696;v02539 v02751;v02717 v03\
    055;v02586 v02882;v02738 v03000;v02675 v02979;v05454 v08291 v09586 v10023;v02723 v03058;v0636\
    1 v08901 v12566 v12735;v02592 v02885;v06340 v08831 v12528 v12621;v02741 v03001;v06375 v08880 v\
    12573 v12717;v02678 v02982;v06235 v08705 v12559 v12689;v06312 v08796 v12578 v12742;v07564 v103\
    07 v12796 v13566;v07570 v10314 v12759 v13526;v07588 v10347 v12806 v13573;v07577 v10319 v12802 \
    v13538;v07581 v10333 v12766 v13592;v07749 v10579 v12929 v13769;v07717 v10432 v12843 v13642;v07\
    755 v10537 v12887 v13729;v07775 v10600 v12941 v13776;v07762 v10586 v12935 v13741;v07768 v1061\
    4 v12947 v13795;v07564 v10307 v10307 v11230;v07570 v10281 v10314 v11209;v07581 v10326 v10333 v\
    11236"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v01372/04123/02341 v02149/04312/03421;v01309/04132/02431 v02065/04321/04321;v01388/04132/0243\
    1 v02181/04321/04321;v02513/30124/12304 v02772/32401/34102;v02526/30124/12304 v02696/23410/430\
    12;v02539/12043/20143 v02751/23410/43012;v02717/04231/04231 v03055/14320/40321;v02586/04231/04\
    231 v02882/14320/40321;v02738/04231/04231 v03000/23410/43012;v02675/14320/40321 v02979/14320/4\
    0321;v05454/210345/210345 v08291/420135/231405 v09586/320145/231045 v10023/421035/321405;v0272\
    3/04231/04231 v03058/14320/40321;v06361/130425/204135 v08901/240315/240315 v12566/052314/04235\
    1 v12735/153204/403251;v02592/04231/04231 v02885/14320/40321;v06340/130425/204135 v08831/24031\
    5/240315 v12528/052314/042351 v12621/153204/403251;v02741/14320/40321 v03001/23410/43012;v0637\
    5/130425/204135 v08880/240315/240315 v12573/052314/042351 v12717/153204/403251;v02678/14320/40\
    321 v02982/14320/40321;v06235/130425/204135 v08705/240315/240315 v12559/153204/403251 v12689/1\
    53204/403251;v06312/130425/204135 v08796/240315/240315 v12578/052314/042351 v12742/153204/4032\
    51;v07564/031425/024135 v10307/041325/024315 v12796/052314/042351 v13566/053214/043251;v07570/\
    031524/024153 v10314/052314/042351 v12759/052413/042531 v13526/053214/043251;v07588/031425/024\
    135 v10347/041325/024315 v12806/052314/042351 v13573/154203/403521;v07577/120435/201435 v10319\
    /041325/024315 v12802/210354/210354 v13538/154203/403521;v07581/031524/024153 v10333/041325/02\
    4315 v12766/210453/210534 v13592/053214/043251;v07749/031425/024135 v10579/052314/042351 v1292\
    9/052314/042351 v13769/053214/043251;v07717/031425/024135 v10432/052314/042351 v12843/052314/0\
    42351 v13642/053214/043251;v07755/031524/024153 v10537/052314/042351 v12887/052413/042531 v137\
    29/053214/043251;v07775/031425/024135 v10600/052314/042351 v12941/052314/042351 v13776/154203/\
    403521;v07762/031425/024135 v10586/052314/042351 v12935/052314/042351 v13741/154203/403521;v07\
    768/031524/024153 v10614/052314/042351 v12947/052413/042531 v13795/053214/043251;v07564/301245\
    /123045 v10307/401235/123405 v10307/401253/123504 v11230/512034/312450;v07570/301245/123045 v1\
    0281/401235/123405 v10314/401253/123504 v11209/512034/312450;v07581/301245/123045 v10326/40123\
    5/123405 v10333/401253/123504 v11236/512034/312450"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true

theorem Row000From000Slice0 : ∀ j : Fin (indexSliceWidth 34 (0 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Slice1 : ∀ j : Fin (indexSliceWidth 34 (1 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Slice2 : ∀ j : Fin (indexSliceWidth 34 (2 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (2 : Fin ((34 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Tail : ∀ j : Fin 34, Row000From000Claim j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row000From000Slice0
  · exact Row000From000Slice1
  · exact Row000From000Slice2

theorem Row000From000Check : ∀ j : Fin 34, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 34) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02662;v02539 v02675;v02641 v03034;v025\
      65 v02861;v02675 v02958;v02662 v02958;v05459 v08284 v09553 v09925;v02647 v03037;v06368 v\
      08894 v12549 v12703;v02571 v02864;v06347 v08824 v12521 v12614;v02681 v02959;v06389 v0887\
      3 v12559 v12696;v02665 v02961;v06242 v08698 v12556 v12685;v06319 v08789 v12559 v12689;v0\
      7570 v10281 v12759 v13472;v07601 v10281 v12753 v13465;v07616 v10300 v12773 v13491;v0758\
      1 v10288 v12766 v13484;v07612 v10300 v12785 v13512;v07755 v10488 v12887 v13675;v07723 v1\
      0418 v12836 v13628;v07788 v10481 v12881 v13668;v07815 v10509 v12901 v13694;v07794 v1049\
      5 v12894 v13687;v07808 v10523 v12915 v13715;v07588 v10347 v10347 v11183;v07616 v10300 v1\
      0333 v11176;v07616 v10392 v10406 v11189"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v01293/04123/02341 v02049/04312/03421;v01351/04123/02341 v02128/04312/03421;v02526/03142/0241\
    3 v02696/32401/34102;v02539/32401/34102 v02662/32401/34102;v02539/04231/04231 v02675/32401/341\
    02;v02641/04231/04231 v03034/14320/40321;v02565/04231/04231 v02861/14320/40321;v02675/04231/04\
    231 v02958/23410/43012;v02662/04231/04231 v02958/14320/40321;v05459/120435/201435 v08284/42013\
    5/231405 v09553/421035/321405 v09925/421035/321405;v02647/04231/04231 v03037/14320/40321;v0636\
    8/130425/204135 v08894/240315/240315 v12549/052314/042351 v12703/341025/324015;v02571/04231/04\
    231 v02864/14320/40321;v06347/130425/204135 v08824/240315/240315 v12521/052314/042351 v12614/1\
    53204/403251;v02681/04231/04231 v02959/23410/43012;v06389/130425/204135 v08873/240315/240315 v\
    12559/052314/042351 v12696/341025/324015;v02665/14320/40321 v02961/14320/40321;v06242/130425/2\
    04135 v08698/240315/240315 v12556/052314/042351 v12685/153204/403251;v06319/130425/204135 v087\
    89/240315/240315 v12559/341025/324015 v12689/341025/324015;v07570/031425/024135 v10281/041325/\
    024315 v12759/052314/042351 v13472/053214/043251;v07601/031425/024135 v10281/052314/042351 v12\
    753/052314/042351 v13465/053214/043251;v07616/031425/024135 v10300/052314/042351 v12773/052314\
    /042351 v13491/053214/043251;v07581/120435/201435 v10288/052314/042351 v12766/052314/042351 v1\
    3484/053214/043251;v07612/120534/201453 v10300/041325/024315 v12785/210453/210534 v13512/05321\
    4/043251;v07755/031425/024135 v10488/052314/042351 v12887/052314/042351 v13675/053214/043251;v\
    07723/031425/024135 v10418/052314/042351 v12836/052314/042351 v13628/053214/043251;v07788/0314\
    25/024135 v10481/052314/042351 v12881/052314/042351 v13668/053214/043251;v07815/031425/024135 \
    v10509/052314/042351 v12901/052314/042351 v13694/053214/043251;v07794/031425/024135 v10495/052\
    314/042351 v12894/052314/042351 v13687/053214/043251;v07808/031425/024135 v10523/052314/04235\
    1 v12915/052314/042351 v13715/053214/043251;v07588/301245/123045 v10347/401235/123405 v10347/4\
    01253/123504 v11183/512034/312450;v07616/301245/123045 v10300/502134/132450 v10333/502143/1325\
    40 v11176/512034/312450;v07616/210345/210345 v10392/401235/123405 v10406/401253/123504 v11189/\
    512034/312450"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Slice0 : ∀ j : Fin (indexSliceWidth 33 (0 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Slice1 : ∀ j : Fin (indexSliceWidth 33 (1 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Slice2 : ∀ j : Fin (indexSliceWidth 33 (2 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Tail : ∀ j : Fin 33, Row001From000Claim (indexAfter (n := 34) 1 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row001From000Slice0
  · exact Row001From000Slice1
  · exact Row001From000Slice2

theorem Row001From000Check : ∀ j : Fin 34, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 34) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02539 v02675;v02526 v02738;v02751 v03076;v02607 v02903;v02751 v\
    02979;v02696 v03000;v05421 v08239 v09520 v09834;v02757 v03077;v06277 v08754 v12538 v12639;v026\
    10 v02906;v06270 v08726 v12535 v12628;v02754 v02980;v06291 v08740 v12538 v12632;v02699 v03003;\
    v06214 v08663 v12521 v12614;v06263 v08719 v12528 v12621;v07581 v10326 v12766 v13578;v07612 v10\
    340 v12785 v13545;v07616 v10392 v12773 v13585;v07570 v10359 v12759 v13552;v07601 v10380 v1275\
    3 v13611;v07768 v10607 v12947 v13781;v07736 v10460 v12861 v13649;v07808 v10565 v12915 v13748;v\
    07854 v10691 v12991 v13788;v07828 v10642 v12972 v13755;v07848 v10712 v13011 v13814;v07577 v103\
    19 v10319 v11102;v07581 v10288 v10319 v11095;v07570 v10359 v10366 v11108"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v01430/04123/02341 v02260/04312/03421;v02539/21034/21034 v02751/32401/34102;v02539/40213/132\
    40 v02675/23410/43012;v02526/21034/21034 v02738/32401/34102;v02751/04231/04231 v03076/14320/40\
    321;v02607/04231/04231 v02903/14320/40321;v02751/14320/40321 v02979/23410/43012;v02696/14320/4\
    0321 v03000/14320/40321;v05421/210345/210345 v08239/420135/231405 v09520/320145/231045 v09834/\
    421035/321405;v02757/04231/04231 v03077/23410/43012;v06277/130425/204135 v08754/240315/240315 \
    v12538/240135/230415 v12639/341025/324015;v02610/14320/40321 v02906/14320/40321;v06270/130425/\
    204135 v08726/240315/240315 v12535/052314/042351 v12628/153204/403251;v02754/14320/40321 v0298\
    0/23410/43012;v06291/130425/204135 v08740/240315/240315 v12538/341025/324015 v12632/341025/324\
    015;v02699/14320/40321 v03003/14320/40321;v06214/130425/204135 v08663/240315/240315 v12521/240\
    135/230415 v12614/341025/324015;v06263/130425/204135 v08719/240315/240315 v12528/240135/23041\
    5 v12621/341025/324015;v07581/031425/024135 v10326/041325/024315 v12766/210354/210354 v13578/0\
    53214/043251;v07612/120435/201435 v10340/052314/042351 v12785/210354/210354 v13545/053214/0432\
    51;v07616/120435/201435 v10392/041325/024315 v12773/210354/210354 v13585/154203/403521;v07570/\
    120435/201435 v10359/041325/024315 v12759/210354/210354 v13552/154203/403521;v07601/120435/201\
    435 v10380/041325/024315 v12753/210354/210354 v13611/053214/043251;v07768/031425/024135 v10607\
    /052314/042351 v12947/052314/042351 v13781/053214/043251;v07736/031425/024135 v10460/052314/04\
    2351 v12861/052314/042351 v13649/053214/043251;v07808/031524/024153 v10565/052314/042351 v1291\
    5/052413/042531 v13748/053214/043251;v07854/031425/024135 v10691/052314/042351 v12991/052314/0\
    42351 v13788/154203/403521;v07828/031425/024135 v10642/052314/042351 v12972/052314/042351 v137\
    55/154203/403521;v07848/031425/024135 v10712/052314/042351 v13011/052314/042351 v13814/053214/\
    043251;v07577/210345/210345 v10319/401235/123405 v10319/401253/123504 v11102/512034/312450;v07\
    581/210345/210345 v10288/502134/132450 v10319/502143/132540 v11095/512034/312450;v07570/210345\
    /210345 v10359/401235/123405 v10366/401253/123504 v11108/512034/312450"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Slice0 : ∀ j : Fin (indexSliceWidth 32 (0 : Fin ((32 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) j)) := by
  decide +kernel

theorem Row002From000Slice1 : ∀ j : Fin (indexSliceWidth 32 (1 : Fin ((32 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) j)) := by
  decide +kernel

theorem Row002From000Tail : ∀ j : Fin 32, Row002From000Claim (indexAfter (n := 34) 2 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row002From000Slice0
  · exact Row002From000Slice1

theorem Row002From000Check : ∀ j : Fin 34, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 34) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v01372 v02149;v01309 v02065;v01388 v02181;v02717 v03055;v02738 v03000;v02586 v02882;v02675 \
    v02979;v04251 v05870 v06312 v08796;v02723 v03058;v06361 v08901 v12566 v12735;v02741 v03001;v06\
    375 v08880 v12573 v12717;v02592 v02885;v06340 v08831 v12528 v12621;v02678 v02982;v06235 v0870\
    5 v12559 v12689;v06312 v08796 v12578 v12742;v07564 v12796 v10307 v13566;v07588 v12806 v10347 v\
    13573;v07570 v12759 v10314 v13526;v07581 v12766 v10333 v13592;v07577 v12802 v10319 v13538;v103\
    54 v13519 v14649 v14869;v10359 v13465 v14654 v14773;v10366 v13526 v14659 v14862;v10359 v13552 \
    v14654 v14819;v10288 v13484 v14670 v14851;v10319 v13538 v14666 v14876;v04349 v06741 v06741 v09\
    272;v04330 v06675 v06716 v09230;v04354 v06747 v06754 v09291"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v01372/40123/12340 v02149/40312/13420;v01309/40132/12430 v02065/40321/14320;v01388/40132/12\
    430 v02181/40321/14320;v02717/40231/14230 v03055/41320/41320;v02738/40231/14230 v03000/32410/4\
    3102;v02586/40231/14230 v02882/41320/41320;v02675/41320/41320 v02979/41320/41320;v04251/501234\
    /123450 v05870/501234/123450 v06312/501243/123540 v08796/502134/132450;v02723/40231/14230 v030\
    58/41320/41320;v06361/310425/214035 v08901/420315/241305 v12566/502314/142350 v12735/513204/41\
    3250;v02741/41320/41320 v03001/32410/43102;v06375/310425/214035 v08880/420315/241305 v12573/50\
    2314/142350 v12717/513204/413250;v02592/40231/14230 v02885/41320/41320;v06340/310425/214035 v0\
    8831/420315/241305 v12528/502314/142350 v12621/513204/413250;v02678/41320/41320 v02982/41320/4\
    1320;v06235/310425/214035 v08705/420315/241305 v12559/513204/413250 v12689/513204/413250;v0631\
    2/310425/214035 v08796/420315/241305 v12578/502314/142350 v12742/513204/413250;v07564/301452/1\
    25034 v12796/502341/152340 v10307/401352/125304 v13566/503241/153240;v07588/301452/125034 v128\
    06/502341/152340 v10347/401352/125304 v13573/503241/153240;v07570/301542/125043 v12759/502431/\
    152430 v10314/401352/125304 v13526/503241/153240;v07581/301542/125043 v12766/120435/201435 v10\
    333/401352/125304 v13592/503241/153240;v07577/301452/125034 v12802/120345/201345 v10319/401352\
    /125304 v13538/514230/513420;v10354/210534/210453 v13519/041325/024315 v14649/031245/023145 v1\
    4869/254013/340521;v10359/120435/201435 v13465/041325/024315 v14654/031245/023145 v14773/34510\
    2/435012;v10366/120435/201435 v13526/041325/024315 v14659/031245/023145 v14862/254013/340521;v\
    10359/210534/210453 v13552/041325/024315 v14654/301542/125043 v14819/345102/435012;v10288/2105\
    34/210453 v13484/130425/204135 v14670/031245/023145 v14851/345102/435012;v10319/210534/210453 \
    v13538/041325/024315 v14666/210453/210534 v14876/345102/435012;v04349/501234/123450 v06741/501\
    234/123450 v06741/501243/123540 v09272/502134/132450;v04330/501324/124350 v06675/501324/12435\
    0 v06716/501243/123540 v09230/502134/132450;v04354/501324/124350 v06747/501324/124350 v06754/5\
    01243/123540 v09291/502134/132450"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Slice0 : ∀ j : Fin (indexSliceWidth 31 (0 : Fin ((31 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) j)) := by
  decide +kernel

theorem Row003From000Slice1 : ∀ j : Fin (indexSliceWidth 31 (1 : Fin ((31 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) j)) := by
  decide +kernel

theorem Row003From000Tail : ∀ j : Fin 31, Row003From000Claim (indexAfter (n := 34) 3 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row003From000Slice0
  · exact Row003From000Slice1

theorem Row003From000Check : ∀ j : Fin 34, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 34) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01293 v02049;v01351 v02128;v02641 v03034;v02675 v02958;v02565 v02861;v02662 v02958;v\
      04238 v05850 v06235 v08705;v02647 v03037;v06368 v08894 v12549 v12703;v02681 v02959;v0638\
      9 v08873 v12559 v12696;v02571 v02864;v06347 v08824 v12521 v12614;v02665 v02961;v06242 v0\
      8698 v12556 v12685;v06319 v08789 v12559 v12689;v07570 v12759 v10281 v13472;v07616 v1277\
      3 v10300 v13491;v07601 v12753 v10281 v13465;v07612 v12785 v10300 v13512;v07581 v12766 v1\
      0288 v13484;v10366 v13559 v14659 v14844;v10392 v13512 v14670 v14745;v10406 v13592 v1468\
      1 v14837;v10380 v13611 v14659 v14794;v10300 v13512 v14681 v14833;v10333 v13592 v14670 v1\
      4851;v04330 v06675 v06675 v09191;v04324 v06662 v06668 v09184;v04342 v06689 v06696 v09210"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v01293/40123/12340 v02049/40312/13420;v01351/40123/12340 v02128/40312/13420;v02641/40231/1\
    4230 v03034/41320/41320;v02675/40231/14230 v02958/32410/43102;v02565/40231/14230 v02861/41320/\
    41320;v02662/40231/14230 v02958/41320/41320;v04238/501234/123450 v05850/501234/123450 v06235/5\
    01243/123540 v08705/502134/132450;v02647/40231/14230 v03037/41320/41320;v06368/310425/214035 v\
    08894/420315/241305 v12549/502314/142350 v12703/431025/324105;v02681/40231/14230 v02959/32410/\
    43102;v06389/310425/214035 v08873/420315/241305 v12559/502314/142350 v12696/431025/324105;v025\
    71/40231/14230 v02864/41320/41320;v06347/310425/214035 v08824/420315/241305 v12521/502314/1423\
    50 v12614/513204/413250;v02665/41320/41320 v02961/41320/41320;v06242/310425/214035 v08698/4203\
    15/241305 v12556/502314/142350 v12685/513204/413250;v06319/310425/214035 v08789/420315/241305 \
    v12559/431025/324105 v12689/431025/324105;v07570/301452/125034 v12759/502341/152340 v10281/401\
    352/125304 v13472/503241/153240;v07616/301452/125034 v12773/502341/152340 v10300/502341/15234\
    0 v13491/503241/153240;v07601/301452/125034 v12753/502341/152340 v10281/502341/152340 v13465/5\
    03241/153240;v07612/301452/125034 v12785/120435/201435 v10300/401352/125304 v13512/503241/1532\
    40;v07581/210453/210534 v12766/502341/152340 v10288/401352/125304 v13484/503241/153240;v10366/\
    210534/210453 v13559/041325/024315 v14659/301542/125043 v14844/254013/340521;v10392/120435/201\
    435 v13512/041325/024315 v14670/042135/032415 v14745/345102/435012;v10406/210534/210453 v13592\
    /041325/024315 v14681/042135/032415 v14837/254013/340521;v10380/210534/210453 v13611/130425/20\
    4135 v14659/402531/152403 v14794/345102/435012;v10300/210534/210453 v13512/130425/204135 v1468\
    1/210453/210534 v14833/345102/435012;v10333/210534/210453 v13592/130425/204135 v14670/210453/2\
    10534 v14851/254013/340521;v04330/501234/123450 v06675/501234/123450 v06675/501243/123540 v091\
    91/502134/132450;v04324/501234/123450 v06662/501234/123450 v06668/501243/123540 v09184/502134/\
    132450;v04342/501234/123450 v06689/501234/123450 v06696/501243/123540 v09210/502134/132450"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Slice0 : ∀ j : Fin (indexSliceWidth 30 (0 : Fin ((30 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) j)) := by
  decide +kernel

theorem Row004From000Slice1 : ∀ j : Fin (indexSliceWidth 30 (1 : Fin ((30 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) j)) := by
  decide +kernel

theorem Row004From000Tail : ∀ j : Fin 30, Row004From000Claim (indexAfter (n := 34) 4 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row004From000Slice0
  · exact Row004From000Slice1

theorem Row004From000Check : ∀ j : Fin 34, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 34) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v01430 v02260;v02751 v03076;v02751 v02979;v02607 v02903;v02696 v03000;v04222 v05834 v0634\
    0 v08831;v02757 v03077;v06277 v08754 v12538 v12639;v02754 v02980;v06291 v08740 v12538 v12632;v\
    02610 v02906;v06270 v08726 v12535 v12628;v02699 v03003;v06214 v08663 v12521 v12614;v06263 v087\
    19 v12528 v12621;v07581 v12766 v10326 v13578;v07616 v12773 v10392 v13585;v07612 v12785 v10340 \
    v13545;v07601 v12753 v10380 v13611;v07570 v12759 v10359 v13552;v10319 v13533 v14666 v14812;v10\
    326 v13484 v14666 v14752;v10333 v13538 v14670 v14805;v10340 v13545 v14675 v14801;v10281 v1346\
    5 v14659 v14794;v10314 v13526 v14654 v14819;v04354 v06747 v06747 v09278;v04342 v06689 v06722 v\
    09237;v04366 v06773 v06779 v09311"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v01430/40123/12340 v02260/40312/13420;v02751/40231/14230 v03076/41320/41320;v02751/41320/\
    41320 v02979/32410/43102;v02607/40231/14230 v02903/41320/41320;v02696/41320/41320 v03000/41320\
    /41320;v04222/410235/213405 v05834/410235/213405 v06340/501243/123540 v08831/502134/132450;v02\
    757/40231/14230 v03077/32410/43102;v06277/310425/214035 v08754/420315/241305 v12538/420135/231\
    405 v12639/431025/324105;v02754/41320/41320 v02980/32410/43102;v06291/310425/214035 v08740/420\
    315/241305 v12538/431025/324105 v12632/431025/324105;v02610/41320/41320 v02906/41320/41320;v06\
    270/310425/214035 v08726/420315/241305 v12535/502314/142350 v12628/513204/413250;v02699/41320/\
    41320 v03003/41320/41320;v06214/310425/214035 v08663/420315/241305 v12521/420135/231405 v12614\
    /431025/324105;v06263/310425/214035 v08719/420315/241305 v12528/420135/231405 v12621/431025/32\
    4105;v07581/301452/125034 v12766/120345/201345 v10326/401352/125304 v13578/503241/153240;v0761\
    6/210453/210534 v12773/120345/201345 v10392/401352/125304 v13585/514230/513420;v07612/301542/1\
    25043 v12785/120345/201345 v10340/502341/152340 v13545/503241/153240;v07601/210453/210534 v127\
    53/120345/201345 v10380/401352/125304 v13611/503241/153240;v07570/210453/210534 v12759/120345/\
    201345 v10359/401352/125304 v13552/514230/513420;v10319/120435/201435 v13533/130425/204135 v14\
    666/031245/023145 v14812/254013/340521;v10326/120435/201435 v13484/041325/024315 v14666/042135\
    /032415 v14752/345102/435012;v10333/120435/201435 v13538/130425/204135 v14670/120354/201354 v1\
    4805/254013/340521;v10340/120435/201435 v13545/130425/204135 v14675/120354/201354 v14801/34510\
    2/435012;v10281/120435/201435 v13465/130425/204135 v14659/120354/201354 v14794/254013/340521;v\
    10314/210534/210453 v13526/130425/204135 v14654/120354/201354 v14819/254013/340521;v04354/5012\
    34/123450 v06747/501234/123450 v06747/501243/123540 v09278/502134/132450;v04342/501324/124350 \
    v06689/501324/124350 v06722/501243/123540 v09237/502134/132450;v04366/501234/123450 v06773/501\
    234/123450 v06779/501243/123540 v09311/502134/132450"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Slice0 : ∀ j : Fin (indexSliceWidth 29 (0 : Fin ((29 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) j)) := by
  decide +kernel

theorem Row005From000Slice1 : ∀ j : Fin (indexSliceWidth 29 (1 : Fin ((29 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) j)) := by
  decide +kernel

theorem Row005From000Tail : ∀ j : Fin 29, Row005From000Claim (indexAfter (n := 34) 5 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row005From000Slice0
  · exact Row005From000Slice1

theorem Row005From000Check : ∀ j : Fin 34, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 34) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v03246 v03492;v06312 v08796 v09739 v10211;v032\
    63 v03509;v09142 v12132 v13024 v13383;v03198 v03444;v09147 v12125 v13017 v13376;v03198 v03444;\
    v09147 v12125 v13017 v13376;v03247 v03493;v09105 v12056 v12979 v13338;v09130 v12079 v12998 v13\
    357;v10354 v13519 v13519 v14634;v10366 v13526 v13559 v14639;v10366 v13559 v13526 v14639;v1031\
    9 v13533 v13538 v14644;v10319 v13538 v13533 v14644;v11076 v13895 v14780 v15102;v11082 v13839 v\
    14727 v15057;v11089 v13901 v14787 v15076;v11108 v13926 v14819 v15109;v11095 v13907 v14805 v150\
    88;v11102 v13914 v14812 v15114;v07749 v10579 v10579 v11455;v07755 v10488 v10537 v11434;v07768 \
    v10607 v10614 v11461"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v03262/23401/34012 v03508/23401/34012;v03197/23410/43012 v03443/23410/43012;v03197/32410\
    /43102 v03443/32410/43102;v03246/23410/43012 v03492/23410/43012;v06312/310245/213045 v08796/42\
    0135/231405 v09739/512034/312450 v10211/512034/312450;v03263/23401/34012 v03509/23401/34012;v0\
    9142/120345/201345 v12132/340125/234015 v13024/341025/324015 v13383/341025/324015;v03198/23410\
    /43012 v03444/23410/43012;v09147/120435/201435 v12125/340215/243015 v13017/341025/324015 v1337\
    6/341025/324015;v03198/32410/43102 v03444/32410/43102;v09147/210435/210435 v12125/430215/24310\
    5 v13017/431025/324105 v13376/431025/324105;v03247/23410/43012 v03493/23410/43012;v09105/12043\
    5/201435 v12056/340215/243015 v12979/341025/324015 v13338/341025/324015;v09130/120345/201345 v\
    12079/340125/234015 v12998/341025/324015 v13357/341025/324015;v10354/210354/210354 v13519/0412\
    35/023415 v13519/401253/123504 v14634/142035/302415;v10366/120345/201345 v13526/041235/023415 \
    v13559/401253/123504 v14639/142035/302415;v10366/210354/210354 v13559/041235/023415 v13526/401\
    253/123504 v14639/412053/312504;v10319/120345/201345 v13533/130245/203145 v13538/401253/12350\
    4 v14644/231045/320145;v10319/210354/210354 v13538/041235/023415 v13533/401253/123504 v14644/3\
    21054/321054;v11076/021345/021345 v13895/041235/023415 v14780/042135/032415 v15102/153024/3042\
    51;v11082/021435/021435 v13839/041325/024315 v14727/042135/032415 v15057/153024/304251;v11089/\
    021345/021345 v13901/041235/023415 v14787/042135/032415 v15076/153024/304251;v11108/021435/021\
    435 v13926/041325/024315 v14819/042135/032415 v15109/254013/340521;v11095/021435/021435 v13907\
    /041325/024315 v14805/042135/032415 v15088/254013/340521;v11102/021345/021345 v13914/041235/02\
    3415 v14812/042135/032415 v15114/153024/304251;v07749/301245/123045 v10579/502134/132450 v1057\
    9/502143/132540 v11455/512034/312450;v07755/301245/123045 v10488/502134/132450 v10537/502143/1\
    32540 v11434/512034/312450;v07768/301245/123045 v10607/502134/132450 v10614/502143/132540 v114\
    61/512034/312450"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Slice0 : ∀ j : Fin (indexSliceWidth 28 (0 : Fin ((28 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) j)) := by
  decide +kernel

theorem Row006From000Slice1 : ∀ j : Fin (indexSliceWidth 28 (1 : Fin ((28 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) j)) := by
  decide +kernel

theorem Row006From000Tail : ∀ j : Fin 28, Row006From000Claim (indexAfter (n := 34) 6 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row006From000Slice0
  · exact Row006From000Slice1

theorem Row006From000Check : ∀ j : Fin 34, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 34) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v03147 v03393;v03163 v03409;v03176 v03422;v06326 v08782 v09685 v10157;v03198 v03444;v09\
    147 v12125 v12922 v13281;v03148 v03394;v09161 v12114 v12908 v13267;v03164 v03410;v09173 v1212\
    0 v12915 v13274;v03177 v03423;v09118 v12049 v12894 v13253;v09135 v12072 v12901 v13260;v10359 v\
    13465 v13552 v14615;v10380 v13472 v13611 v14615;v10392 v13512 v13585 v14627;v10326 v13484 v135\
    78 v14622;v10340 v13491 v13545 v14627;v11082 v13839 v14695 v14927;v11122 v13833 v14688 v14913;\
    v11128 v13846 v14702 v14920;v11163 v13888 v14713 v14941;v11142 v13860 v14709 v14934;v11149 v13\
    867 v14713 v14948;v07775 v10600 v10600 v11408;v07815 v10509 v10558 v11401;v07854 v10691 v1069\
    8 v11414"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v03147/23401/34012 v03393/23401/34012;v03163/23401/34012 v03409/23401/34012;v03176/2340\
    1/34012 v03422/23401/34012;v06326/310245/213045 v08782/420135/231405 v09685/421035/321405 v101\
    57/421035/321405;v03198/23401/34012 v03444/23401/34012;v09147/120345/201345 v12125/340125/2340\
    15 v12922/341025/324015 v13281/341025/324015;v03148/23401/34012 v03394/23401/34012;v09161/1203\
    45/201345 v12114/340125/234015 v12908/341025/324015 v13267/341025/324015;v03164/23401/34012 v0\
    3410/23401/34012;v09173/120345/201345 v12120/340125/234015 v12915/341025/324015 v13274/341025/\
    324015;v03177/23401/34012 v03423/23401/34012;v09118/120435/201435 v12049/340215/243015 v12894/\
    341025/324015 v13253/341025/324015;v09135/120345/201345 v12072/340125/234015 v12901/341025/324\
    015 v13260/341025/324015;v10359/120345/201345 v13465/041235/023415 v13552/401253/123504 v14615\
    /142035/302415;v10380/120345/201345 v13472/041235/023415 v13611/310254/213054 v14615/153024/30\
    4251;v10392/120345/201345 v13512/041235/023415 v13585/401253/123504 v14627/153024/304251;v1032\
    6/120345/201345 v13484/041235/023415 v13578/310254/213054 v14622/142035/302415;v10340/210354/2\
    10354 v13491/041235/023415 v13545/310254/213054 v14627/142035/302415;v11082/021345/021345 v138\
    39/041235/023415 v14695/042135/032415 v14927/153024/304251;v11122/021345/021345 v13833/041235/\
    023415 v14688/042135/032415 v14913/153024/304251;v11128/021345/021345 v13846/041235/023415 v14\
    702/042135/032415 v14920/153024/304251;v11163/021345/021345 v13888/041235/023415 v14713/153024\
    /304251 v14941/153024/304251;v11142/021345/021345 v13860/041235/023415 v14709/153024/304251 v1\
    4934/153024/304251;v11149/021345/021345 v13867/041235/023415 v14713/042135/032415 v14948/15302\
    4/304251;v07775/301245/123045 v10600/502134/132450 v10600/502143/132540 v11408/512034/312450;v\
    07815/301245/123045 v10509/502134/132450 v10558/502143/132540 v11401/512034/312450;v07854/3012\
    45/123045 v10691/502134/132450 v10698/502143/132540 v11414/512034/312450"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Slice0 : ∀ j : Fin (indexSliceWidth 27 (0 : Fin ((27 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) j)) := by
  decide +kernel

theorem Row007From000Slice1 : ∀ j : Fin (indexSliceWidth 27 (1 : Fin ((27 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) j)) := by
  decide +kernel

theorem Row007From000Tail : ∀ j : Fin 27, Row007From000Claim (indexAfter (n := 34) 7 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row007From000Slice0
  · exact Row007From000Slice1

theorem Row007From000Check : ∀ j : Fin 34, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 34) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03176 v03422;v06305 v08768 v09659 v10105;v03198 v03444;v09147 v12125 v1\
    2922 v13281;v03164 v03410;v09173 v12120 v12915 v13274;v03148 v03394;v09161 v12114 v12908 v1326\
    7;v03177 v03423;v09118 v12049 v12894 v13253;v09135 v12072 v12901 v13260;v10359 v13552 v13465 v\
    14615;v10392 v13585 v13512 v14627;v10380 v13611 v13472 v14615;v10340 v13545 v13491 v14627;v103\
    26 v13578 v13484 v14622;v11108 v13926 v14794 v15033;v11163 v13888 v14745 v15021;v11189 v13958 \
    v14833 v15026;v11250 v14045 v14844 v15033;v11223 v13999 v14837 v15026;v11236 v14018 v14851 v15\
    040;v07717 v10432 v10432 v11288;v07723 v10418 v10425 v11281;v07736 v10460 v10467 v11294"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v03147/32401/34102 v03393/32401/34102;v03176/32401/34102 v03422/32401/34102;v06305/310\
    245/213045 v08768/420135/231405 v09659/512034/312450 v10105/512034/312450;v03198/32401/34102 v\
    03444/32401/34102;v09147/210345/210345 v12125/430125/234105 v12922/431025/324105 v13281/431025\
    /324105;v03164/32401/34102 v03410/32401/34102;v09173/120435/201435 v12120/430125/234105 v12915\
    /431025/324105 v13274/431025/324105;v03148/32401/34102 v03394/32401/34102;v09161/210345/21034\
    5 v12114/430125/234105 v12908/431025/324105 v13267/431025/324105;v03177/32401/34102 v03423/324\
    01/34102;v09118/210435/210435 v12049/430215/243105 v12894/431025/324105 v13253/431025/324105;v\
    09135/210345/210345 v12072/430125/234105 v12901/431025/324105 v13260/431025/324105;v10359/2103\
    54/210354 v13552/041235/023415 v13465/401253/123504 v14615/412053/312504;v10392/210354/210354 \
    v13585/041235/023415 v13512/401253/123504 v14627/513042/315240;v10380/210354/210354 v13611/130\
    245/203145 v13472/401253/123504 v14615/513042/315240;v10340/120345/201345 v13545/130245/20314\
    5 v13491/401253/123504 v14627/412053/312504;v10326/210354/210354 v13578/130245/203145 v13484/4\
    01253/123504 v14622/412053/312504;v11108/021345/021345 v13926/041235/023415 v14794/042135/0324\
    15 v15033/153024/304251;v11163/021435/021435 v13888/041325/024315 v14745/042135/032415 v15021/\
    254013/340521;v11189/021345/021345 v13958/041235/023415 v14833/153024/304251 v15026/153024/304\
    251;v11250/021345/021345 v14045/041235/023415 v14844/153024/304251 v15033/254013/340521;v11223\
    /021435/021435 v13999/041325/024315 v14837/153024/304251 v15026/254013/340521;v11236/021345/02\
    1345 v14018/041235/023415 v14851/153024/304251 v15040/254013/340521;v07717/301245/123045 v1043\
    2/502134/132450 v10432/502143/132540 v11288/512034/312450;v07723/301245/123045 v10418/502134/1\
    32450 v10425/502143/132540 v11281/512034/312450;v07736/301245/123045 v10460/502134/132450 v104\
    67/502143/132540 v11294/512034/312450"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Slice0 : ∀ j : Fin (indexSliceWidth 26 (0 : Fin ((26 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) j)) := by
  decide +kernel

theorem Row008From000Slice1 : ∀ j : Fin (indexSliceWidth 26 (1 : Fin ((26 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) j)) := by
  decide +kernel

theorem Row008From000Tail : ∀ j : Fin 26, Row008From000Claim (indexAfter (n := 34) 8 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row008From000Slice0
  · exact Row008From000Slice1

theorem Row008From000Check : ∀ j : Fin 34, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 34) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v03234 v03480;v06221 v08670 v09645 v10091;v03247 v03493;v09105 v12056 v12868 v13\
      183;v03177 v03423;v09118 v12049 v12861 v13176;v03177 v03423;v09118 v12049 v12861 v13176;\
      v03235 v03481;v09094 v12025 v12849 v13164;v09099 v12030 v12855 v13170;v10288 v13484 v134\
      84 v14622;v10300 v13491 v13512 v14627;v10300 v13512 v13491 v14627;v10281 v13465 v13472 v\
      14615;v10281 v13472 v13465 v14615;v11095 v13907 v14752 v14988;v11142 v13860 v14741 v1497\
      4;v11176 v13939 v14745 v14981;v11223 v13999 v14766 v15002;v11203 v13972 v14759 v14995;v1\
      1209 v13978 v14773 v15009;v07762 v10586 v10586 v11327;v07794 v10495 v10544 v11320;v0782\
      8 v10642 v10649 v11333"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v03234/23401/34012 v03480/23401/34012;v06221/310245/213045 v08670/420135/231405 v0964\
    5/421035/321405 v10091/421035/321405;v03247/23401/34012 v03493/23401/34012;v09105/120345/20134\
    5 v12056/340125/234015 v12868/341025/324015 v13183/341025/324015;v03177/23410/43012 v03423/234\
    10/43012;v09118/120345/201345 v12049/340125/234015 v12861/341025/324015 v13176/341025/324015;v\
    03177/32410/43102 v03423/32410/43102;v09118/210345/210345 v12049/430125/234105 v12861/431025/3\
    24105 v13176/431025/324105;v03235/23401/34012 v03481/23401/34012;v09094/120345/201345 v12025/3\
    40125/234015 v12849/341025/324015 v13164/341025/324015;v09099/120345/201345 v12030/340125/2340\
    15 v12855/341025/324015 v13170/341025/324015;v10288/210354/210354 v13484/130245/203145 v13484/\
    310254/213054 v14622/231045/320145;v10300/120345/201345 v13491/130245/203145 v13512/310254/213\
    054 v14627/231045/320145;v10300/210354/210354 v13512/130245/203145 v13491/310254/213054 v14627\
    /321054/321054;v10281/120345/201345 v13465/130245/203145 v13472/310254/213054 v14615/231045/32\
    0145;v10281/210354/210354 v13472/130245/203145 v13465/310254/213054 v14615/321054/321054;v1109\
    5/021345/021345 v13907/041235/023415 v14752/153024/304251 v14988/153024/304251;v11142/021435/0\
    21435 v13860/041325/024315 v14741/153024/304251 v14974/153024/304251;v11176/021345/021345 v139\
    39/041235/023415 v14745/153024/304251 v14981/153024/304251;v11223/021345/021345 v13999/041235/\
    023415 v14766/153024/304251 v15002/153024/304251;v11203/021345/021345 v13972/041235/023415 v14\
    759/153024/304251 v14995/153024/304251;v11209/021345/021345 v13978/041235/023415 v14773/153024\
    /304251 v15009/153024/304251;v07762/301245/123045 v10586/502134/132450 v10586/502143/132540 v1\
    1327/512034/312450;v07794/301245/123045 v10495/502134/132450 v10544/502143/132540 v11320/51203\
    4/312450;v07828/301245/123045 v10642/502134/132450 v10649/502143/132540 v11333/512034/312450"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Slice0 : ∀ j : Fin (indexSliceWidth 25 (0 : Fin ((25 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) j)) := by
  decide +kernel

theorem Row009From000Slice1 : ∀ j : Fin (indexSliceWidth 25 (1 : Fin ((25 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) j)) := by
  decide +kernel

theorem Row009From000Tail : ∀ j : Fin 25, Row009From000Claim (indexAfter (n := 34) 9 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row009From000Slice0
  · exact Row009From000Slice1

theorem Row009From000Check : ∀ j : Fin 34, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 34) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v16039 v16474 v16943 v18530 v16943 v18530 v24232 v26451 v17289 v24283 v19531 v2\
      6748 v19531 v26748 v26999 v36805;v06318 v08802 v09742 v10214;v16566 v17807 v22209 v2278\
      7 v18655 v19576 v28307 v28425 v25160 v32118 v32186 v38175 v28317 v32317 v38335 v38592;v0\
      6332 v08788 v09690 v10162;v16568 v17805 v22210 v22786 v18653 v19573 v28299 v28401 v2516\
      3 v32109 v32188 v38173 v28321 v32306 v38322 v38579;v06311 v08774 v09663 v10109;v16565 v1\
      7803 v22208 v22785 v18652 v19571 v28292 v28384 v25159 v32088 v32185 v38154 v28316 v3227\
      2 v38295 v38541;v06227 v08676 v09650 v10096;v16552 v17788 v22192 v22766 v18635 v19552 v2\
      8284 v28374 v25156 v32096 v32167 v38159 v28313 v32282 v38305 v38552;v16564 v17802 v2219\
      9 v22774 v18651 v19570 v28297 v28419 v25157 v32122 v32158 v38149 v28314 v32322 v38340 v3\
      8597;v17125 v22342 v19124 v26190 v24906 v28509 v32611 v37082 v20144 v31340 v21125 v3146\
      1 v29095 v38898 v33427 v39498;v17127 v22343 v19127 v26194 v24909 v28510 v32629 v37084 v2\
      0146 v31321 v21118 v31432 v29120 v38901 v33409 v39477;v17126 v22344 v19125 v26191 v2490\
      5 v28506 v32594 v37066 v20145 v31339 v21126 v31460 v29086 v38882 v33416 v39485;v17119 v2\
      2329 v19116 v26181 v24888 v28481 v32633 v37058 v20143 v31333 v21116 v31453 v29117 v3890\
      3 v33431 v39503;v17113 v22336 v19101 v26173 v24896 v28498 v32618 v37063 v20136 v31314 v2\
      1103 v31413 v29110 v38885 v33382 v39447;v18724 v22984 v26299 v30554 v27321 v29172 v3724\
      2 v37383 v28554 v38323 v33363 v39251 v37274 v41058 v41260 v41724;v18725 v22983 v26301 v3\
      0553 v27319 v29168 v37235 v37344 v28559 v38321 v33366 v39249 v37276 v41020 v41246 v41680\
      \x3bv18726 v22985 v26300 v30555 v27322 v29173 v37243 v37382 v28557 v38318 v33348 v39216 \
      v37278 v41056 v41216 v41710;v18725 v22986 v26301 v30556 v27319 v29169 v37235 v37353 v285\
      55 v38320 v33364 v39247 v37273 v41010 v41240 v41659;v18711 v22958 v26293 v30532 v27304 v\
      29140 v37227 v37323 v28544 v38300 v33345 v39233 v37252 v40999 v41233 v41647;v18717 v2297\
      5 v26285 v30541 v27311 v29159 v37232 v37374 v28535 v38290 v33339 v39195 v37262 v41044 v4\
      1195 v41697;v16096 v17251 v17251 v19351 v17338 v19635 v24345 v26873 v17338 v24345 v1963\
      5 v26873 v19743 v27084 v27084 v36885;v16094 v17243 v17248 v19347 v17325 v19611 v24330 v2\
      6846 v17332 v24339 v19628 v26865 v19730 v27057 v27067 v36870;v16091 v17239 v17246 v1934\
      4 v17342 v19641 v24350 v26880 v17346 v24355 v19651 v26891 v19748 v27091 v27098 v36891"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v16039/4102536/2135046 v16474/4102536/2135046 v16943/5102643/2136504 v18530/510\
      2634/2135604 v16943/5104326/2154306 v18530/5103426/2153406 v24232/6013524/1253640 v26451\
      /6013524/1253640 v17289/6014253/1246350 v24283/6013245/1243560 v19531/6013452/1263450 v2\
      6748/6013542/1263540 v19531/6015234/1245630 v26748/6014235/1245360 v26999/6014253/124635\
      0 v36805/6014523/1256340;v06318/310452/215034 v08802/420351/251304 v09742/512340/512340 \
      v10214/512340/512340;v16566/3104526/2150346 v17807/4203516/2513046 v22209/4201635/231506\
      4 v22787/4301625/2351064 v18655/3204516/2510346 v19576/4203516/2513046 v28307/4302615/25\
      31064 v28425/5213604/5213604 v25160/4106235/2145063 v32118/6125304/5124630 v32186/420563\
      1/2615034 v38175/5304621/2651304 v28317/4106235/2145063 v32317/6125304/5124630 v38335/61\
      24503/5126340 v38592/6124503/5126340;v06332/310452/215034 v08788/420351/251304 v09690/42\
      1350/521304 v10162/421350/521304;v16568/3104526/2150346 v17805/4203516/2513046 v22210/42\
      01635/2315064 v22786/4301625/2351064 v18653/3204516/2510346 v19573/4203516/2513046 v2829\
      9/5213604/5213604 v28401/5213604/5213604 v25163/4106235/2145063 v32109/6125304/5124630 v\
      32188/4205631/2615034 v38173/6124503/5126340 v28321/4106235/2145063 v32306/6125304/51246\
      30 v38322/6124503/5126340 v38579/6124503/5126340;v06311/310452/215034 v08774/420351/2513\
      04 v09663/512340/512340 v10109/512340/512340;v16565/3104526/2150346 v17803/4203516/25130\
      46 v22208/4201635/2315064 v22785/4301625/2351064 v18652/3204516/2510346 v19571/4203516/2\
      513046 v28292/5213604/5213604 v28384/5213604/5213604 v25159/4106235/2145063 v32088/61253\
      04/5124630 v32185/4205631/2615034 v38154/6124503/5126340 v28316/4106235/2145063 v32272/6\
      125304/5124630 v38295/6124503/5126340 v38541/6124503/5126340;v06227/310452/215034 v08676\
      /420351/251304 v09650/421350/521304 v10096/421350/521304;v16552/3104526/2150346 v17788/4\
      203516/2513046 v22192/4201635/2315064 v22766/4301625/2351064 v18635/3204516/2510346 v195\
      52/4203516/2513046 v28284/4302615/2531064 v28374/5213604/5213604 v25156/4106235/2145063 \
      v32096/6125304/5124630 v32167/4205631/2615034 v38159/5304621/2651304 v28313/4106235/2145\
      063 v32282/6125304/5124630 v38305/6124503/5126340 v38552/6124503/5126340;v16564/3104526/\
      2150346 v17802/4203516/2513046 v22199/4201635/2315064 v22774/4301625/2351064 v18651/3204\
      516/2510346 v19570/4203516/2513046 v28297/4302615/2531064 v28419/5213604/5213604 v25157/\
      4106235/2145063 v32122/6125304/5124630 v32158/4205631/2615034 v38149/5304621/2651304 v28\
      314/4106235/2145063 v32322/6125304/5124630 v38340/6124503/5126340 v38597/6124503/5126340\
      \x3bv17125/2104653/2106354 v22342/1203645/2013564 v19124/4103652/2163054 v26190/4102653/\
      2136054 v24906/3106524/2150643 v28509/2304615/2501364 v32611/6025431/1625430 v37082/5204\
      613/2516304 v20144/3105462/2160435 v31340/5213640/6213504 v21125/4203651/2613054 v31461/\
      5213640/6213504 v29095/5016342/1264503 v38898/6025431/1625430 v33427/6125430/6125430 v39\
      498/6134520/6152340;v17127/2104653/2106354 v22343/1203645/2013564 v19127/4103652/216305\
      4 v26194/4102653/2136054 v24909/3106524/2150643 v28510/2304615/2501364 v32629/6025431/16\
      25430 v37084/5204613/2516304 v20146/3105462/2160435 v31321/5213640/6213504 v21118/521364\
      0/6213504 v31432/5213640/6213504 v29120/5016342/1264503 v38901/6134520/6152340 v33409/61\
      25430/6125430 v39477/6134520/6152340;v17126/2105643/2106534 v22344/1204635/2015364 v1912\
      5/4103652/2163054 v26191/4102653/2136054 v24905/3106524/2150643 v28506/2304615/2501364 v\
      32594/6025431/1625430 v37066/5314602/5261304 v20145/3106452/2160453 v31339/5214630/62153\
      04 v21126/4203651/2613054 v31460/5213640/6213504 v29086/5016342/1264503 v38882/6025431/1\
      625430 v33416/6125430/6125430 v39485/6134520/6152340;v17119/2105643/2106534 v22329/12046\
      35/2015364 v19116/4103652/2163054 v26181/4102653/2136054 v24888/3106524/2150643 v28481/2\
      304615/2501364 v32633/6025431/1625430 v37058/5204613/2516304 v20143/3106452/2160453 v313\
      33/5214630/6215304 v21116/4203651/2613054 v31453/5213640/6213504 v29117/5016342/1264503 \
      v38903/6025431/1625430 v33431/6125430/6125430 v39503/6134520/6152340;v17113/2104653/2106\
      354 v22336/1203645/2013564 v19101/4103652/2163054 v26173/4102653/2136054 v24896/3106524/\
      2150643 v28498/2304615/2501364 v32618/6025431/1625430 v37063/5204613/2516304 v20136/3105\
      462/2160435 v31314/5213640/6213504 v21103/4203651/2613054 v31413/5213640/6213504 v29110/\
      5016342/1264503 v38885/6134520/6152340 v33382/6125430/6125430 v39447/6134520/6152340;v18\
      724/2105634/2105634 v22984/1304625/2051364 v26299/2104653/2106354 v30554/2401635/230516\
      4 v27321/3205614/2510634 v29172/2304615/2501364 v37242/2403615/2503164 v37383/3512604/52\
      30614 v28554/3106542/2160543 v38323/4305621/2651034 v33363/3205641/2610534 v39251/531462\
      0/6251304 v37274/4106523/2156043 v41058/4315602/5261034 v41260/5324610/6521304 v41724/53\
      24601/5621304;v18725/1204635/2015364 v22983/1304625/2051364 v26301/1203654/2013654 v3055\
      3/2401635/2305164 v27319/2304615/2501364 v29168/2304615/2501364 v37235/3512604/5230614 v\
      37344/3512604/5230614 v28559/3106542/2160543 v38321/4305621/2651034 v33366/3205641/26105\
      34 v39249/5314620/6251304 v37276/4106523/2156043 v41020/4315602/5261034 v41246/5324610/6\
      521304 v41680/5324601/5621304;v18726/1204635/2015364 v22985/1304625/2051364 v26300/12036\
      54/2013654 v30555/2401635/2305164 v27322/2304615/2501364 v29173/2304615/2501364 v37243/2\
      403615/2503164 v37382/3512604/5230614 v28557/3106542/2160543 v38318/4305621/2651034 v333\
      48/4215630/6215034 v39216/5314620/6251304 v37278/4106523/2156043 v41056/4315602/5261034 \
      v41216/5324610/6521304 v41710/5324601/5621304;v18725/2105634/2105634 v22986/1304625/2051\
      364 v26301/2104653/2106354 v30556/2401635/2305164 v27319/3205614/2510634 v29169/2304615/\
      2501364 v37235/5314602/5261304 v37353/3512604/5230614 v28555/3106542/2160543 v38320/4305\
      621/2651034 v33364/3205641/2610534 v39247/5314620/6251304 v37273/4106523/2156043 v41010/\
      4315602/5261034 v41240/5324610/6521304 v41659/5324601/5621304;v18711/2105634/2105634 v22\
      958/1304625/2051364 v26293/2104653/2106354 v30532/2401635/2305164 v27304/3205614/251063\
      4 v29140/2304615/2501364 v37227/2403615/2503164 v37323/3512604/5230614 v28544/3106542/21\
      60543 v38300/4305621/2651034 v33345/3205641/2610534 v39233/5314620/6251304 v37252/410652\
      3/2156043 v40999/4315602/5261034 v41233/5324610/6521304 v41647/5324601/5621304;v18717/21\
      05634/2105634 v22975/1304625/2051364 v26285/2104653/2106354 v30541/2401635/2305164 v2731\
      1/3205614/2510634 v29159/2304615/2501364 v37232/4205613/2516034 v37374/3512604/5230614 v\
      28535/3106542/2160543 v38290/4305621/2651034 v33339/3205641/2610534 v39195/5314620/62513\
      04 v37262/4106523/2156043 v41044/4315602/5261034 v41195/5324610/6521304 v41697/5324601/5\
      621304;v16096/6012534/1235640 v17251/6012534/1235640 v17251/6012543/1236540 v19351/60125\
      34/1235640 v17338/6014325/1254360 v19635/6013425/1253460 v24345/6013524/1253640 v26873/6\
      013524/1253640 v17338/6014352/1264350 v24345/6013542/1263540 v19635/6013452/1263450 v268\
      73/6013542/1263540 v19743/6015234/1245630 v27084/6015324/1254630 v27084/6015342/1264530 \
      v36885/6014523/1256340;v16094/6013524/1253640 v17243/6013524/1253640 v17248/6012543/1236\
      540 v19347/6012534/1235640 v17325/6014325/1254360 v19611/6013425/1253460 v24330/6013524/\
      1253640 v26846/6013524/1253640 v17332/6015342/1264530 v24339/6014532/1265340 v19628/6013\
      452/1263450 v26865/6013542/1263540 v19730/6015234/1245630 v27057/6015324/1254630 v27067/\
      6015342/1264530 v36870/6014523/1256340;v16091/5103624/2153604 v17239/5103624/2153604 v17\
      246/5102643/2136504 v19344/5102634/2135604 v17342/6014325/1254360 v19641/6013425/125346\
      0 v24350/6013524/1253640 v26880/6013524/1253640 v17346/6015342/1264530 v24355/6014532/12\
      65340 v19651/6013452/1263450 v26891/6013542/1263540 v19748/6015234/1245630 v27091/601532\
      4/1254630 v27098/6015342/1264530 v36891/6014523/1256340"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1 = true

theorem Row010From000Slice0 : ∀ j : Fin (indexSliceWidth 24 (0 : Fin ((24 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) j)) := by
  decide +kernel

theorem Row010From000Slice1 : ∀ j : Fin (indexSliceWidth 24 (1 : Fin ((24 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) j)) := by
  decide +kernel

theorem Row010From000Tail : ∀ j : Fin 24, Row010From000Claim (indexAfter (n := 34) 10 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row010From000Slice0
  · exact Row010From000Slice1

theorem Row010From000Check : ∀ j : Fin 34, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 34) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v03264 v03510;v09146 v12136 v13028 v13387;v03199 v03445;v09153 v12131 v13022 v\
      13381;v03199 v03445;v09153 v12131 v13022 v13381;v03248 v03494;v09110 v12061 v12983 v1334\
      2;v09134 v12083 v13002 v13361;v10358 v13524 v13524 v14637;v10372 v13531 v13564 v14641;v1\
      0372 v13564 v13531 v14641;v10325 v13537 v13543 v14647;v10325 v13543 v13537 v14647;v1108\
      0 v13899 v14784 v15105;v11087 v13844 v14731 v15060;v11093 v13905 v14791 v15079;v11113 v1\
      3931 v14823 v15111;v11100 v13912 v14809 v15090;v11106 v13918 v14816 v15117;v07753 v1058\
      3 v10583 v11458;v07760 v10492 v10541 v11438;v07773 v10611 v10618 v11465"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v03264/23401/34012 v03510/23401/34012;v09146/120345/201345 v12136/340125/23401\
      5 v13028/341025/324015 v13387/341025/324015;v03199/23410/43012 v03445/23410/43012;v09153\
      /120435/201435 v12131/340215/243015 v13022/341025/324015 v13381/341025/324015;v03199/324\
      10/43102 v03445/32410/43102;v09153/210435/210435 v12131/430215/243105 v13022/431025/3241\
      05 v13381/431025/324105;v03248/23410/43012 v03494/23410/43012;v09110/120435/201435 v1206\
      1/340215/243015 v12983/341025/324015 v13342/341025/324015;v09134/120345/201345 v12083/34\
      0125/234015 v13002/341025/324015 v13361/341025/324015;v10358/210354/210354 v13524/041235\
      /023415 v13524/401253/123504 v14637/142035/302415;v10372/120345/201345 v13531/041235/023\
      415 v13564/401253/123504 v14641/153024/304251;v10372/210354/210354 v13564/041235/023415 \
      v13531/401253/123504 v14641/513042/315240;v10325/120345/201345 v13537/041235/023415 v135\
      43/401253/123504 v14647/142035/302415;v10325/210354/210354 v13543/041235/023415 v13537/4\
      01253/123504 v14647/412053/312504;v11080/021345/021345 v13899/041235/023415 v14784/04213\
      5/032415 v15105/153024/304251;v11087/021435/021435 v13844/041325/024315 v14731/042135/03\
      2415 v15060/153024/304251;v11093/021345/021345 v13905/041235/023415 v14791/042135/03241\
      5 v15079/153024/304251;v11113/021435/021435 v13931/041325/024315 v14823/042135/032415 v1\
      5111/254013/340521;v11100/021435/021435 v13912/041325/024315 v14809/042135/032415 v15090\
      /254013/340521;v11106/021345/021345 v13918/041235/023415 v14816/042135/032415 v15117/153\
      024/304251;v07753/301245/123045 v10583/502134/132450 v10583/502143/132540 v11458/512034/\
      312450;v07760/301245/123045 v10492/502134/132450 v10541/502143/132540 v11438/512034/3124\
      50;v07773/301245/123045 v10611/502134/132450 v10618/502143/132540 v11465/512034/312450"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1 = true

theorem Row011From000Slice0 : ∀ j : Fin (indexSliceWidth 23 (0 : Fin ((23 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) j)) := by
  decide +kernel

theorem Row011From000Slice1 : ∀ j : Fin (indexSliceWidth 23 (1 : Fin ((23 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) j)) := by
  decide +kernel

theorem Row011From000Tail : ∀ j : Fin 23, Row011From000Claim (indexAfter (n := 34) 11 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row011From000Slice0
  · exact Row011From000Slice1

theorem Row011From000Check : ∀ j : Fin 34, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 34) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock055.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v17861 v21592 v22951 v23327 v22951 v23327 v31375 v31730 v34790 v43775 v38485 v4392\
    0 v38485 v43920 v44919 v44959;v09153 v12131 v12927 v13286;v17862 v21591 v22952 v23326 v22945 v\
    23320 v31371 v31726 v34791 v43774 v38487 v43919 v38486 v43916 v44901 v44941;v09153 v12131 v129\
    27 v13286;v17862 v21591 v22952 v23326 v22945 v23320 v31371 v31726 v34791 v43774 v38487 v43919 \
    v38486 v43916 v44901 v44941;v09110 v12061 v12872 v13187;v17854 v21578 v22929 v23296 v22922 v23\
    288 v31357 v31707 v34786 v43762 v38467 v43889 v38460 v43881 v44909 v44949;v17859 v21583 v2293\
    5 v23303 v22940 v23309 v31364 v31715 v34781 v43755 v38452 v43872 v38473 v43896 v44920 v44960;v\
    18727 v22995 v22995 v27048 v28567 v31467 v38350 v38873 v28567 v38350 v31467 v38873 v40976 v451\
    62 v45162 v45346;v18729 v22996 v22999 v27049 v28569 v31468 v38351 v38874 v28570 v38330 v31455 \
    v38858 v40977 v45159 v45149 v45328;v18729 v22999 v22996 v27049 v28570 v31455 v38330 v38858 v28\
    569 v38351 v31468 v38874 v40977 v45149 v45159 v45328;v18718 v22969 v22977 v27028 v28537 v3141\
    5 v38296 v38838 v28561 v38315 v31434 v38857 v40964 v45139 v45157 v45308;v18718 v22977 v22969 v\
    27028 v28561 v31434 v38315 v38857 v28537 v38296 v31415 v38838 v40964 v45157 v45139 v45308;v197\
    47 v23359 v27097 v31089 v29248 v31841 v38948 v39122 v35274 v43965 v39252 v44227 v41546 v45241 \
    v45454 v45551;v19748 v23354 v27098 v31086 v29242 v31816 v38928 v39067 v35276 v43961 v39254 v44\
    226 v41547 v45178 v45416 v45479;v19749 v23360 v27099 v31090 v29250 v31842 v38949 v39121 v3527\
    5 v43951 v39234 v44207 v41549 v45235 v45449 v45547;v19750 v23362 v27102 v31091 v29251 v31829 v\
    38937 v39077 v35277 v43967 v39256 v44228 v41556 v45220 v45430 v45512;v19730 v23334 v27067 v310\
    37 v29208 v31778 v38916 v39044 v35267 v43937 v39217 v44206 v41551 v45201 v45419 v45491;v19738 \
    v23342 v27076 v31047 v29235 v31799 v38934 v39101 v35253 v43927 v39196 v44185 v41553 v45244 v45\
    439 v45552;v17345 v19650 v19650 v20994 v25380 v29023 v32672 v33290 v25380 v32672 v29023 v3329\
    0 v35258 v39222 v39222 v40453;v17346 v19646 v19651 v20993 v25373 v29015 v32655 v33279 v25381 v\
    32664 v29024 v33285 v35259 v39203 v39213 v40447;v17332 v19620 v19628 v20970 v25368 v29009 v326\
    76 v33291 v25383 v32678 v29026 v33293 v35262 v39227 v39228 v40455"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v17861/1203546/2013546 v21592/3401526/2350146 v22951/2301645/2301564 v23327/340162\
    5/2350164 v22951/2304516/2501346 v23327/3402516/2530146 v31375/3402615/2530164 v31730/3402615/\
    2530164 v34790/1205364/2014635 v43775/4502136/2435016 v38485/2304651/2601354 v43920/4502631/26\
    35014 v38485/2305146/2401536 v43920/4503126/2453016 v44919/2631504/5302641 v44959/2631504/5302\
    641;v09153/120453/201534 v12131/340251/253014 v12927/341250/523014 v13286/341250/523014;v17862\
    /1204536/2015346 v21591/3402516/2530146 v22952/2301645/2301564 v23326/3401625/2350164 v22945/2\
    304516/2501346 v23320/3402516/2530146 v31371/3402615/2530164 v31726/3402615/2530164 v34791/120\
    6354/2014653 v43774/4503126/2453016 v38487/2304651/2601354 v43919/4502631/2635014 v38486/23051\
    46/2401536 v43916/4503126/2453016 v44901/2631504/5302641 v44941/2631504/5302641;v09153/210453/\
    210534 v12131/430251/253104 v12927/431250/523104 v13286/431250/523104;v17862/2104536/2105346 v\
    21591/4302516/2531046 v22952/3201645/2310564 v23326/4301625/2351064 v22945/3204516/2510346 v23\
    320/4302516/2531046 v31371/4302615/2531064 v31726/4302615/2531064 v34791/2106354/2104653 v4377\
    4/5403126/2453106 v38487/3204651/2610354 v43919/5402631/2635104 v38486/3205146/2410536 v43916/\
    5403126/2453106 v44901/6231504/5312640 v44941/6231504/5312640;v09110/120453/201534 v12061/3402\
    51/253014 v12872/341250/523014 v13187/341250/523014;v17854/1204536/2015346 v21578/3402516/2530\
    146 v22929/2301645/2301564 v23296/3401625/2350164 v22922/2304516/2501346 v23288/3402516/253014\
    6 v31357/3402615/2530164 v31707/3402615/2530164 v34786/1206354/2014653 v43762/4503126/2453016 \
    v38467/2304651/2601354 v43889/4502631/2635014 v38460/2305146/2401536 v43881/4503126/2453016 v4\
    4909/2631504/5302641 v44949/2631504/5302641;v17859/1203645/2013564 v21583/3401625/2350164 v229\
    35/2301645/2301564 v23303/3401625/2350164 v22940/2304516/2501346 v23309/3402516/2530146 v31364\
    /3402615/2530164 v31715/3402615/2530164 v34781/1205463/2016435 v43755/4502631/2635014 v38452/2\
    304651/2601354 v43872/4502631/2635014 v38473/2305146/2401536 v43896/4503126/2453016 v44920/263\
    1504/5302641 v44960/2631504/5302641;v18727/2103654/2103654 v22995/1302645/2031564 v22995/31026\
    54/2130654 v27048/3201654/2310654 v28567/1304526/2051346 v31467/2403615/2503164 v38350/3402615\
    /2530164 v38873/3402615/2530164 v28567/3104562/2160345 v38350/4302651/2631054 v31467/4203651/2\
    613054 v38873/4302651/2631054 v40976/2106354/2104653 v45162/1632504/5032641 v45162/6132540/613\
    2540 v45346/4523601/5623014;v18729/1203645/2013564 v22996/1302645/2031564 v22999/3102654/21306\
    54 v27049/2301645/2301564 v28569/1304526/2051346 v31468/2403615/2503164 v38351/3402615/253016\
    4 v38874/3512604/5230614 v28570/3104562/2160345 v38330/4302651/2631054 v31455/4203651/2613054 \
    v38858/5312640/6231504 v40977/1206345/2014563 v45159/1632504/5032641 v45149/5423610/6523104 v4\
    5328/5423610/6523104;v18729/2103654/2103654 v22999/1302645/2031564 v22996/3102654/2130654 v270\
    49/3201654/2310654 v28570/1304526/2051346 v31455/2403615/2503164 v38330/3402615/2530164 v38858\
    /3512604/5230614 v28569/3104562/2160345 v38351/4302651/2631054 v31468/4203651/2613054 v38874/4\
    302651/2631054 v40977/2106354/2104653 v45149/4523601/5623014 v45159/6132540/6132540 v45328/452\
    3601/5623014;v18718/1203645/2013564 v22969/1302645/2031564 v22977/3102654/2130654 v27028/23016\
    45/2301564 v28537/1304526/2051346 v31415/2403615/2503164 v38296/3402615/2530164 v38838/3402615\
    /2530164 v28561/3104562/2160345 v38315/4302651/2631054 v31434/4203651/2613054 v38857/4302651/2\
    631054 v40964/1206345/2014563 v45139/4523601/5623014 v45157/5423610/6523104 v45308/4523601/562\
    3014;v18718/2103654/2103654 v22977/1302645/2031564 v22969/3102654/2130654 v27028/3201654/23106\
    54 v28561/1304526/2051346 v31434/2403615/2503164 v38315/3402615/2530164 v38857/3402615/253016\
    4 v28537/3104562/2160345 v38296/4302651/2631054 v31415/4203651/2613054 v38838/4302651/2631054 \
    v40964/2106354/2104653 v45157/4523601/5623014 v45139/5423610/6523104 v45308/5423610/6523104;v1\
    9747/1203645/2013564 v23359/1402635/2035164 v27097/1302645/2031564 v31089/2401635/2305164 v292\
    48/1304526/2051346 v31841/2403615/2503164 v38948/2403615/2503164 v39122/3512604/5230614 v35274\
    /1205463/2016435 v43965/2503641/2603514 v39252/2304651/2601354 v44227/3502641/2630514 v41546/0\
    315246/0241536 v45241/1632504/5032641 v45454/2641503/5306241 v45551/2641503/5306241;v19748/120\
    4635/2015364 v23354/1403625/2053164 v27098/1302645/2031564 v31086/2401635/2305164 v29242/13045\
    26/2051346 v31816/2403615/2503164 v38928/3512604/5230614 v39067/3512604/5230614 v35276/1206453\
    /2016453 v43961/2504631/2605314 v39254/2304651/2601354 v44226/3502641/2630514 v41547/0315246/0\
    241536 v45178/1632504/5032641 v45416/2641503/5306241 v45479/2641503/5306241;v19749/1203645/201\
    3564 v23360/1402635/2035164 v27099/1302645/2031564 v31090/2401635/2305164 v29250/1304526/20513\
    46 v31842/2403615/2503164 v38949/2403615/2503164 v39121/3512604/5230614 v35275/1205463/201643\
    5 v43951/2503641/2603514 v39234/2304651/2601354 v44207/4512630/6235014 v41549/0315246/0241536 \
    v45235/1632504/5032641 v45449/4523601/5623014 v45547/2641503/5306241;v19750/1204635/2015364 v2\
    3362/1403625/2053164 v27102/1302645/2031564 v31091/2401635/2305164 v29251/1304526/2051346 v318\
    29/2403615/2503164 v38937/3512604/5230614 v39077/3512604/5230614 v35277/1206453/2016453 v43967\
    /2504631/2605314 v39256/2304651/2601354 v44228/3502641/2630514 v41556/0315246/0241536 v45220/1\
    632504/5032641 v45430/4523601/5623014 v45512/2641503/5306241;v19730/1204635/2015364 v23334/140\
    3625/2053164 v27067/1302645/2031564 v31037/2401635/2305164 v29208/1304526/2051346 v31778/24036\
    15/2503164 v38916/2403615/2503164 v39044/3512604/5230614 v35267/1206453/2016453 v43937/2504631\
    /2605314 v39217/2304651/2601354 v44206/3502641/2630514 v41551/0315246/0241536 v45201/1632504/5\
    032641 v45419/4523601/5623014 v45491/2641503/5306241;v19738/1203645/2013564 v23342/1402635/203\
    5164 v27076/1302645/2031564 v31047/2401635/2305164 v29235/1304526/2051346 v31799/2403615/25031\
    64 v38934/2403615/2503164 v39101/3512604/5230614 v35253/1205463/2016435 v43927/2503641/260351\
    4 v39196/2304651/2601354 v44185/3502641/2630514 v41553/0315246/0241536 v45244/1632504/5032641 \
    v45439/4523601/5623014 v45552/2641503/5306241;v17345/3102645/2130564 v19650/4102635/2135064 v1\
    9650/4102653/2136054 v20994/5201634/2315604 v25380/5012436/1235406 v29023/5012436/1235406 v326\
    72/6021435/1325460 v33290/6120435/3125460 v25380/5012463/1236405 v32672/6021453/1326450 v29023\
    /5012463/1236405 v33290/6120453/3126450 v35258/4013256/1243056 v39222/6021345/1324560 v39222/6\
    021354/1324650 v40453/6120345/3124560;v17346/3102645/2130564 v19646/4102635/2135064 v19651/410\
    2653/2136054 v20993/5201634/2315604 v25373/5012436/1235406 v29015/5012436/1235406 v32655/60214\
    35/1325460 v33279/6120435/3125460 v25381/5012463/1236405 v32664/6021453/1326450 v29024/5012463\
    /1236405 v33285/6120453/3126450 v35259/4013256/1243056 v39203/6021345/1324560 v39213/6021354/1\
    324650 v40447/6120345/3124560;v17332/3102645/2130564 v19620/4102635/2135064 v19628/4102653/213\
    6054 v20970/5201634/2315604 v25368/4103526/2153046 v29009/4103526/2153046 v32676/6021435/13254\
    60 v33291/6120435/3125460 v25383/5012463/1236405 v32678/6021453/1326450 v29026/5012463/123640\
    5 v33293/6120453/3126450 v35262/4013256/1243056 v39227/6021345/1324560 v39228/6021354/1324650 \
    v40455/6120345/3124560"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Slice0 : ∀ j : Fin (indexSliceWidth 22 (0 : Fin ((22 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) j)) := by
  decide +kernel

theorem Row012From000Slice1 : ∀ j : Fin (indexSliceWidth 22 (1 : Fin ((22 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) j)) := by
  decide +kernel

theorem Row012From000Tail : ∀ j : Fin 22, Row012From000Claim (indexAfter (n := 34) 12 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row012From000Slice0
  · exact Row012From000Slice1

theorem Row012From000Check : ∀ j : Fin 34, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 34) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v03149 v03395;v09166 v12119 v12913 v13272;v03165 v03411;v09177 v12124 v12920 v132\
    79;v03178 v03424;v09124 v12055 v12899 v13258;v09141 v12078 v12906 v13265;v10365 v13470 v13557 \
    v14619;v10386 v13477 v13617 v14618;v10398 v13517 v13590 v14630;v10332 v13489 v13584 v14624;v10\
    346 v13496 v13551 v14631;v11087 v13844 v14699 v14930;v11126 v13837 v14692 v14916;v11133 v1385\
    1 v14706 v14923;v11168 v13893 v14716 v14944;v11147 v13865 v14711 v14937;v11154 v13872 v14717 v\
    14951;v07779 v10604 v10604 v11411;v07820 v10513 v10562 v11405;v07859 v10695 v10702 v11418"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v03149/23401/34012 v03395/23401/34012;v09166/120345/201345 v12119/340125/234015 v\
    12913/341025/324015 v13272/341025/324015;v03165/23401/34012 v03411/23401/34012;v09177/120345/2\
    01345 v12124/340125/234015 v12920/341025/324015 v13279/341025/324015;v03178/23401/34012 v03424\
    /23401/34012;v09124/120435/201435 v12055/340215/243015 v12899/341025/324015 v13258/341025/3240\
    15;v09141/120345/201345 v12078/340125/234015 v12906/341025/324015 v13265/341025/324015;v10365/\
    120345/201345 v13470/041235/023415 v13557/401253/123504 v14619/142035/302415;v10386/120345/201\
    345 v13477/041235/023415 v13617/310254/213054 v14618/153024/304251;v10398/120345/201345 v13517\
    /041235/023415 v13590/401253/123504 v14630/153024/304251;v10332/120345/201345 v13489/041235/02\
    3415 v13584/310254/213054 v14624/153024/304251;v10346/210354/210354 v13496/041235/023415 v1355\
    1/310254/213054 v14631/142035/302415;v11087/021345/021345 v13844/041235/023415 v14699/042135/0\
    32415 v14930/153024/304251;v11126/021345/021345 v13837/041235/023415 v14692/042135/032415 v149\
    16/153024/304251;v11133/021345/021345 v13851/041235/023415 v14706/042135/032415 v14923/153024/\
    304251;v11168/021345/021345 v13893/041235/023415 v14716/153024/304251 v14944/153024/304251;v11\
    147/021345/021345 v13865/041235/023415 v14711/153024/304251 v14937/153024/304251;v11154/021345\
    /021345 v13872/041235/023415 v14717/042135/032415 v14951/153024/304251;v07779/301245/123045 v1\
    0604/502134/132450 v10604/502143/132540 v11411/512034/312450;v07820/301245/123045 v10513/50213\
    4/132450 v10562/502143/132540 v11405/512034/312450;v07859/301245/123045 v10695/502134/132450 v\
    10702/502143/132540 v11418/512034/312450"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1 = true

theorem Row013From000Slice0 : ∀ j : Fin (indexSliceWidth 21 (0 : Fin ((21 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) j)) := by
  decide +kernel

theorem Row013From000Slice1 : ∀ j : Fin (indexSliceWidth 21 (1 : Fin ((21 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) j)) := by
  decide +kernel

theorem Row013From000Tail : ∀ j : Fin 21, Row013From000Claim (indexAfter (n := 34) 13 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row013From000Slice0
  · exact Row013From000Slice1

theorem Row013From000Check : ∀ j : Fin 34, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 34) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v17864 v21589 v22946 v23318 v22946 v23318 v31368 v31723 v34794 v43772 v38489 v43\
    914 v38489 v43914 v44897 v44937;v09177 v12124 v12920 v13279;v17866 v21590 v22947 v23319 v2294\
    7 v23319 v31369 v31724 v34796 v43773 v38491 v43915 v38491 v43915 v44900 v44940;v09124 v12055 v\
    12866 v13181;v17856 v21577 v22927 v23293 v22923 v23287 v31355 v31705 v34788 v43761 v38468 v438\
    87 v38462 v43880 v44898 v44938;v17860 v21582 v22933 v23300 v22941 v23308 v31362 v31713 v34782 \
    v43754 v38453 v43870 v38475 v43895 v44903 v44943;v18728 v22990 v22997 v27040 v28568 v31464 v38\
    341 v38868 v28572 v38345 v31469 v38871 v40978 v45152 v45164 v45345;v18731 v22991 v23006 v2704\
    1 v28574 v31465 v38342 v38868 v28584 v38328 v31457 v38856 v40981 v45151 v45148 v45327;v18733 v\
    22994 v23001 v27042 v28575 v31454 v38327 v38854 v28581 v38346 v31471 v38872 v40983 v45147 v451\
    61 v45326;v18719 v22968 v22979 v27024 v28538 v31414 v38293 v38836 v28566 v38313 v31436 v38855 \
    v40966 v45137 v45156 v45306;v18721 v22976 v22971 v27025 v28562 v31433 v38312 v38854 v28542 v38\
    294 v31417 v38837 v40968 v45155 v45138 v45307;v19748 v23354 v27091 v31064 v29249 v31838 v3894\
    6 v39112 v35276 v43961 v39253 v44220 v41548 v45228 v45436 v45521;v19752 v23353 v27092 v31063 v\
    29243 v31815 v38924 v39063 v35284 v43960 v39258 v44219 v41559 v45176 v45411 v45474;v19753 v233\
    55 v27093 v31065 v29255 v31839 v38947 v39111 v35280 v43950 v39235 v44203 v41569 v45227 v45435 \
    v45520;v19755 v23358 v27096 v31066 v29256 v31828 v38933 v39073 v35286 v43964 v39260 v44221 v41\
    574 v45218 v45428 v45507;v19732 v23333 v27066 v31032 v29209 v31777 v38915 v39040 v35270 v4393\
    6 v39218 v44202 v41563 v45199 v45417 v45486;v19739 v23341 v27075 v31042 v29236 v31798 v38933 v\
    39097 v35255 v43926 v39197 v44182 v41571 v45231 v45437 v45522;v17347 v19653 v19653 v20990 v253\
    84 v29028 v32675 v33272 v25384 v32675 v29028 v33272 v35264 v39225 v39225 v40441;v17350 v19649 \
    v19656 v20989 v25378 v29021 v32658 v33270 v25388 v32667 v29033 v33271 v35273 v39206 v39216 v40\
    440;v17335 v19623 v19631 v20967 v25371 v29013 v32694 v33273 v25389 v32696 v29034 v33275 v3528\
    7 v39248 v39249 v40443"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v17864/1203546/2013546 v21589/3401526/2350146 v22946/2301645/2301564 v23318/3401\
    625/2350164 v22946/2304516/2501346 v23318/3402516/2530146 v31368/3402615/2530164 v31723/340261\
    5/2530164 v34794/1205364/2014635 v43772/4502136/2435016 v38489/2304651/2601354 v43914/4502631/\
    2635014 v38489/2305146/2401536 v43914/4503126/2453016 v44897/2631504/5302641 v44937/2631504/53\
    02641;v09177/120354/201354 v12124/340152/235014 v12920/431250/523104 v13279/431250/523104;v178\
    66/1203546/2013546 v21590/3401526/2350146 v22947/2301645/2301564 v23319/3401625/2350164 v22947\
    /3204516/2510346 v23319/4302516/2531046 v31369/4302615/2531064 v31724/4302615/2531064 v34796/1\
    205364/2014635 v43773/4502136/2435016 v38491/2304651/2601354 v43915/4502631/2635014 v38491/320\
    5146/2410536 v43915/5403126/2453106 v44900/6231504/5312640 v44940/6231504/5312640;v09124/12045\
    3/201534 v12055/340251/253014 v12866/341250/523014 v13181/341250/523014;v17856/1204536/201534\
    6 v21577/3402516/2530146 v22927/2301645/2301564 v23293/3401625/2350164 v22923/2304516/2501346 \
    v23287/3402516/2530146 v31355/3402615/2530164 v31705/3402615/2530164 v34788/1206354/2014653 v4\
    3761/4503126/2453016 v38468/2304651/2601354 v43887/4502631/2635014 v38462/2305146/2401536 v438\
    80/4503126/2453016 v44898/2630415/3502461 v44938/2630415/3502461;v17860/1203645/2013564 v21582\
    /3401625/2350164 v22933/2301645/2301564 v23300/3401625/2350164 v22941/2304516/2501346 v23308/3\
    402516/2530146 v31362/3402615/2530164 v31713/3402615/2530164 v34782/1205463/2016435 v43754/450\
    2631/2635014 v38453/2304651/2601354 v43870/4502631/2635014 v38475/2305146/2401536 v43895/45031\
    26/2453016 v44903/2630415/3502461 v44943/2630415/3502461;v18728/1203645/2013564 v22990/1302645\
    /2031564 v22997/3102654/2130654 v27040/2301645/2301564 v28568/1304526/2051346 v31464/2403615/2\
    503164 v38341/3402615/2530164 v38868/3402615/2530164 v28572/3104562/2160345 v38345/4302651/263\
    1054 v31469/4203651/2613054 v38871/4302651/2631054 v40978/1206345/2014563 v45152/1632504/50326\
    41 v45164/6132540/6132540 v45345/4523601/5623014;v18731/1203645/2013564 v22991/1302645/203156\
    4 v23006/3102654/2130654 v27041/2301645/2301564 v28574/1304526/2051346 v31465/2403615/2503164 \
    v38342/3402615/2530164 v38868/3512604/5230614 v28584/3104562/2160345 v38328/4302651/2631054 v3\
    1457/4203651/2613054 v38856/5312640/6231504 v40981/1206345/2014563 v45151/1632504/5032641 v451\
    48/5423610/6523104 v45327/5423610/6523104;v18733/1203645/2013564 v22994/1302645/2031564 v23001\
    /3102654/2130654 v27042/2301645/2301564 v28575/1304526/2051346 v31454/2403615/2503164 v38327/3\
    402615/2530164 v38854/3512604/5230614 v28581/3104562/2160345 v38346/4302651/2631054 v31471/420\
    3651/2613054 v38872/4302651/2631054 v40983/2106354/2104653 v45147/4523601/5623014 v45161/61325\
    40/6132540 v45326/4523601/5623014;v18719/1203645/2013564 v22968/1302645/2031564 v22979/3102654\
    /2130654 v27024/2301645/2301564 v28538/1304526/2051346 v31414/2403615/2503164 v38293/3402615/2\
    530164 v38836/3512604/5230614 v28566/3104562/2160345 v38313/4302651/2631054 v31436/4203651/261\
    3054 v38855/4302651/2631054 v40966/1206345/2014563 v45137/4523601/5623014 v45156/5423610/65231\
    04 v45306/4523601/5623014;v18721/2103654/2103654 v22976/1302645/2031564 v22971/3102654/213065\
    4 v27025/3201654/2310654 v28562/1304526/2051346 v31433/2403615/2503164 v38312/3402615/2530164 \
    v38854/3402615/2530164 v28542/3104562/2160345 v38294/4302651/2631054 v31417/4203651/2613054 v3\
    8837/4302651/2631054 v40968/2106354/2104653 v45155/1632504/5032641 v45138/5423610/6523104 v453\
    07/5423610/6523104;v19748/1203645/2013564 v23354/1402635/2035164 v27091/1302645/2031564 v31064\
    /2401635/2305164 v29249/1304526/2051346 v31838/2403615/2503164 v38946/2403615/2503164 v39112/3\
    512604/5230614 v35276/1205463/2016435 v43961/2503641/2603514 v39253/2304651/2601354 v44220/350\
    2641/2630514 v41548/0315246/0241536 v45228/1632504/5032641 v45436/2641503/5306241 v45521/26415\
    03/5306241;v19752/1203645/2013564 v23353/1402635/2035164 v27092/1302645/2031564 v31063/2401635\
    /2305164 v29243/1304526/2051346 v31815/2403615/2503164 v38924/3512604/5230614 v39063/3512604/5\
    230614 v35284/1205463/2016435 v43960/2503641/2603514 v39258/2304651/2601354 v44219/3502641/263\
    0514 v41559/0315246/0241536 v45176/1632504/5032641 v45411/2641503/5306241 v45474/2641503/53062\
    41;v19753/1203645/2013564 v23355/1402635/2035164 v27093/1302645/2031564 v31065/2401635/230516\
    4 v29255/1304526/2051346 v31839/2403615/2503164 v38947/2403615/2503164 v39111/3512604/5230614 \
    v35280/1205463/2016435 v43950/2503641/2603514 v39235/2304651/2601354 v44203/4512630/6235014 v4\
    1569/0315246/0241536 v45227/1632504/5032641 v45435/2641503/5306241 v45520/2641503/5306241;v197\
    55/1203645/2013564 v23358/1402635/2035164 v27096/1302645/2031564 v31066/2401635/2305164 v29256\
    /1304526/2051346 v31828/2403615/2503164 v38933/3512604/5230614 v39073/3512604/5230614 v35286/1\
    205463/2016435 v43964/2503641/2603514 v39260/2304651/2601354 v44221/3502641/2630514 v41574/031\
    5246/0241536 v45218/1632504/5032641 v45428/4523601/5623014 v45507/2641503/5306241;v19732/12046\
    35/2015364 v23333/1403625/2053164 v27066/1302645/2031564 v31032/2401635/2305164 v29209/1304526\
    /2051346 v31777/2403615/2503164 v38915/3512604/5230614 v39040/3512604/5230614 v35270/1206453/2\
    016453 v43936/2504631/2605314 v39218/2304651/2601354 v44202/3502641/2630514 v41563/1206345/201\
    4563 v45199/1632504/5032641 v45417/4523601/5623014 v45486/2641503/5306241;v19739/1203645/20135\
    64 v23341/1402635/2035164 v27075/1302645/2031564 v31042/2401635/2305164 v29236/1304526/205134\
    6 v31798/2403615/2503164 v38933/2403615/2503164 v39097/3512604/5230614 v35255/1205463/2016435 \
    v43926/2503641/2603514 v39197/2304651/2601354 v44182/3502641/2630514 v41571/1206345/2014563 v4\
    5231/1632504/5032641 v45437/2641503/5306241 v45522/2641503/5306241;v17347/3102645/2130564 v196\
    53/4102635/2135064 v19653/4102653/2136054 v20990/5201634/2315604 v25384/5012436/1235406 v29028\
    /5012436/1235406 v32675/6021435/1325460 v33272/6120435/3125460 v25384/5012463/1236405 v32675/6\
    021453/1326450 v29028/5012463/1236405 v33272/6120453/3126450 v35264/4013256/1243056 v39225/602\
    1345/1324560 v39225/6021354/1324650 v40441/6120345/3124560;v17350/3102645/2130564 v19649/41026\
    35/2135064 v19656/4102653/2136054 v20989/5201634/2315604 v25378/5012436/1235406 v29021/5012436\
    /1235406 v32658/6021435/1325460 v33270/6120435/3125460 v25388/5012463/1236405 v32667/6021453/1\
    326450 v29033/5012463/1236405 v33271/6120453/3126450 v35273/4013256/1243056 v39206/6021345/132\
    4560 v39216/6021354/1324650 v40440/6120345/3124560;v17335/3102645/2130564 v19623/4102635/21350\
    64 v19631/4102653/2136054 v20967/5201634/2315604 v25371/4103526/2153046 v29013/4103526/215304\
    6 v32694/6021435/1325460 v33273/6120435/3125460 v25389/4103562/2163045 v32696/6021453/1326450 \
    v29034/4103562/2163045 v33275/6120453/3126450 v35287/4013256/1243056 v39248/6021345/1324560 v3\
    9249/6021354/1324650 v40443/6120345/3124560"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1 = true

theorem Row014From000Slice0 : ∀ j : Fin (indexSliceWidth 20 (0 : Fin ((20 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) j)) := by
  decide +kernel

theorem Row014From000Slice1 : ∀ j : Fin (indexSliceWidth 20 (1 : Fin ((20 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) j)) := by
  decide +kernel

theorem Row014From000Tail : ∀ j : Fin 20, Row014From000Claim (indexAfter (n := 34) 14 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row014From000Slice0
  · exact Row014From000Slice1

theorem Row014From000Check : ∀ j : Fin 34, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 34) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v03149 v03395;v09166 v12119 v12913 v13272;v03178 v03424;v09124 v12055 v12899 v1\
    3258;v09141 v12078 v12906 v13265;v10365 v13557 v13470 v14619;v10398 v13590 v13517 v14630;v1038\
    6 v13617 v13477 v14618;v10346 v13551 v13496 v14631;v10332 v13584 v13489 v14624;v11113 v13931 v\
    14798 v15036;v11168 v13893 v14749 v15023;v11194 v13963 v14835 v15029;v11254 v14049 v14847 v150\
    35;v11228 v14004 v14840 v15028;v11241 v14023 v14854 v15042;v07721 v10436 v10436 v11291;v07728 \
    v10422 v10429 v11285;v07741 v10464 v10471 v11298"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v03149/32401/34102 v03395/32401/34102;v09166/210345/210345 v12119/430125/23410\
    5 v12913/431025/324105 v13272/431025/324105;v03178/32401/34102 v03424/32401/34102;v09124/21043\
    5/210435 v12055/430215/243105 v12899/431025/324105 v13258/431025/324105;v09141/210345/210345 v\
    12078/430125/234105 v12906/431025/324105 v13265/431025/324105;v10365/210354/210354 v13557/0412\
    35/023415 v13470/401253/123504 v14619/412053/312504;v10398/210354/210354 v13590/041235/023415 \
    v13517/401253/123504 v14630/513042/315240;v10386/210354/210354 v13617/130245/203145 v13477/401\
    253/123504 v14618/513042/315240;v10346/120345/201345 v13551/130245/203145 v13496/401253/12350\
    4 v14631/412053/312504;v10332/210354/210354 v13584/130245/203145 v13489/401253/123504 v14624/5\
    13042/315240;v11113/021345/021345 v13931/041235/023415 v14798/042135/032415 v15036/153024/3042\
    51;v11168/021435/021435 v13893/041325/024315 v14749/042135/032415 v15023/254013/340521;v11194/\
    021345/021345 v13963/041235/023415 v14835/153024/304251 v15029/153024/304251;v11254/021345/021\
    345 v14049/041235/023415 v14847/153024/304251 v15035/254013/340521;v11228/021435/021435 v14004\
    /041325/024315 v14840/153024/304251 v15028/254013/340521;v11241/021345/021345 v14023/041235/02\
    3415 v14854/153024/304251 v15042/254013/340521;v07721/301245/123045 v10436/502134/132450 v1043\
    6/502143/132540 v11291/512034/312450;v07728/301245/123045 v10422/502134/132450 v10429/502143/1\
    32540 v11285/512034/312450;v07741/301245/123045 v10464/502134/132450 v10471/502143/132540 v112\
    98/512034/312450"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1 = true

theorem Row015From000Slice0 : ∀ j : Fin (indexSliceWidth 19 (0 : Fin ((19 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) j)) := by
  decide +kernel

theorem Row015From000Slice1 : ∀ j : Fin (indexSliceWidth 19 (1 : Fin ((19 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) j)) := by
  decide +kernel

theorem Row015From000Tail : ∀ j : Fin 19, Row015From000Claim (indexAfter (n := 34) 15 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row015From000Slice0
  · exact Row015From000Slice1

theorem Row015From000Check : ∀ j : Fin 34, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 34) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v17864 v21589 v22946 v23318 v22946 v23318 v31368 v31723 v34794 v43772 v38\
      489 v43914 v38489 v43914 v44897 v44937;v09124 v12055 v12866 v13181;v17856 v21577 v22927 \
      v23293 v22923 v23287 v31355 v31705 v34788 v43761 v38468 v43887 v38462 v43880 v44898 v449\
      38;v17860 v21582 v22933 v23300 v22941 v23308 v31362 v31713 v34782 v43754 v38453 v43870 v\
      38475 v43895 v44903 v44943;v18728 v22997 v22990 v27040 v28572 v31469 v38345 v38871 v2856\
      8 v38341 v31464 v38868 v40978 v45164 v45152 v45345;v18733 v23001 v22994 v27042 v28581 v3\
      1471 v38346 v38872 v28575 v38327 v31454 v38854 v40983 v45161 v45147 v45326;v18731 v2300\
      6 v22991 v27041 v28584 v31457 v38328 v38856 v28574 v38342 v31465 v38868 v40981 v45148 v4\
      5151 v45327;v18721 v22971 v22976 v27025 v28542 v31417 v38294 v38837 v28562 v38312 v3143\
      3 v38854 v40968 v45138 v45155 v45307;v18719 v22979 v22968 v27024 v28566 v31436 v38313 v3\
      8855 v28538 v38293 v31414 v38836 v40966 v45156 v45137 v45306;v19750 v23362 v27100 v3107\
      7 v29253 v31843 v38950 v39119 v35277 v43967 v39255 v44224 v41557 v45243 v45451 v45542;v1\
      9755 v23358 v27105 v31076 v29247 v31818 v38926 v39065 v35286 v43964 v39262 v44223 v4156\
      7 v45180 v45414 v45477;v19757 v23365 v27109 v31078 v29262 v31845 v38953 v39118 v35281 v4\
      3953 v39237 v44204 v41581 v45237 v45448 v45541;v19759 v23369 v27114 v31079 v29265 v3183\
      1 v38935 v39075 v35289 v43971 v39265 v44224 v41583 v45222 v45429 v45510;v19735 v23338 v2\
      7070 v31034 v29213 v31780 v38917 v39042 v35272 v43940 v39220 v44204 v41565 v45203 v4541\
      8 v45489;v19741 v23345 v27079 v31044 v29240 v31801 v38936 v39099 v35256 v43929 v39199 v4\
      4183 v41573 v45253 v45438 v45543;v17342 v19641 v19641 v20981 v25364 v29005 v32645 v3323\
      4 v25364 v32645 v29005 v33234 v35251 v39192 v39192 v40416;v17343 v19640 v19642 v20980 v2\
      5363 v29004 v32643 v33232 v25365 v32644 v29006 v33233 v35252 v39190 v39191 v40415;v1733\
      1 v19618 v19626 v20964 v25367 v29008 v32649 v33235 v25369 v32651 v29010 v33237 v35255 v3\
      9197 v39198 v40418"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v17864/2103546/2103546 v21589/4301526/2351046 v22946/3201645/2310564 v23318/43\
    01625/2351064 v22946/3204516/2510346 v23318/4302516/2531046 v31368/4302615/2531064 v31723/4302\
    615/2531064 v34794/2105364/2104635 v43772/5402136/2435106 v38489/3204651/2610354 v43914/540263\
    1/2635104 v38489/3205146/2410536 v43914/5403126/2453106 v44897/6231504/5312640 v44937/6231504/\
    5312640;v09124/210453/210534 v12055/430251/253104 v12866/431250/523104 v13181/431250/523104;v1\
    7856/2104536/2105346 v21577/4302516/2531046 v22927/3201645/2310564 v23293/4301625/2351064 v229\
    23/3204516/2510346 v23287/4302516/2531046 v31355/4302615/2531064 v31705/4302615/2531064 v34788\
    /2106354/2104653 v43761/5403126/2453106 v38468/3204651/2610354 v43887/5402631/2635104 v38462/3\
    205146/2410536 v43880/5403126/2453106 v44898/6230415/3512460 v44938/6230415/3512460;v17860/210\
    3645/2103564 v21582/4301625/2351064 v22933/3201645/2310564 v23300/4301625/2351064 v22941/32045\
    16/2510346 v23308/4302516/2531046 v31362/4302615/2531064 v31713/4302615/2531064 v34782/2105463\
    /2106435 v43754/5402631/2635104 v38453/3204651/2610354 v43870/5402631/2635104 v38475/3205146/2\
    410536 v43895/5403126/2453106 v44903/6230415/3512460 v44943/6230415/3512460;v18728/2103654/210\
    3654 v22997/1302645/2031564 v22990/3102654/2130654 v27040/3201654/2310654 v28572/1304526/20513\
    46 v31469/2403615/2503164 v38345/3402615/2530164 v38871/3402615/2530164 v28568/3104562/216034\
    5 v38341/4302651/2631054 v31464/4203651/2613054 v38868/4302651/2631054 v40978/2106354/2104653 \
    v45164/1632504/5032641 v45152/6132540/6132540 v45345/5423610/6523104;v18733/2103654/2103654 v2\
    3001/1302645/2031564 v22994/3102654/2130654 v27042/3201654/2310654 v28581/1304526/2051346 v314\
    71/2403615/2503164 v38346/3402615/2530164 v38872/3402615/2530164 v28575/3104562/2160345 v38327\
    /4302651/2631054 v31454/4203651/2613054 v38854/5312640/6231504 v40983/1206345/2014563 v45161/1\
    632504/5032641 v45147/5423610/6523104 v45326/5423610/6523104;v18731/2103654/2103654 v23006/130\
    2645/2031564 v22991/3102654/2130654 v27041/3201654/2310654 v28584/1304526/2051346 v31457/24036\
    15/2503164 v38328/3402615/2530164 v38856/3512604/5230614 v28574/3104562/2160345 v38342/4302651\
    /2631054 v31465/4203651/2613054 v38868/5312640/6231504 v40981/2106354/2104653 v45148/4523601/5\
    623014 v45151/6132540/6132540 v45327/4523601/5623014;v18721/1203645/2013564 v22971/1302645/203\
    1564 v22976/3102654/2130654 v27025/2301645/2301564 v28542/1304526/2051346 v31417/2403615/25031\
    64 v38294/3402615/2530164 v38837/3402615/2530164 v28562/3104562/2160345 v38312/4302651/263105\
    4 v31433/4203651/2613054 v38854/4302651/2631054 v40968/1206345/2014563 v45138/4523601/5623014 \
    v45155/6132540/6132540 v45307/4523601/5623014;v18719/2103654/2103654 v22979/1302645/2031564 v2\
    2968/3102654/2130654 v27024/3201654/2310654 v28566/1304526/2051346 v31436/2403615/2503164 v383\
    13/3402615/2530164 v38855/3402615/2530164 v28538/3104562/2160345 v38293/4302651/2631054 v31414\
    /4203651/2613054 v38836/4302651/2631054 v40966/2106354/2104653 v45156/4523601/5623014 v45137/5\
    423610/6523104 v45306/5423610/6523104;v19750/1203645/2013564 v23362/1402635/2035164 v27100/130\
    2645/2031564 v31077/2401635/2305164 v29253/1304526/2051346 v31843/2403615/2503164 v38950/24036\
    15/2503164 v39119/3512604/5230614 v35277/1205463/2016435 v43967/2503641/2603514 v39255/2304651\
    /2601354 v44224/3502641/2630514 v41557/0315246/0241536 v45243/1632504/5032641 v45451/2641503/5\
    306241 v45542/2641503/5306241;v19755/1204635/2015364 v23358/1403625/2053164 v27105/1302645/203\
    1564 v31076/2401635/2305164 v29247/1304526/2051346 v31818/2403615/2503164 v38926/3512604/52306\
    14 v39065/3512604/5230614 v35286/1206453/2016453 v43964/2504631/2605314 v39262/2304651/260135\
    4 v44223/3502641/2630514 v41567/0315246/0241536 v45180/1632504/5032641 v45414/2641503/5306241 \
    v45477/2641503/5306241;v19757/1203645/2013564 v23365/1402635/2035164 v27109/1302645/2031564 v3\
    1078/2401635/2305164 v29262/1304526/2051346 v31845/2403615/2503164 v38953/3512604/5230614 v391\
    18/3512604/5230614 v35281/1205463/2016435 v43953/2503641/2603514 v39237/2304651/2601354 v44204\
    /4512630/6235014 v41581/0315246/0241536 v45237/1632504/5032641 v45448/4523601/5623014 v45541/2\
    641503/5306241;v19759/1203645/2013564 v23369/1402635/2035164 v27114/1302645/2031564 v31079/240\
    1635/2305164 v29265/1304526/2051346 v31831/2403615/2503164 v38935/3512604/5230614 v39075/35126\
    04/5230614 v35289/1205463/2016435 v43971/2503641/2603514 v39265/2304651/2601354 v44224/4512630\
    /6235014 v41583/1206345/2014563 v45222/1632504/5032641 v45429/4523601/5623014 v45510/2641503/5\
    306241;v19735/1204635/2015364 v23338/1403625/2053164 v27070/1302645/2031564 v31034/2401635/230\
    5164 v29213/1304526/2051346 v31780/2403615/2503164 v38917/3512604/5230614 v39042/3512604/52306\
    14 v35272/1206453/2016453 v43940/2504631/2605314 v39220/2304651/2601354 v44204/3502641/263051\
    4 v41565/1206345/2014563 v45203/1632504/5032641 v45418/4523601/5623014 v45489/2641503/5306241;\
    v19741/1203645/2013564 v23345/1402635/2035164 v27079/1302645/2031564 v31044/2401635/2305164 v2\
    9240/1304526/2051346 v31801/2403615/2503164 v38936/2403615/2503164 v39099/3512604/5230614 v352\
    56/1205463/2016435 v43929/2503641/2603514 v39199/2304651/2601354 v44183/3502641/2630514 v41573\
    /1206345/2014563 v45253/1632504/5032641 v45438/4523601/5623014 v45543/2641503/5306241;v17342/3\
    102645/2130564 v19641/4102635/2135064 v19641/4102653/2136054 v20981/5201634/2315604 v25364/501\
    2436/1235406 v29005/5012436/1235406 v32645/6021435/1325460 v33234/6120435/3125460 v25364/50124\
    63/1236405 v32645/6021453/1326450 v29005/5012463/1236405 v33234/6120453/3126450 v35251/4013256\
    /1243056 v39192/6021345/1324560 v39192/6021354/1324650 v40416/6120345/3124560;v17343/3102645/2\
    130564 v19640/4102635/2135064 v19642/4102653/2136054 v20980/5201634/2315604 v25363/5012436/123\
    5406 v29004/5012436/1235406 v32643/6021435/1325460 v33232/6120435/3125460 v25365/5012463/12364\
    05 v32644/6021453/1326450 v29006/5012463/1236405 v33233/6120453/3126450 v35252/4013256/124305\
    6 v39190/6021345/1324560 v39191/6021354/1324650 v40415/6120345/3124560;v17331/3102645/2130564 \
    v19618/4102635/2135064 v19626/4102653/2136054 v20964/5201634/2315604 v25367/5012436/1235406 v2\
    9008/4103526/2153046 v32649/6021435/1325460 v33235/6120435/3125460 v25369/5012463/1236405 v326\
    51/6021453/1326450 v29010/5012463/1236405 v33237/6120453/3126450 v35255/4013256/1243056 v39197\
    /6021345/1324560 v39198/6021354/1324650 v40418/6120345/3124560"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1 = true

theorem Row016From000Slice0 : ∀ j : Fin (indexSliceWidth 18 (0 : Fin ((18 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) j)) := by
  decide +kernel

theorem Row016From000Slice1 : ∀ j : Fin (indexSliceWidth 18 (1 : Fin ((18 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) j)) := by
  decide +kernel

theorem Row016From000Tail : ∀ j : Fin 18, Row016From000Claim (indexAfter (n := 34) 16 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row016From000Slice0
  · exact Row016From000Slice1

theorem Row016From000Check : ∀ j : Fin 34, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 34) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v03236 v03482;v09098 v12029 v12853 v13168;v09104 v12035 v12859 v13174;v1\
      0292 v13490 v13490 v14625;v10306 v13497 v13518 v14632;v10306 v13518 v13497 v14632;v1028\
      7 v13471 v13478 v14620;v10287 v13478 v13471 v14620;v11100 v13912 v14755 v14991;v11147 v1\
      3865 v14743 v14977;v11181 v13944 v14748 v14984;v11228 v14004 v14769 v15005;v11207 v1397\
      6 v14762 v14998;v11214 v13983 v14776 v15012;v07766 v10590 v10590 v11330;v07799 v10499 v1\
      0548 v11324;v07833 v10646 v10653 v11337"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v03236/23401/34012 v03482/23401/34012;v09098/120345/201345 v12029/340125/2340\
    15 v12853/341025/324015 v13168/341025/324015;v09104/120345/201345 v12035/340125/234015 v12859/\
    341025/324015 v13174/341025/324015;v10292/210354/210354 v13490/130245/203145 v13490/310254/213\
    054 v14625/231045/320145;v10306/120345/201345 v13497/130245/203145 v13518/310254/213054 v14632\
    /231045/320145;v10306/210354/210354 v13518/130245/203145 v13497/310254/213054 v14632/321054/32\
    1054;v10287/120345/201345 v13471/130245/203145 v13478/310254/213054 v14620/231045/320145;v1028\
    7/210354/210354 v13478/130245/203145 v13471/310254/213054 v14620/321054/321054;v11100/021345/0\
    21345 v13912/041235/023415 v14755/153024/304251 v14991/153024/304251;v11147/021435/021435 v138\
    65/041325/024315 v14743/153024/304251 v14977/153024/304251;v11181/021345/021345 v13944/041235/\
    023415 v14748/153024/304251 v14984/153024/304251;v11228/021345/021345 v14004/041235/023415 v14\
    769/153024/304251 v15005/153024/304251;v11207/021345/021345 v13976/041235/023415 v14762/153024\
    /304251 v14998/153024/304251;v11214/021345/021345 v13983/041235/023415 v14776/153024/304251 v1\
    5012/153024/304251;v07766/301245/123045 v10590/502134/132450 v10590/502143/132540 v11330/51203\
    4/312450;v07799/301245/123045 v10499/502134/132450 v10548/502143/132540 v11324/512034/312450;v\
    07833/301245/123045 v10646/502134/132450 v10653/502143/132540 v11337/512034/312450"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1 = true

theorem Row017From000Slice0 : ∀ j : Fin (indexSliceWidth 17 (0 : Fin ((17 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) j)) := by
  decide +kernel

theorem Row017From000Slice1 : ∀ j : Fin (indexSliceWidth 17 (1 : Fin ((17 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) / 16)) j)) := by
  decide +kernel

theorem Row017From000Tail : ∀ j : Fin 17, Row017From000Claim (indexAfter (n := 34) 17 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row017From000Slice0
  · exact Row017From000Slice1

theorem Row017From000Check : ∀ j : Fin 34, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 34) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v17852 v21573 v22917 v23281 v22917 v23281 v31350 v31699 v34785 v43757 v3845\
    6 v43874 v38456 v43874 v44907 v44947;v17853 v21574 v22918 v23282 v22926 v23291 v31352 v31701 v\
    34780 v43750 v38447 v43864 v38464 v43883 v44911 v44951;v18712 v22960 v22960 v27019 v28546 v314\
    25 v38306 v38848 v28546 v38306 v31425 v38848 v40972 v45163 v45163 v45339;v18714 v22961 v22964 \
    v27020 v28548 v31426 v38307 v38849 v28549 v38301 v31422 v38843 v40973 v45160 v45145 v45324;v18\
    714 v22964 v22961 v27020 v28549 v31422 v38301 v38843 v28548 v38307 v31426 v38849 v40973 v4514\
    5 v45160 v45324;v18710 v22956 v22957 v27015 v28534 v31408 v38288 v38833 v28545 v38299 v31419 v\
    38840 v40963 v45135 v45153 v45304;v18710 v22957 v22956 v27015 v28545 v31419 v38299 v38840 v285\
    34 v38288 v31408 v38833 v40963 v45153 v45135 v45304;v19730 v23334 v27057 v31026 v29218 v31789 \
    v38925 v39094 v35267 v43937 v39207 v44196 v41552 v45242 v45447 v45536;v19732 v23333 v27058 v31\
    025 v29217 v31784 v38921 v39060 v35270 v43936 v39209 v44195 v41562 v45179 v45413 v45476;v1973\
    3 v23335 v27059 v31027 v29220 v31790 v38926 v39093 v35268 v43933 v39204 v44190 v41577 v45236 v\
    45446 v45535;v19735 v23338 v27062 v31028 v29221 v31786 v38922 v39070 v35272 v43940 v39211 v441\
    97 v41578 v45221 v45426 v45509;v19727 v23329 v27053 v31018 v29204 v31770 v38912 v39037 v35266 \
    v43931 v39202 v44187 v41560 v45202 v45415 v45488;v19728 v23330 v27054 v31019 v29216 v31782 v38\
    919 v39088 v35252 v43922 v39190 v44179 v41569 v45249 v45435 v45537;v17325 v19611 v19611 v2096\
    0 v25376 v29018 v32673 v33245 v25376 v32673 v29018 v33245 v35261 v39223 v39223 v40424;v17326 v\
    19610 v19612 v20959 v25375 v29017 v32656 v33243 v25377 v32665 v29019 v33244 v35268 v39204 v392\
    14 v40423;v17322 v19606 v19607 v20954 v25363 v29004 v32683 v33246 v25374 v32685 v29016 v33248 \
    v35280 v39235 v39236 v40426"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v17852/1203546/2013546 v21573/3401526/2350146 v22917/2301645/2301564 v23281/\
    3401625/2350164 v22917/2304516/2501346 v23281/3402516/2530146 v31350/3402615/2530164 v31699/34\
    02615/2530164 v34785/1205364/2014635 v43757/4502136/2435016 v38456/2304651/2601354 v43874/4502\
    631/2635014 v38456/2305146/2401536 v43874/4503126/2453016 v44907/2631504/5302641 v44947/263150\
    4/5302641;v17853/1203645/2013564 v21574/3401625/2350164 v22918/2301645/2301564 v23282/3401625/\
    2350164 v22926/2304516/2501346 v23291/3402516/2530146 v31352/3401526/2350146 v31701/3401526/23\
    50146 v34780/1205463/2016435 v43750/4502631/2635014 v38447/2304651/2601354 v43864/4502631/2635\
    014 v38464/2305146/2401536 v43883/4503126/2453016 v44911/2630415/3502461 v44951/2630415/350246\
    1;v18712/2103654/2103654 v22960/1302645/2031564 v22960/3102654/2130654 v27019/3201654/2310654 \
    v28546/1304526/2051346 v31425/2403615/2503164 v38306/3402615/2530164 v38848/3402615/2530164 v2\
    8546/3104562/2160345 v38306/4302651/2631054 v31425/4203651/2613054 v38848/4302651/2631054 v409\
    72/2106354/2104653 v45163/1632504/5032641 v45163/6132540/6132540 v45339/4523601/5623014;v18714\
    /1203645/2013564 v22961/1302645/2031564 v22964/3102654/2130654 v27020/2301645/2301564 v28548/1\
    304526/2051346 v31426/2403615/2503164 v38307/3402615/2530164 v38849/3402615/2530164 v28549/310\
    4562/2160345 v38301/4302651/2631054 v31422/4203651/2613054 v38843/4302651/2631054 v40973/12063\
    45/2014563 v45160/1632504/5032641 v45145/5423610/6523104 v45324/5423610/6523104;v18714/2103654\
    /2103654 v22964/1302645/2031564 v22961/3102654/2130654 v27020/3201654/2310654 v28549/1304526/2\
    051346 v31422/2403615/2503164 v38301/3402615/2530164 v38843/3402615/2530164 v28548/3104562/216\
    0345 v38307/4302651/2631054 v31426/4203651/2613054 v38849/4302651/2631054 v40973/2106354/21046\
    53 v45145/4523601/5623014 v45160/6132540/6132540 v45324/4523601/5623014;v18710/1203645/201356\
    4 v22956/1302645/2031564 v22957/3102654/2130654 v27015/2301645/2301564 v28534/1304526/2051346 \
    v31408/2403615/2503164 v38288/3402615/2530164 v38833/3402615/2530164 v28545/3104562/2160345 v3\
    8299/4302651/2631054 v31419/4203651/2613054 v38840/4302651/2631054 v40963/1206345/2014563 v451\
    35/4523601/5623014 v45153/5423610/6523104 v45304/4523601/5623014;v18710/2103654/2103654 v22957\
    /1302645/2031564 v22956/3102654/2130654 v27015/3201654/2310654 v28545/1304526/2051346 v31419/2\
    403615/2503164 v38299/3402615/2530164 v38840/3402615/2530164 v28534/3104562/2160345 v38288/430\
    2651/2631054 v31408/4203651/2613054 v38833/4302651/2631054 v40963/2106354/2104653 v45153/45236\
    01/5623014 v45135/5423610/6523104 v45304/5423610/6523104;v19730/1203645/2013564 v23334/1402635\
    /2035164 v27057/1302645/2031564 v31026/2401635/2305164 v29218/1304526/2051346 v31789/2403615/2\
    503164 v38925/2403615/2503164 v39094/3512604/5230614 v35267/1205463/2016435 v43937/2503641/260\
    3514 v39207/2304651/2601354 v44196/3502641/2630514 v41552/0315246/0241536 v45242/1632504/50326\
    41 v45447/2641503/5306241 v45536/2641503/5306241;v19732/1203645/2013564 v23333/1402635/203516\
    4 v27058/1302645/2031564 v31025/2401635/2305164 v29217/1304526/2051346 v31784/2403615/2503164 \
    v38921/3512604/5230614 v39060/3512604/5230614 v35270/1205463/2016435 v43936/2503641/2603514 v3\
    9209/2304651/2601354 v44195/3502641/2630514 v41562/0315246/0241536 v45179/1632504/5032641 v454\
    13/2641503/5306241 v45476/2641503/5306241;v19733/1203645/2013564 v23335/1402635/2035164 v27059\
    /1302645/2031564 v31027/2401635/2305164 v29220/1304526/2051346 v31790/2403615/2503164 v38926/2\
    403615/2503164 v39093/3512604/5230614 v35268/1205463/2016435 v43933/2503641/2603514 v39204/230\
    4651/2601354 v44190/3502641/2630514 v41577/1206345/2014563 v45236/1632504/5032641 v45446/26415\
    03/5306241 v45535/2641503/5306241;v19735/1203645/2013564 v23338/1402635/2035164 v27062/1302645\
    /2031564 v31028/2401635/2305164 v29221/1304526/2051346 v31786/2403615/2503164 v38922/2403615/2\
    503164 v39070/3512604/5230614 v35272/1205463/2016435 v43940/2503641/2603514 v39211/2304651/260\
    1354 v44197/3502641/2630514 v41578/1206345/2014563 v45221/1632504/5032641 v45426/4523601/56230\
    14 v45509/2641503/5306241;v19727/1203645/2013564 v23329/1402635/2035164 v27053/1302645/203156\
    4 v31018/2401635/2305164 v29204/1304526/2051346 v31770/2403615/2503164 v38912/2403615/2503164 \
    v39037/3512604/5230614 v35266/1205463/2016435 v43931/2503641/2603514 v39202/2304651/2601354 v4\
    4187/3502641/2630514 v41560/1206345/2014563 v45202/1632504/5032641 v45415/4523601/5623014 v454\
    88/2641503/5306241;v19728/1203645/2013564 v23330/1402635/2035164 v27054/1302645/2031564 v31019\
    /2401635/2305164 v29216/1304526/2051346 v31782/2403615/2503164 v38919/2403615/2503164 v39088/3\
    512604/5230614 v35252/1205463/2016435 v43922/2503641/2603514 v39190/2304651/2601354 v44179/350\
    2641/2630514 v41569/1206345/2014563 v45249/1632504/5032641 v45435/4523601/5623014 v45537/26415\
    03/5306241;v17325/3102645/2130564 v19611/4102635/2135064 v19611/4102653/2136054 v20960/5201634\
    /2315604 v25376/4103526/2153046 v29018/4103526/2153046 v32673/6021435/1325460 v33245/6120435/3\
    125460 v25376/4103562/2163045 v32673/6021453/1326450 v29018/4103562/2163045 v33245/6120453/312\
    6450 v35261/4013256/1243056 v39223/6021345/1324560 v39223/6021354/1324650 v40424/6120345/31245\
    60;v17326/3102645/2130564 v19610/4102635/2135064 v19612/4102653/2136054 v20959/5201634/231560\
    4 v25375/5012436/1235406 v29017/4103526/2153046 v32656/6021435/1325460 v33243/6120435/3125460 \
    v25377/4103562/2163045 v32665/6021453/1326450 v29019/4103562/2163045 v33244/6120453/3126450 v3\
    5268/4013256/1243056 v39204/6021345/1324560 v39214/6021354/1324650 v40423/6120345/3124560;v173\
    22/3102645/2130564 v19606/4102635/2135064 v19607/4102653/2136054 v20954/5201634/2315604 v25363\
    /4103526/2153046 v29004/4103526/2153046 v32683/6021435/1325460 v33246/6120435/3125460 v25374/4\
    103562/2163045 v32685/6021453/1326450 v29016/4103562/2163045 v33248/6120453/3126450 v35280/401\
    3256/1243056 v39235/6021345/1324560 v39236/6021354/1324650 v40426/6120345/3124560"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1 = true

theorem Row018From000Tail : ∀ j : Fin 16, Row018From000Claim (indexAfter (n := 34) 18 j) := by
  decide +kernel

theorem Row018From000Check : ∀ j : Fin 34, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 34) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v17858 v21580 v22932 v23298 v22932 v23298 v31359 v31709 v34779 v43751 v3844\
    9 v43866 v38449 v43866 v44923 v44963;v18724 v22984 v22984 v27034 v28554 v31442 v38323 v38864 v\
    28554 v38323 v31442 v38864 v40957 v45165 v45165 v45342;v18726 v22985 v22988 v27035 v28556 v314\
    43 v38324 v38865 v28557 v38318 v31439 v38853 v40958 v45161 v45146 v45325;v18726 v22988 v22985 \
    v27035 v28557 v31439 v38318 v38853 v28556 v38324 v31443 v38865 v40958 v45146 v45161 v45325;v18\
    717 v22967 v22975 v27023 v28535 v31410 v38290 v38835 v28553 v38309 v31429 v38851 v40955 v4513\
    6 v45154 v45305;v18717 v22975 v22967 v27023 v28553 v31429 v38309 v38851 v28535 v38290 v31410 v\
    38835 v40955 v45154 v45136 v45305;v19743 v23348 v27084 v31056 v29227 v31808 v38941 v39107 v352\
    60 v43945 v39226 v44214 v41550 v45245 v45455 v45554;v19744 v23347 v27085 v31055 v29226 v31803 \
    v38923 v39062 v35262 v43944 v39228 v44213 v41551 v45182 v45419 v45482;v19745 v23349 v27086 v31\
    057 v29229 v31809 v38942 v39106 v35261 v43942 v39223 v44201 v41552 v45239 v45447 v45550;v1974\
    6 v23351 v27089 v31058 v29230 v31805 v38932 v39072 v35263 v43947 v39230 v44215 v41554 v45224 v\
    45427 v45515;v19729 v23331 v27065 v31031 v29205 v31772 v38914 v39039 v35259 v43932 v39213 v441\
    99 v41547 v45205 v45416 v45494;v19737 v23340 v27074 v31041 v29225 v31793 v38930 v39096 v35251 \
    v43923 v39192 v44181 v41548 v45257 v45436 v45557;v17338 v19635 v19635 v20976 v25382 v29025 v32\
    677 v33292 v25382 v32677 v29025 v33292 v35260 v39226 v39226 v40454;v17339 v19634 v19636 v2097\
    5 v25376 v29018 v32660 v33281 v25383 v32669 v29026 v33287 v35267 v39207 v39217 v40448;v17330 v\
    19617 v19625 v20963 v25364 v29005 v32699 v33296 v25381 v32703 v29024 v33300 v35276 v39253 v392\
    54 v40458"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v17858/1203546/2013546 v21580/3401526/2350146 v22932/2301645/2301564 v23298\
    /3401625/2350164 v22932/2304516/2501346 v23298/3402516/2530146 v31359/3402615/2530164 v31709/3\
    402615/2530164 v34779/1205364/2014635 v43751/4502136/2435016 v38449/2304651/2601354 v43866/450\
    2631/2635014 v38449/2305146/2401536 v43866/4503126/2453016 v44923/2631504/5302641 v44963/26315\
    04/5302641;v18724/2103654/2103654 v22984/1302645/2031564 v22984/3102654/2130654 v27034/3201654\
    /2310654 v28554/1304526/2051346 v31442/2403615/2503164 v38323/3402615/2530164 v38864/3402615/2\
    530164 v28554/3104562/2160345 v38323/4302651/2631054 v31442/4203651/2613054 v38864/4302651/263\
    1054 v40957/2106354/2104653 v45165/1632504/5032641 v45165/6132540/6132540 v45342/4523601/56230\
    14;v18726/1203645/2013564 v22985/1302645/2031564 v22988/3102654/2130654 v27035/2301645/230156\
    4 v28556/1304526/2051346 v31443/2403615/2503164 v38324/3402615/2530164 v38865/3402615/2530164 \
    v28557/3104562/2160345 v38318/4302651/2631054 v31439/4203651/2613054 v38853/5312640/6231504 v4\
    0958/1206345/2014563 v45161/4523601/5623014 v45146/5423610/6523104 v45325/5423610/6523104;v187\
    26/2103654/2103654 v22988/1302645/2031564 v22985/3102654/2130654 v27035/3201654/2310654 v28557\
    /1304526/2051346 v31439/2403615/2503164 v38318/3402615/2530164 v38853/3512604/5230614 v28556/3\
    104562/2160345 v38324/4302651/2631054 v31443/4203651/2613054 v38865/4302651/2631054 v40958/210\
    6354/2104653 v45146/4523601/5623014 v45161/5423610/6523104 v45325/4523601/5623014;v18717/12036\
    45/2013564 v22967/1302645/2031564 v22975/3102654/2130654 v27023/2301645/2301564 v28535/1304526\
    /2051346 v31410/2403615/2503164 v38290/3402615/2530164 v38835/3402615/2530164 v28553/3104562/2\
    160345 v38309/4302651/2631054 v31429/4203651/2613054 v38851/4302651/2631054 v40955/1206345/201\
    4563 v45136/4523601/5623014 v45154/5423610/6523104 v45305/4523601/5623014;v18717/2103654/21036\
    54 v22975/1302645/2031564 v22967/3102654/2130654 v27023/3201654/2310654 v28553/1304526/205134\
    6 v31429/2403615/2503164 v38309/3402615/2530164 v38851/3402615/2530164 v28535/3104562/2160345 \
    v38290/4302651/2631054 v31410/4203651/2613054 v38835/4302651/2631054 v40955/2106354/2104653 v4\
    5154/4523601/5623014 v45136/5423610/6523104 v45305/5423610/6523104;v19743/1203645/2013564 v233\
    48/1402635/2035164 v27084/1302645/2031564 v31056/2401635/2305164 v29227/1304526/2051346 v31808\
    /2403615/2503164 v38941/2403615/2503164 v39107/3512604/5230614 v35260/1205463/2016435 v43945/2\
    503641/2603514 v39226/2304651/2601354 v44214/3502641/2630514 v41550/1206345/2014563 v45245/163\
    2504/5032641 v45455/2641503/5306241 v45554/2641503/5306241;v19744/1204635/2015364 v23347/14036\
    25/2053164 v27085/1302645/2031564 v31055/2401635/2305164 v29226/1304526/2051346 v31803/2403615\
    /2503164 v38923/3512604/5230614 v39062/3512604/5230614 v35262/1206453/2016453 v43944/2504631/2\
    605314 v39228/2304651/2601354 v44213/3502641/2630514 v41551/1206345/2014563 v45182/1632504/503\
    2641 v45419/2641503/5306241 v45482/2641503/5306241;v19745/1203645/2013564 v23349/1402635/20351\
    64 v27086/1302645/2031564 v31057/2401635/2305164 v29229/1304526/2051346 v31809/2403615/250316\
    4 v38942/2403615/2503164 v39106/3512604/5230614 v35261/1205463/2016435 v43942/2503641/2603514 \
    v39223/2304651/2601354 v44201/4512630/6235014 v41552/1206345/2014563 v45239/1632504/5032641 v4\
    5447/4523601/5623014 v45550/2641503/5306241;v19746/1204635/2015364 v23351/1403625/2053164 v270\
    89/1302645/2031564 v31058/2401635/2305164 v29230/1304526/2051346 v31805/2403615/2503164 v38932\
    /3512604/5230614 v39072/3512604/5230614 v35263/1206453/2016453 v43947/2504631/2605314 v39230/2\
    304651/2601354 v44215/3502641/2630514 v41554/1206345/2014563 v45224/1632504/5032641 v45427/452\
    3601/5623014 v45515/2641503/5306241;v19729/1204635/2015364 v23331/1403625/2053164 v27065/13026\
    45/2031564 v31031/2401635/2305164 v29205/1304526/2051346 v31772/2403615/2503164 v38914/2403615\
    /2503164 v39039/3512604/5230614 v35259/1206453/2016453 v43932/2504631/2605314 v39213/2304651/2\
    601354 v44199/3502641/2630514 v41547/1206345/2014563 v45205/1632504/5032641 v45416/4523601/562\
    3014 v45494/2641503/5306241;v19737/1203645/2013564 v23340/1402635/2035164 v27074/1302645/20315\
    64 v31041/2401635/2305164 v29225/1304526/2051346 v31793/2403615/2503164 v38930/2403615/250316\
    4 v39096/3512604/5230614 v35251/1205463/2016435 v43923/2503641/2603514 v39192/2304651/2601354 \
    v44181/3502641/2630514 v41548/1206345/2014563 v45257/1632504/5032641 v45436/4523601/5623014 v4\
    5557/2641503/5306241;v17338/3102645/2130564 v19635/4102635/2135064 v19635/4102653/2136054 v209\
    76/5201634/2315604 v25382/5012436/1235406 v29025/4103526/2153046 v32677/6021435/1325460 v33292\
    /6120435/3125460 v25382/4103562/2163045 v32677/6021453/1326450 v29025/4103562/2163045 v33292/6\
    120453/3126450 v35260/4013256/1243056 v39226/6021345/1324560 v39226/6021354/1324650 v40454/612\
    0345/3124560;v17339/3102645/2130564 v19634/4102635/2135064 v19636/4102653/2136054 v20975/52016\
    34/2315604 v25376/5012436/1235406 v29018/5012436/1235406 v32660/6021435/1325460 v33281/6120435\
    /3125460 v25383/4103562/2163045 v32669/6021453/1326450 v29026/4103562/2163045 v33287/6120453/3\
    126450 v35267/4013256/1243056 v39207/6021345/1324560 v39217/6021354/1324650 v40448/6120345/312\
    4560;v17330/3102645/2130564 v19617/4102635/2135064 v19625/4102653/2136054 v20963/5201634/23156\
    04 v25364/4103526/2153046 v29005/4103526/2153046 v32699/6021435/1325460 v33296/6120435/312546\
    0 v25381/4103562/2163045 v32703/6021453/1326450 v29024/4103562/2163045 v33300/6120453/3126450 \
    v35276/4013256/1243056 v39253/6021345/1324560 v39254/6021354/1324650 v40458/6120345/3124560"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1 = true

theorem Row019From000Tail : ∀ j : Fin 15, Row019From000Claim (indexAfter (n := 34) 19 j) := by
  decide +kernel

theorem Row019From000Check : ∀ j : Fin 34, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 34) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v19947 v23791 v27952 v33412 v27952 v33412 v41121 v41907 v23791 v44819 v334\
    12 v45158 v33412 v45158 v41907 v46393;v19948 v23792 v27953 v33413 v27954 v33414 v41122 v41908 \
    v23793 v44814 v33415 v45151 v33418 v45159 v41912 v46392;v19948 v23793 v27954 v33418 v27953 v33\
    415 v41122 v41912 v23792 v44814 v33414 v45159 v33413 v45151 v41908 v46392;v19943 v23779 v2794\
    6 v33388 v27938 v33378 v41123 v41909 v23786 v44808 v33405 v45143 v33397 v45133 v41910 v46385;v\
    19943 v23786 v27938 v33397 v27946 v33405 v41123 v41910 v23779 v44808 v33378 v45133 v33388 v451\
    43 v41909 v46385;v20486 v23965 v29988 v34038 v29385 v33944 v41198 v41939 v32878 v44913 v41236 \
    v45420 v39478 v45320 v46388 v46442;v20487 v23957 v29989 v34027 v29386 v33933 v41187 v41926 v32\
    882 v44906 v41237 v45410 v39482 v45310 v46367 v46401;v20488 v23966 v29990 v34039 v29388 v3394\
    6 v41199 v41933 v32881 v44895 v41229 v45409 v39483 v45321 v46374 v46428;v20489 v23970 v29998 v\
    34048 v29389 v33951 v41205 v41943 v32879 v44917 v41242 v45430 v39479 v45327 v46389 v46423;v204\
    66 v23960 v29993 v34042 v29351 v33937 v41201 v41941 v32865 v44908 v41212 v45424 v39451 v45313 \
    v46377 v46413;v20480 v23968 v29994 v34043 v29378 v33949 v41203 v41946 v32856 v44899 v41191 v45\
    422 v39461 v45323 v46368 v46444;v17542 v25438 v25438 v35202 v20471 v29368 v32871 v39469 v2047\
    1 v32871 v29368 v39469 v21282 v34059 v34059 v40645;v17543 v25430 v25439 v35203 v20464 v29349 v\
    32864 v39450 v20472 v32855 v29369 v39460 v21277 v34029 v34050 v40636;v17545 v25432 v25441 v352\
    05 v20474 v29371 v32876 v39474 v20475 v32875 v29373 v39475 v21285 v34064 v34066 v40648"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v19947/2105364/2104635 v23791/1203546/2013546 v27952/2104563/2106345 v3341\
    2/1302645/2031564 v27952/2106345/2104563 v33412/1304526/2051346 v41121/0412536/0235146 v41907/\
    0413625/0253164 v23791/2105364/2104635 v44819/1304256/2041356 v33412/3105462/2160435 v45158/14\
    03652/2063154 v33412/3106254/2140653 v45158/4106325/2154063 v41907/4015263/1246035 v46393/2650\
    314/3504621;v19948/1204635/2015364 v23792/1203645/2013564 v27953/1203654/2013654 v33413/130264\
    5/2031564 v27954/1205436/2015436 v33414/1304526/2051346 v41122/0413625/0253164 v41908/0523614/\
    0523614 v23793/2105463/2106435 v44814/1304652/2061354 v33415/3105462/2160435 v45151/1403652/20\
    63154 v33418/3106254/2140653 v45159/1405236/2045136 v41912/4016352/1264053 v46392/6254130/6415\
    320;v19948/2106354/2104653 v23793/1204536/2015346 v27954/2104563/2106345 v33418/1302645/203156\
    4 v27953/2106345/2104563 v33415/1304526/2051346 v41122/4016352/1264053 v41912/0413625/0253164 \
    v23792/2106354/2104653 v44814/3106425/2150463 v33414/3105462/2160435 v45159/4102563/2136045 v3\
    3413/3106254/2140653 v45151/4106325/2154063 v41908/4016352/1264053 v46392/2651403/5306421;v199\
    43/1204536/2015346 v23779/1204536/2015346 v27946/1203654/2013654 v33388/1302645/2031564 v27938\
    /1205436/2015436 v33378/1304526/2051346 v41123/0413625/0253164 v41909/0413625/0253164 v23786/2\
    106354/2104653 v44808/3106425/2150463 v33405/3105462/2160435 v45143/1403652/2063154 v33397/310\
    6254/2140653 v45133/4106325/2154063 v41910/4016352/1264053 v46385/2651403/5306421;v19943/21054\
    63/2106435 v23786/1203645/2013564 v27938/2104563/2106345 v33397/1302645/2031564 v27946/2106345\
    /2104563 v33405/1304526/2051346 v41123/4016352/1264053 v41910/0413625/0253164 v23779/2105463/2\
    106435 v44808/1304652/2061354 v33378/3105462/2160435 v45133/1403652/2063154 v33388/3106254/214\
    0653 v45143/4106325/2154063 v41909/4016352/1264053 v46385/6254130/6415320;v20486/1204536/20153\
    46 v23965/0413526/0253146 v29988/0312645/0231564 v34038/0412635/0235164 v29385/1205436/201543\
    6 v33944/0413526/0253146 v41198/0413625/0253164 v41939/0523614/0523614 v32878/2106354/2104653 \
    v44913/0514236/0245316 v41236/1304652/2061354 v45420/0513642/0263514 v39478/2106345/2104563 v4\
    5320/0514236/0245316 v46388/0632514/0532641 v46442/1642503/5036241;v20487/1204536/2015346 v239\
    57/0413526/0253146 v29989/0312645/0231564 v34027/0412635/0235164 v29386/1205436/2015436 v33933\
    /0413526/0253146 v41187/0413625/0253164 v41926/0523614/0523614 v32882/2106354/2104653 v44906/0\
    514236/0245316 v41237/1304652/2061354 v45410/0631524/0352641 v39482/2106345/2104563 v45310/051\
    4236/0245316 v46367/0632514/0532641 v46401/1642503/5036241;v20488/1204635/2015364 v23966/04136\
    25/0253164 v29990/0312645/0231564 v34039/0412635/0235164 v29388/1205436/2015436 v33946/0413526\
    /0253146 v41199/0413625/0253164 v41933/0523614/0523614 v32881/2106453/2106453 v44895/0514632/0\
    265314 v41229/1304652/2061354 v45409/0513642/0263514 v39483/2106345/2104563 v45321/0514236/024\
    5316 v46374/0632514/0532641 v46428/1642503/5036241;v20489/1204536/2015346 v23970/0413526/02531\
    46 v29998/0312645/0231564 v34048/0412635/0235164 v29389/1205436/2015436 v33951/0413526/025314\
    6 v41205/0413625/0253164 v41943/0523614/0523614 v32879/2106354/2104653 v44917/0514236/0245316 \
    v41242/1304652/2061354 v45430/0513642/0263514 v39479/2106345/2104563 v45327/0514236/0245316 v4\
    6389/0632514/0532641 v46423/1642503/5036241;v20466/1204536/2015346 v23960/1304526/2051346 v299\
    93/0312645/0231564 v34042/0412635/0235164 v29351/1205436/2015436 v33937/1304526/2051346 v41201\
    /0413625/0253164 v41941/0523614/0523614 v32865/2106354/2104653 v44908/1405236/2045136 v41212/1\
    304652/2061354 v45424/0513642/0263514 v39451/2106345/2104563 v45313/1405236/2045136 v46377/164\
    2503/5036241 v46413/1642503/5036241;v20480/1204635/2015364 v23968/0413625/0253164 v29994/03126\
    45/0231564 v34043/0412635/0235164 v29378/1205436/2015436 v33949/0413526/0253146 v41203/0413625\
    /0253164 v41946/0523614/0523614 v32856/2106453/2106453 v44899/1405632/2065134 v41191/1304652/2\
    061354 v45422/0513642/0263514 v39461/2106345/2104563 v45323/0514236/0245316 v46368/3206541/261\
    0543 v46444/1642503/5036241;v17542/3014256/1240356 v25438/5013246/1243506 v25438/5013264/12436\
    05 v35202/4012356/1234056 v20471/4015236/1245036 v29368/5014236/1245306 v32871/6023154/142365\
    0 v39469/6023145/1423560 v20471/4015263/1246035 v32871/6023145/1423560 v29368/5014263/1246305 \
    v39469/6023154/1423650 v21282/5016234/1245603 v34059/6024135/1425360 v34059/6024153/1426350 v4\
    0645/6023145/1423560;v17543/3015246/1240536 v25430/5014236/1245306 v25439/5013264/1243605 v352\
    03/4012356/1234056 v20464/4015236/1245036 v29349/5014236/1245306 v32864/6023154/1423650 v39450\
    /6023145/1423560 v20472/4016253/1246053 v32855/6024135/1425360 v29369/5014263/1246305 v39460/6\
    023154/1423650 v21277/5016234/1245603 v34029/6024135/1425360 v34050/6024153/1426350 v40636/602\
    3145/1423560;v17545/3015246/1240536 v25432/2104536/2105346 v25441/5013264/1243605 v35205/40123\
    56/1234056 v20474/4015236/1245036 v29371/5014236/1245306 v32876/6023154/1423650 v39474/6023145\
    /1423560 v20475/4016253/1246053 v32875/6024135/1425360 v29373/5014263/1246305 v39475/6023154/1\
    423650 v21285/5016234/1245603 v34064/6024135/1425360 v34066/6024153/1426350 v40648/6023145/142\
    3560"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1 = true

theorem Row020From000Tail : ∀ j : Fin 14, Row020From000Claim (indexAfter (n := 34) 20 j) := by
  decide +kernel

theorem Row020From000Check : ∀ j : Fin 34, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 34) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v19950 v23796 v27957 v33420 v27957 v33420 v41126 v41908 v23800 v44815 v33\
    433 v45152 v33433 v45152 v41923 v46389;v19951 v23797 v27962 v33429 v27958 v33421 v41133 v4191\
    3 v23797 v44817 v33429 v45166 v33421 v45155 v41913 v46391;v19944 v23780 v27948 v33390 v27939 v\
    33379 v41128 v41911 v23789 v44811 v33411 v45144 v33400 v45137 v41922 v46384;v19946 v23788 v279\
    42 v33399 v27949 v33406 v41130 v41913 v23782 v44809 v33384 v45134 v33391 v45147 v41918 v46382;\
    v20488 v23966 v29991 v34040 v29387 v33945 v41200 v41940 v32881 v44895 v41238 v45421 v39481 v45\
    298 v46380 v46436;v20492 v23958 v30001 v34029 v29393 v33934 v41189 v41926 v32895 v44894 v4124\
    4 v45409 v39500 v45297 v46366 v46400;v20496 v23973 v30009 v34050 v29399 v33955 v41210 v41933 v\
    32894 v44896 v41231 v45410 v39501 v45299 v46373 v46427;v20497 v23977 v30019 v34067 v29400 v339\
    59 v41224 v41944 v32886 v44903 v41253 v45427 v39488 v45307 v46382 v46422;v20468 v23961 v30011 \
    v34061 v29353 v33938 v41220 v41942 v32868 v44898 v41214 v45426 v39454 v45301 v46376 v46412;v20\
    483 v23975 v30004 v34062 v29380 v33957 v41222 v41948 v32860 v44900 v41193 v45428 v39464 v4530\
    3 v46371 v46439;v17546 v25442 v25442 v35207 v20477 v29375 v32874 v39472 v20477 v32874 v29375 v\
    39472 v21288 v34063 v34063 v40646;v17551 v25436 v25446 v35214 v20470 v29356 v32867 v39453 v204\
    85 v32858 v29383 v39463 v21281 v34033 v34054 v40639;v17551 v25436 v25446 v35214 v20494 v29396 \
    v32891 v39495 v20498 v32890 v29405 v39496 v21297 v34090 v34092 v40649"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v19950/1203546/2013546 v23796/1203546/2013546 v27957/1203654/2013654 v334\
    20/1302645/2031564 v27957/1205436/2015436 v33420/1304526/2051346 v41126/0412536/0235146 v41908\
    /0632514/0532641 v23800/2105364/2104635 v44815/1304256/2041356 v33433/3105462/2160435 v45152/1\
    403652/2063154 v33433/3106254/2140653 v45152/1405236/2045136 v41923/5024163/1426305 v46389/625\
    3041/4613520;v19951/2106354/2104653 v23797/1204536/2015346 v27962/2104563/2106345 v33429/13026\
    45/2031564 v27958/2106345/2104563 v33421/1304526/2051346 v41133/0412536/0235146 v41913/0631425\
    /0352461 v23797/2106354/2104653 v44817/1305246/2041536 v33429/3105462/2160435 v45166/1403652/2\
    063154 v33421/3106254/2140653 v45155/4106325/2154063 v41913/6035241/1642530 v46391/2651403/530\
    6421;v19944/1204536/2015346 v23780/1204536/2015346 v27948/1203654/2013654 v33390/1302645/20315\
    64 v27939/1205436/2015436 v33379/1304526/2051346 v41128/0412536/0235146 v41911/0631425/035246\
    1 v23789/2106354/2104653 v44811/3106425/2150463 v33411/3105462/2160435 v45144/1403652/2063154 \
    v33400/3106254/2140653 v45137/4106325/2154063 v41922/5024163/1426305 v46384/2651403/5306421;v1\
    9946/2105463/2106435 v23788/1203645/2013564 v27942/2104563/2106345 v33399/1302645/2031564 v279\
    49/2106345/2104563 v33406/1304526/2051346 v41130/0412536/0235146 v41913/0521436/0325416 v23782\
    /2105463/2106435 v44809/1304652/2061354 v33384/3105462/2160435 v45134/1403652/2063154 v33391/3\
    106254/2140653 v45147/4106325/2154063 v41918/4016352/1264053 v46382/6254130/6415320;v20488/120\
    4536/2015346 v23966/0413526/0253146 v29991/0312645/0231564 v34040/0412635/0235164 v29387/12054\
    36/2015436 v33945/0413526/0253146 v41200/0413625/0253164 v41940/0523614/0523614 v32881/2106354\
    /2104653 v44895/0514236/0245316 v41238/1304652/2061354 v45421/0513642/0263514 v39481/2106345/2\
    104563 v45298/0514236/0245316 v46380/0632514/0532641 v46436/1642503/5036241;v20492/1204536/201\
    5346 v23958/0413526/0253146 v30001/0312645/0231564 v34029/0412635/0235164 v29393/1205436/20154\
    36 v33934/0413526/0253146 v41189/0413625/0253164 v41926/0632514/0532641 v32895/2106354/210465\
    3 v44894/0514236/0245316 v41244/1304652/2061354 v45409/0631524/0352641 v39500/2106345/2104563 \
    v45297/0514236/0245316 v46366/0632514/0532641 v46400/1642503/5036241;v20496/1204536/2015346 v2\
    3973/0413526/0253146 v30009/0312645/0231564 v34050/0412635/0235164 v29399/1205436/2015436 v339\
    55/0413526/0253146 v41210/0413625/0253164 v41933/0632514/0532641 v32894/2106354/2104653 v44896\
    /0514236/0245316 v41231/1304652/2061354 v45410/0513642/0263514 v39501/2106345/2104563 v45299/0\
    514236/0245316 v46373/0632514/0532641 v46427/1642503/5036241;v20497/1204536/2015346 v23977/041\
    3526/0253146 v30019/0312645/0231564 v34067/0412635/0235164 v29400/1205436/2015436 v33959/04135\
    26/0253146 v41224/0413625/0253164 v41944/0632514/0532641 v32886/2106354/2104653 v44903/0514236\
    /0245316 v41253/1304652/2061354 v45427/0631524/0352641 v39488/2106345/2104563 v45307/0514236/0\
    245316 v46382/0632514/0532641 v46422/1642503/5036241;v20468/1204536/2015346 v23961/1304526/205\
    1346 v30011/1203654/2013654 v34061/0412635/0235164 v29353/1205436/2015436 v33938/1304526/20513\
    46 v41220/0413625/0253164 v41942/0632514/0532641 v32868/2106354/2104653 v44898/0514236/024531\
    6 v41214/1304652/2061354 v45426/0631524/0352641 v39454/2106345/2104563 v45301/0514236/0245316 \
    v46376/1642503/5036241 v46412/1642503/5036241;v20483/1204635/2015364 v23975/1304625/2051364 v3\
    0004/1203654/2013654 v34062/0412635/0235164 v29380/1205436/2015436 v33957/0413526/0253146 v412\
    22/0413625/0253164 v41948/0632514/0532641 v32860/2106453/2106453 v44900/1405632/2065134 v41193\
    /1304652/2061354 v45428/0631524/0352641 v39464/2106345/2104563 v45303/0514236/0245316 v46371/3\
    206541/2610543 v46439/1642503/5036241;v17546/3014256/1240356 v25442/5013246/1243506 v25442/501\
    3264/1243605 v35207/4012356/1234056 v20477/4015236/1245036 v29375/5014236/1245306 v32874/60231\
    54/1423650 v39472/6023145/1423560 v20477/4015263/1246035 v32874/6023145/1423560 v29375/5014263\
    /1246305 v39472/6023154/1423650 v21288/5016234/1245603 v34063/6024135/1425360 v34063/6024153/1\
    426350 v40646/6023145/1423560;v17551/3015246/1240536 v25436/5014236/1245306 v25446/5013264/124\
    3605 v35214/4012356/1234056 v20470/4015236/1245036 v29356/5014236/1245306 v32867/6023154/14236\
    50 v39453/6023145/1423560 v20485/4016253/1246053 v32858/6024135/1425360 v29383/5014263/124630\
    5 v39463/6023154/1423650 v21281/6025134/1425630 v34033/6024135/1425360 v34054/6024153/1426350 \
    v40639/6023145/1423560;v17551/2105346/2104536 v25436/2104536/2105346 v25446/2103564/2103645 v3\
    5214/3102456/2130456 v20494/4015236/1245036 v29396/5014236/1245306 v32891/6023154/1423650 v394\
    95/6023145/1423560 v20498/4016253/1246053 v32890/6024135/1425360 v29405/5014263/1246305 v39496\
    /6023154/1423650 v21297/5016234/1245603 v34090/6024135/1425360 v34092/6024153/1426350 v40649/6\
    132045/4132560"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1 = true

theorem Row021From000Tail : ∀ j : Fin 13, Row021From000Claim (indexAfter (n := 34) 21 j) := by
  decide +kernel

theorem Row021From000Check : ∀ j : Fin 34, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 34) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block055.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v19950 v23800 v27957 v33433 v27957 v33433 v41126 v41923 v23796 v44815 v3\
    3420 v45152 v33420 v45152 v41908 v46389;v19946 v23782 v27949 v33391 v27942 v33384 v41130 v4191\
    8 v23788 v44809 v33406 v45147 v33399 v45134 v41913 v46382;v19944 v23789 v27939 v33400 v27948 v\
    33411 v41128 v41922 v23780 v44811 v33379 v45137 v33390 v45144 v41911 v46384;v20490 v23971 v299\
    96 v34046 v29390 v33953 v41207 v41949 v32880 v44918 v41241 v45429 v39480 v45328 v46392 v46443;\
    v20494 v23964 v30005 v34035 v29396 v33943 v41196 v41931 v32891 v44912 v41247 v45414 v39495 v45\
    319 v46369 v46404;v20498 v23978 v30012 v34056 v29405 v33967 v41217 v41938 v32890 v44904 v4123\
    4 v45418 v39496 v45335 v46378 v46431;v20500 v23981 v30021 v34100 v29408 v33971 v41256 v41965 v\
    32885 v44924 v41262 v45451 v39487 v45345 v46392 v46423;v20470 v23964 v30012 v34080 v29356 v339\
    43 v41234 v41958 v32867 v44912 v41217 v45448 v39453 v45319 v46378 v46416;v20485 v23978 v30005 \
    v34086 v29383 v33967 v41247 v41972 v32858 v44904 v41196 v45438 v39463 v45335 v46369 v46445;v17\
    543 v25430 v25430 v35195 v20472 v29359 v32855 v39439 v20472 v32855 v29359 v39439 v21283 v3404\
    0 v34040 v40627;v17548 v25429 v25431 v35196 v20465 v29348 v32854 v39437 v20479 v32853 v29360 v\
    39438 v21277 v34027 v34039 v40626;v17550 v25434 v25435 v35199 v20481 v29362 v32861 v39444 v204\
    83 v32860 v29364 v39445 v21287 v34045 v34047 v40632"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v19950/2105364/2104635 v23800/1203546/2013546 v27957/2104563/2106345 v33\
    433/1302645/2031564 v27957/2106345/2104563 v33433/1304526/2051346 v41126/4015263/1246035 v4192\
    3/0523614/0523614 v23796/2105364/2104635 v44815/3102465/2130465 v33420/3105462/2160435 v45152/\
    4102563/2136045 v33420/3106254/2140653 v45152/4106325/2154063 v41908/6035241/1642530 v46389/26\
    50314/3504621;v19946/1204536/2015346 v23782/1204536/2015346 v27949/1203654/2013654 v33391/1302\
    645/2031564 v27942/1205436/2015436 v33384/1304526/2051346 v41130/4015263/1246035 v41918/041362\
    5/0253164 v23788/2106354/2104653 v44809/3106425/2150463 v33406/3105462/2160435 v45147/1403652/\
    2063154 v33399/3106254/2140653 v45134/4106325/2154063 v41913/5024163/1426305 v46382/2651403/53\
    06421;v19944/2105463/2106435 v23789/1203645/2013564 v27939/2104563/2106345 v33400/1302645/2031\
    564 v27948/2106345/2104563 v33411/1304526/2051346 v41128/4015263/1246035 v41922/0521436/032541\
    6 v23780/2105463/2106435 v44811/1304652/2061354 v33379/3105462/2160435 v45137/1403652/2063154 \
    v33390/3106254/2140653 v45144/4106325/2154063 v41911/5024163/1426305 v46384/6254130/6415320;v2\
    0490/1204536/2015346 v23971/0413526/0253146 v29996/0312645/0231564 v34046/0412635/0235164 v293\
    90/1205436/2015436 v33953/0413526/0253146 v41207/0413625/0253164 v41949/0523614/0523614 v32880\
    /2106354/2104653 v44918/0514236/0245316 v41241/1304652/2061354 v45429/0513642/0263514 v39480/2\
    106345/2104563 v45328/0514236/0245316 v46392/0632514/0532641 v46443/1642503/5036241;v20494/120\
    4536/2015346 v23964/0413526/0253146 v30005/0312645/0231564 v34035/0412635/0235164 v29396/12054\
    36/2015436 v33943/0413526/0253146 v41196/0413625/0253164 v41931/0632514/0532641 v32891/2106354\
    /2104653 v44912/0514236/0245316 v41247/1304652/2061354 v45414/0631524/0352641 v39495/2106345/2\
    104563 v45319/0514236/0245316 v46369/0632514/0532641 v46404/1642503/5036241;v20498/1204635/201\
    5364 v23978/0413625/0253164 v30012/0312645/0231564 v34056/0412635/0235164 v29405/1205436/20154\
    36 v33967/0413526/0253146 v41217/0413625/0253164 v41938/0632514/0532641 v32890/2106453/210645\
    3 v44904/0514632/0265314 v41234/1304652/2061354 v45418/0513642/0263514 v39496/2106345/2104563 \
    v45335/0514236/0245316 v46378/0632514/0532641 v46431/1642503/5036241;v20500/1204536/2015346 v2\
    3981/1304526/2051346 v30021/1203654/2013654 v34100/0412635/0235164 v29408/1205436/2015436 v339\
    71/1304526/2051346 v41256/0413625/0253164 v41965/0523614/0523614 v32885/2106354/2104653 v44924\
    /1405236/2045136 v41262/1304652/2061354 v45451/0631524/0352641 v39487/2106345/2104563 v45345/1\
    405236/2045136 v46392/1642503/5036241 v46423/2651403/5306421;v20470/1204536/2015346 v23964/130\
    4526/2051346 v30012/1203654/2013654 v34080/0412635/0235164 v29356/1205436/2015436 v33943/13045\
    26/2051346 v41234/0413625/0253164 v41958/0523614/0523614 v32867/2106354/2104653 v44912/1405236\
    /2045136 v41217/1304652/2061354 v45448/0513642/0263514 v39453/2106345/2104563 v45319/1405236/2\
    045136 v46378/1642503/5036241 v46416/1642503/5036241;v20485/1204635/2015364 v23978/1304625/205\
    1364 v30005/1203654/2013654 v34086/0412635/0235164 v29383/1205436/2015436 v33967/1304526/20513\
    46 v41247/0413625/0253164 v41972/0523614/0523614 v32858/2106453/2106453 v44904/1405632/206513\
    4 v41196/1304652/2061354 v45438/0513642/0263514 v39463/2106345/2104563 v45335/1405236/2045136 \
    v46369/3206541/2610543 v46445/2651403/5306421;v17543/3014256/1240356 v25430/5013246/1243506 v2\
    5430/5013264/1243605 v35195/4012356/1234056 v20472/4015236/1245036 v29359/5014236/1245306 v328\
    55/6023154/1423650 v39439/6023145/1423560 v20472/4015263/1246035 v32855/6023145/1423560 v29359\
    /5014263/1246305 v39439/6023154/1423650 v21283/5016234/1245603 v34040/6024135/1425360 v34040/6\
    024153/1426350 v40627/6023145/1423560;v17548/3014256/1240356 v25429/5013246/1243506 v25431/501\
    3264/1243605 v35196/4012356/1234056 v20465/4015236/1245036 v29348/5014236/1245306 v32854/60231\
    54/1423650 v39437/6023145/1423560 v20479/4015263/1246035 v32853/6023145/1423560 v29360/5014263\
    /1246305 v39438/6023154/1423650 v21277/6025134/1425630 v34027/6024135/1425360 v34039/6024153/1\
    426350 v40626/6023145/1423560;v17550/2105346/2104536 v25434/2104536/2105346 v25435/5013264/124\
    3605 v35199/4012356/1234056 v20481/4015236/1245036 v29362/5014236/1245306 v32861/6023154/14236\
    50 v39444/6023145/1423560 v20483/4015263/1246035 v32860/6023145/1423560 v29364/5014263/124630\
    5 v39445/6023154/1423650 v21287/6025134/1425630 v34045/6024135/1425360 v34047/6024153/1426350 \
    v40632/6023145/1423560"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1 = true

theorem Row022From000Tail : ∀ j : Fin 12, Row022From000Claim (indexAfter (n := 34) 22 j) := by
  decide +kernel

theorem Row022From000Check : ∀ j : Fin 34, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 34) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v19941 v23777 v27936 v33375 v27936 v33375 v41136 v41915 v23785 v44\
      806 v33396 v45131 v33396 v45131 v41920 v46381;v19942 v23778 v27935 v33376 v27945 v33387 \
      v41138 v41917 v23778 v44805 v33376 v45129 v33387 v45141 v41917 v46387;v20473 v23967 v299\
      92 v34041 v29370 v33947 v41202 v41945 v32872 v44914 v41202 v45423 v39470 v45322 v46390 v\
      46438;v20474 v23960 v29994 v34030 v29371 v33937 v41191 v41929 v32876 v44908 v41203 v4541\
      2 v39474 v45313 v46368 v46403;v20475 v23968 v29993 v34051 v29373 v33949 v41212 v41936 v3\
      2875 v44899 v41201 v45412 v39475 v45323 v46377 v46430;v20476 v23969 v29997 v34075 v2937\
      4 v33950 v41239 v41961 v32873 v44916 v41208 v45443 v39471 v45326 v46391 v46422;v20464 v2\
      3957 v29990 v34069 v29349 v33933 v41229 v41954 v32864 v44906 v41199 v45441 v39450 v4531\
      0 v46374 v46415;v20472 v23966 v29989 v34070 v29369 v33946 v41237 v41967 v32855 v44895 v4\
      1187 v45432 v39460 v45321 v46367 v46440;v17545 v25432 v25432 v35198 v20475 v29372 v3287\
      5 v39473 v20475 v32875 v29372 v39473 v21286 v34065 v34065 v40647;v17550 v25434 v25435 v3\
      5199 v20468 v29353 v32868 v39454 v20483 v32860 v29380 v39464 v21281 v34035 v34056 v40640\
      \x3bv17548 v25429 v25431 v35196 v20492 v29393 v32895 v39500 v20496 v32894 v29399 v39501 \
      v21294 v34095 v34099 v40651"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v19941/1203546/2013546 v23777/1203546/2013546 v27936/1203654/2013654 v3\
    3375/1302645/2031564 v27936/1205436/2015436 v33375/1304526/2051346 v41136/0412536/0235146 v419\
    15/0413625/0253164 v23785/2105364/2104635 v44806/3102465/2130465 v33396/3105462/2160435 v45131\
    /4102563/2136045 v33396/3106254/2140653 v45131/4106325/2154063 v41920/4015263/1246035 v46381/2\
    650314/3504621;v19942/2105463/2106435 v23778/1203645/2013564 v27935/2104563/2106345 v33376/130\
    2645/2031564 v27945/2106345/2104563 v33387/1304526/2051346 v41138/0412536/0235146 v41917/04125\
    36/0235146 v23778/2105463/2106435 v44805/1304652/2061354 v33376/3105462/2160435 v45129/1403652\
    /2063154 v33387/3106254/2140653 v45141/4106325/2154063 v41917/4016352/1264053 v46387/2650314/3\
    504621;v20473/1204536/2015346 v23967/1304526/2051346 v29992/1203654/2013654 v34041/0412635/023\
    5164 v29370/1205436/2015436 v33947/1304526/2051346 v41202/0413625/0253164 v41945/0523614/05236\
    14 v32872/2106354/2104653 v44914/1405236/2045136 v41202/1304652/2061354 v45423/0513642/026351\
    4 v39470/2106345/2104563 v45322/1405236/2045136 v46390/0632514/0532641 v46438/2651403/5306421;\
    v20474/1204536/2015346 v23960/0413526/0253146 v29994/1203654/2013654 v34030/0412635/0235164 v2\
    9371/1205436/2015436 v33937/0413526/0253146 v41191/0413625/0253164 v41929/0523614/0523614 v328\
    76/2106354/2104653 v44908/0514236/0245316 v41203/1304652/2061354 v45412/0631524/0352641 v39474\
    /2106345/2104563 v45313/0514236/0245316 v46368/0632514/0532641 v46403/1642503/5036241;v20475/1\
    204635/2015364 v23968/1304625/2051364 v29993/1203654/2013654 v34051/0412635/0235164 v29373/120\
    5436/2015436 v33949/1304526/2051346 v41212/0413625/0253164 v41936/0523614/0523614 v32875/21064\
    53/2106453 v44899/0514632/0265314 v41201/1304652/2061354 v45412/0513642/0263514 v39475/2106345\
    /2104563 v45323/1405236/2045136 v46377/4216530/6215043 v46430/1642503/5036241;v20476/1204536/2\
    015346 v23969/1304526/2051346 v29997/1203654/2013654 v34075/0412635/0235164 v29374/1205436/201\
    5436 v33950/1304526/2051346 v41239/0413625/0253164 v41961/0523614/0523614 v32873/2106354/21046\
    53 v44916/1405236/2045136 v41208/1304652/2061354 v45443/0631524/0352641 v39471/2106345/210456\
    3 v45326/1405236/2045136 v46391/1642503/5036241 v46422/2651403/5306421;v20464/1204536/2015346 \
    v23957/1304526/2051346 v29990/1203654/2013654 v34069/0412635/0235164 v29349/1205436/2015436 v3\
    3933/1304526/2051346 v41229/0413625/0253164 v41954/0523614/0523614 v32864/2106354/2104653 v449\
    06/1405236/2045136 v41199/1304652/2061354 v45441/0513642/0263514 v39450/2106345/2104563 v45310\
    /1405236/2045136 v46374/3206541/2610543 v46415/1642503/5036241;v20472/1204635/2015364 v23966/1\
    304625/2051364 v29989/1203654/2013654 v34070/0412635/0235164 v29369/1205436/2015436 v33946/130\
    4526/2051346 v41237/0413625/0253164 v41967/0523614/0523614 v32855/2106453/2106453 v44895/14056\
    32/2065134 v41187/1304652/2061354 v45432/0513642/0263514 v39460/2106345/2104563 v45321/1405236\
    /2045136 v46367/3206541/2610543 v46440/2651403/5306421;v17545/3014256/1240356 v25432/2103546/2\
    103546 v25432/2103564/2103645 v35198/3102456/2130456 v20475/4015236/1245036 v29372/5014236/124\
    5306 v32875/6023154/1423650 v39473/6023145/1423560 v20475/4015263/1246035 v32875/6023145/14235\
    60 v29372/5014263/1246305 v39473/6023154/1423650 v21286/5016234/1245603 v34065/6024135/142536\
    0 v34065/6024153/1426350 v40647/6023145/1423560;v17550/2104356/2104356 v25434/2103546/2103546 \
    v25435/2103564/2103645 v35199/3102456/2130456 v20468/4015236/1245036 v29353/5014236/1245306 v3\
    2868/6023154/1423650 v39454/6023145/1423560 v20483/4016253/1246053 v32860/6024135/1425360 v293\
    80/5014263/1246305 v39464/6023154/1423650 v21281/5016234/1245603 v34035/6024135/1425360 v34056\
    /6024153/1426350 v40640/6023145/1423560;v17548/2104356/2104356 v25429/2103546/2103546 v25431/2\
    103564/2103645 v35196/3102456/2130456 v20492/4015236/1245036 v29393/5014236/1245306 v32895/602\
    3154/1423650 v39500/6023145/1423560 v20496/4015263/1246035 v32894/6023145/1423560 v29399/50142\
    63/1246305 v39501/6023154/1423650 v21294/5016234/1245603 v34095/6024135/1425360 v34099/6024153\
    /1426350 v40651/6023145/1423560"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 34) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1 = true

theorem Row023From000Tail : ∀ j : Fin 11, Row023From000Claim (indexAfter (n := 34) 23 j) := by
  decide +kernel

theorem Row023From000Check : ∀ j : Fin 34, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 34) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block055.Rows016From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block055 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block055



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block055.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block055.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block055.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block055.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block055.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block055.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block055.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block055.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block055
end
end
