/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067


public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P020
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P074

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block033.Rows048From000

open EN.Certificate.ReplayGluingRows.Block033



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881 v27318 v27804 v29224 v27804 v29224 v357\
    61 v36005 v27329 v37240 v29266 v38938 v29266 v38938 v36032 v44328;v24871 v27304 v27785 v29205 \
    v27785 v29205 v35758 v35999 v27306 v37227 v29212 v38914 v29212 v38914 v36004 v44316;v24875 v27\
    311 v27790 v29215 v27798 v29225 v35762 v36006 v27325 v37232 v29246 v38920 v29264 v38930 v3602\
    6 v44321;v24882 v27320 v27805 v29231 v27805 v29231 v35765 v36010 v27320 v37241 v29231 v38939 v\
    29231 v38939 v36010 v44329;v24878 v27319 v27800 v29230 v27793 v29226 v35763 v36008 v27314 v372\
    35 v29239 v38932 v29222 v38923 v36017 v44323;v24883 v27322 v27808 v29232 v27807 v29229 v35764 \
    v36009 v27331 v37243 v29261 v38943 v29267 v38942 v36031 v44331;v27634 v37037 v29751 v37295 v29\
    751 v37295 v36164 v42080 v27964 v41141 v30022 v41263 v30022 v41263 v36281 v45809;v27618 v3703\
    8 v29707 v37289 v29724 v37297 v36147 v42081 v27943 v41139 v29998 v41242 v30007 v41248 v36259 v\
    45803;v27618 v37038 v29724 v37297 v29707 v37289 v36147 v42081 v27943 v41139 v30007 v41248 v299\
    98 v41242 v36259 v45803;v27630 v37039 v29742 v37299 v29749 v37296 v36158 v42082 v27960 v41134 \
    v30013 v41218 v30021 v41262 v36275 v45798;v27625 v37041 v29731 v37298 v29716 v37255 v36153 v42\
    068 v27951 v41140 v30019 v41253 v30014 v41235 v36266 v45807;v27633 v37042 v29746 v37300 v2975\
    2 v37282 v36163 v42075 v27963 v41132 v30018 v41227 v30023 v41257 v36280 v45789"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881/m8578 v27318/m8587 v27804/m8595 v2\
      9224/m8600 v27804/m8603 v29224/m8608 v35761/m8611 v36005/m8629 v27329/m8642 v37240/m864\
      8 v29266/m8659 v38938/m8663 v29266/m8668 v38938/m8672 v36032/m8677 v44328/m8689;v24871/m\
      8578 v27304/m8587 v27785/m8595 v29205/m8600 v27785/m8603 v29205/m8608 v35758/m8611 v3599\
      9/m8629 v27306/m8642 v37227/m8648 v29212/m8659 v38914/m8663 v29212/m8668 v38914/m8672 v3\
      6004/m8677 v44316/m8689;v24875/m8577 v27311/m8587 v27790/m8595 v29215/m8600 v27798/m860\
      3 v29225/m8608 v35762/m8612 v36006/m8630 v27325/m8641 v37232/m8647 v29246/m8659 v38920/m\
      8663 v29264/m8668 v38930/m8672 v36026/m8678 v44321/m8691;v24882/m8580 v27320/m8587 v2780\
      5/m8596 v29231/m8600 v27805/m8604 v29231/m8608 v35765/m8611 v36010/m8629 v27320/m8642 v3\
      7241/m8650 v29231/m8659 v38939/m8664 v29231/m8668 v38939/m8673 v36010/m8677 v44329/m8692\
      \x3bv24878/m8580 v27319/m8588 v27800/m8596 v29230/m8600 v27793/m8604 v29226/m8608 v35763\
      /m8613 v36008/m8631 v27314/m8642 v37235/m8650 v29239/m8659 v38932/m8664 v29222/m8668 v38\
      923/m8673 v36017/m8679 v44323/m8694;v24883/m8578 v27322/m8588 v27808/m8595 v29232/m8600 \
      v27807/m8603 v29229/m8608 v35764/m8614 v36009/m8632 v27331/m8641 v37243/m8648 v29261/m86\
      59 v38943/m8663 v29267/m8668 v38942/m8672 v36031/m8680 v44331/m8691;v27634/m8582 v37037/\
      m8589 v29751/m8597 v37295/m8601 v29751/m8605 v37295/m8609 v36164/m8620 v42080/m8633 v279\
      64/m8644 v41141/m8651 v30022/m8660 v41263/m8665 v30022/m8670 v41263/m8674 v36281/m8683 v\
      45809/m8696;v27618/m8581 v37038/m8589 v29707/m8597 v37289/m8601 v29724/m8605 v37297/m860\
      9 v36147/m8618 v42081/m8633 v27943/m8643 v41139/m8651 v29998/m8661 v41242/m8665 v30007/m\
      8669 v41248/m8674 v36259/m8681 v45803/m8696;v27618/m8582 v37038/m8592 v29724/m8597 v3729\
      7/m8601 v29707/m8605 v37289/m8609 v36147/m8620 v42081/m8635 v27943/m8644 v41139/m8654 v3\
      0007/m8661 v41248/m8665 v29998/m8669 v41242/m8674 v36259/m8683 v45803/m8698;v27630/m858\
      1 v37039/m8592 v29742/m8597 v37299/m8601 v29749/m8605 v37296/m8609 v36158/m8618 v42082/m\
      8635 v27960/m8643 v41134/m8652 v30013/m8660 v41218/m8665 v30021/m8670 v41262/m8674 v3627\
      5/m8681 v45798/m8696;v27625/m8582 v37041/m8592 v29731/m8597 v37298/m8601 v29716/m8605 v3\
      7255/m8609 v36153/m8621 v42068/m8634 v27951/m8644 v41140/m8653 v30019/m8661 v41253/m866\
      5 v30014/m8669 v41235/m8674 v36266/m8684 v45807/m8697;v27633/m8581 v37042/m8592 v29746/m\
      8597 v37300/m8601 v29752/m8605 v37282/m8609 v36163/m8619 v42075/m8634 v27963/m8643 v4113\
      2/m8651 v30018/m8660 v41227/m8665 v30023/m8669 v41257/m8674 v36280/m8682 v45789/m8697"

/-- The block column at an offset from column 000 in row 048. -/
noncomputable def Row048From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 048 from column 000. -/
def Row048From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 48) (Row048From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row048From000Witnesses[j.val]?.getD []) (Row048From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 048 from column 000. -/
abbrev Row048From000Claim (j : Fin 60) : Prop := Row048From000Test j = true

theorem Row048From000Tail : ∀ j : Fin 12, Row048From000Claim (indexAfter (n := 60) 48 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row048From000Test (indexAfter (n := 60) 48 j))
    (by checked_rfl)

theorem Row048From000Check : ∀ j : Fin 60, 48 ≤ j.val + 0 → Row048From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 48) Row048From000Tail j hupper


theorem Row048From000OK (j : Fin 60) (hupper : 48 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 48).val] = some F ∧
      decodeFlag root block.flags[(Row048From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row048From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row048From000Check j hupper)



/-- The pattern keys and flag relabelings for row 049 starting at column 000. -/
noncomputable def Row049From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24869 v27302 v27782 v29203 v27782 v29203 v35\
    757 v35998 v27302 v37225 v29203 v38911 v29203 v38911 v35998 v44314;v24870 v27303 v27783 v2920\
    4 v27784 v29206 v35759 v36000 v27305 v37226 v29207 v38912 v29211 v38913 v36002 v44315;v24871 v\
    27306 v27785 v29212 v27785 v29212 v35758 v36004 v27304 v37227 v29205 v38914 v29205 v38914 v359\
    99 v44316;v24870 v27305 v27784 v29211 v27783 v29207 v35759 v36002 v27303 v37226 v29206 v38913 \
    v29204 v38912 v36000 v44315;v24872 v27308 v27787 v29213 v27787 v29210 v35760 v36003 v27308 v37\
    229 v29210 v38917 v29213 v38917 v36003 v44318;v27618 v37038 v29707 v37289 v29724 v37297 v3614\
    7 v42081 v27943 v41139 v29998 v41242 v30007 v41248 v36259 v45803;v27610 v37043 v29699 v37288 v\
    29718 v37306 v36140 v42083 v27934 v41135 v29988 v41236 v29999 v41243 v36251 v45800;v27611 v370\
    49 v29701 v37291 v29701 v37291 v36141 v42085 v27935 v41138 v29989 v41237 v29989 v41237 v36252 \
    v45802;v27614 v37050 v29704 v37293 v29723 v37302 v36143 v42086 v27939 v41128 v29993 v41212 v30\
    005 v41247 v36255 v45794;v27613 v37047 v29702 v37292 v29710 v37257 v36142 v42069 v27937 v4113\
    7 v29991 v41238 v30000 v41230 v36253 v45801;v27615 v37048 v29705 v37294 v29725 v37284 v36144 v\
    42076 v27940 v41127 v29995 v41221 v30006 v41245 v36256 v45784"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24869/m8580 v27302/m8587 v27782/m8596 v29203\
    /m8600 v27782/m8604 v29203/m8608 v35757/m8611 v35998/m8629 v27302/m8642 v37225/m8650 v29203/m8\
    659 v38911/m8664 v29203/m8668 v38911/m8673 v35998/m8677 v44314/m8692;v24870/m8577 v27303/m858\
    7 v27783/m8595 v29204/m8600 v27784/m8603 v29206/m8608 v35759/m8612 v36000/m8630 v27305/m8641 v\
    37226/m8647 v29207/m8659 v38912/m8663 v29211/m8668 v38913/m8672 v36002/m8678 v44315/m8691;v248\
    71/m8580 v27306/m8587 v27785/m8596 v29212/m8600 v27785/m8604 v29212/m8608 v35758/m8615 v36004/\
    m8629 v27304/m8642 v37227/m8650 v29205/m8659 v38914/m8664 v29205/m8668 v38914/m8673 v35999/m86\
    77 v44316/m8692;v24870/m8580 v27305/m8588 v27784/m8596 v29211/m8600 v27783/m8604 v29207/m8608 \
    v35759/m8617 v36002/m8631 v27303/m8642 v37226/m8650 v29206/m8659 v38913/m8664 v29204/m8668 v38\
    912/m8673 v36000/m8679 v44315/m8694;v24872/m8579 v27308/m8588 v27787/m8596 v29213/m8600 v27787\
    /m8603 v29210/m8608 v35760/m8614 v36003/m8632 v27308/m8641 v37229/m8649 v29210/m8659 v38917/m8\
    664 v29213/m8668 v38917/m8672 v36003/m8680 v44318/m8695;v27618/m8581 v37038/m8589 v29707/m859\
    7 v37289/m8601 v29724/m8605 v37297/m8609 v36147/m8618 v42081/m8633 v27943/m8643 v41139/m8651 v\
    29998/m8661 v41242/m8665 v30007/m8669 v41248/m8674 v36259/m8681 v45803/m8696;v27610/m8581 v370\
    43/m8589 v29699/m8597 v37288/m8601 v29718/m8605 v37306/m8609 v36140/m8618 v42083/m8633 v27934/\
    m8643 v41135/m8651 v29988/m8661 v41236/m8665 v29999/m8669 v41243/m8674 v36251/m8681 v45800/m86\
    96;v27611/m8582 v37049/m8589 v29701/m8597 v37291/m8601 v29701/m8605 v37291/m8609 v36141/m8620 \
    v42085/m8633 v27935/m8644 v41138/m8651 v29989/m8661 v41237/m8665 v29989/m8669 v41237/m8674 v36\
    252/m8683 v45802/m8696;v27614/m8581 v37050/m8589 v29704/m8597 v37293/m8601 v29723/m8605 v37302\
    /m8609 v36143/m8618 v42086/m8633 v27939/m8643 v41128/m8652 v29993/m8661 v41212/m8665 v30005/m8\
    669 v41247/m8674 v36255/m8681 v45794/m8696;v27613/m8581 v37047/m8589 v29702/m8597 v37292/m860\
    1 v29710/m8605 v37257/m8609 v36142/m8619 v42069/m8634 v27937/m8643 v41137/m8651 v29991/m8661 v\
    41238/m8665 v30000/m8669 v41230/m8674 v36253/m8682 v45801/m8697;v27615/m8581 v37048/m8589 v297\
    05/m8597 v37294/m8601 v29725/m8605 v37284/m8609 v36144/m8619 v42076/m8634 v27940/m8643 v41127/\
    m8651 v29995/m8661 v41221/m8665 v30006/m8669 v41245/m8674 v36256/m8682 v45784/m8697"

/-- The block column at an offset from column 000 in row 049. -/
noncomputable def Row049From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 049 from column 000. -/
def Row049From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 49) (Row049From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row049From000Witnesses[j.val]?.getD []) (Row049From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 049 from column 000. -/
abbrev Row049From000Claim (j : Fin 60) : Prop := Row049From000Test j = true

theorem Row049From000Tail : ∀ j : Fin 11, Row049From000Claim (indexAfter (n := 60) 49 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row049From000Test (indexAfter (n := 60) 49 j))
    (by checked_rfl)

theorem Row049From000Check : ∀ j : Fin 60, 49 ≤ j.val + 0 → Row049From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 49) Row049From000Tail j hupper


theorem Row049From000OK (j : Fin 60) (hupper : 49 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 49).val] = some F ∧
      decodeFlag root block.flags[(Row049From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row049From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row049From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block033.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block033.Rows048From000

open EN.Certificate.ReplayGluingRows.Block033



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874 v27310 v27789 v29216 v27789 v29216 v3\
    5767 v36012 v27324 v37231 v29245 v38919 v29245 v38919 v36024 v44320;v24878 v27314 v27800 v2923\
    9 v27793 v29222 v35763 v36017 v27319 v37235 v29230 v38932 v29226 v38923 v36008 v44323;v24876 v\
    27312 v27799 v29238 v27791 v29217 v35768 v36014 v27312 v37233 v29238 v38931 v29217 v38921 v360\
    14 v44322;v24879 v27316 v27803 v29240 v27795 v29220 v35770 v36016 v27328 v37237 v29260 v38936 \
    v29247 v38926 v36025 v44326;v27630 v37039 v29749 v37296 v29742 v37299 v36158 v42082 v27960 v41\
    134 v30021 v41262 v30013 v41218 v36275 v45798;v27616 v37044 v29706 v37290 v29721 v37308 v3614\
    5 v42084 v27941 v41129 v29996 v41241 v30002 v41213 v36257 v45796;v27614 v37050 v29723 v37302 v\
    29704 v37293 v36143 v42086 v27939 v41128 v30005 v41247 v29993 v41212 v36255 v45794;v27628 v370\
    54 v29741 v37304 v29741 v37304 v36156 v42088 v27958 v41133 v30012 v41217 v30012 v41217 v36273 \
    v45797;v27621 v37048 v29730 v37303 v29713 v37259 v36150 v42070 v27947 v41127 v30017 v41252 v30\
    010 v41211 v36263 v45795;v27629 v37053 v29745 v37305 v29743 v37286 v36157 v42077 v27959 v4113\
    1 v30017 v41226 v30014 v41215 v36274 v45788"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874/m8578 v27310/m8587 v27789/m8595 v2921\
    6/m8600 v27789/m8603 v29216/m8608 v35767/m8611 v36012/m8629 v27324/m8642 v37231/m8648 v29245/m\
    8659 v38919/m8663 v29245/m8668 v38919/m8672 v36024/m8677 v44320/m8689;v24878/m8578 v27314/m858\
    8 v27800/m8595 v29239/m8600 v27793/m8603 v29222/m8608 v35763/m8615 v36017/m8629 v27319/m8642 v\
    37235/m8648 v29230/m8659 v38932/m8663 v29226/m8668 v38923/m8672 v36008/m8677 v44323/m8689;v248\
    76/m8580 v27312/m8588 v27799/m8596 v29238/m8600 v27791/m8604 v29217/m8608 v35768/m8613 v36014/\
    m8631 v27312/m8642 v37233/m8650 v29238/m8659 v38931/m8664 v29217/m8668 v38921/m8673 v36014/m86\
    79 v44322/m8694;v24879/m8578 v27316/m8588 v27803/m8595 v29240/m8600 v27795/m8603 v29220/m8608 \
    v35770/m8613 v36016/m8631 v27328/m8642 v37237/m8648 v29260/m8659 v38936/m8663 v29247/m8668 v38\
    926/m8672 v36025/m8679 v44326/m8690;v27630/m8582 v37039/m8589 v29749/m8597 v37296/m8601 v29742\
    /m8605 v37299/m8609 v36158/m8620 v42082/m8633 v27960/m8644 v41134/m8653 v30021/m8660 v41262/m8\
    665 v30013/m8670 v41218/m8674 v36275/m8683 v45798/m8698;v27616/m8581 v37044/m8589 v29706/m859\
    7 v37290/m8601 v29721/m8605 v37308/m8609 v36145/m8618 v42084/m8633 v27941/m8643 v41129/m8653 v\
    29996/m8661 v41241/m8665 v30002/m8669 v41213/m8674 v36257/m8681 v45796/m8698;v27614/m8582 v370\
    50/m8592 v29723/m8597 v37302/m8601 v29704/m8605 v37293/m8609 v36143/m8620 v42086/m8635 v27939/\
    m8644 v41128/m8653 v30005/m8661 v41247/m8665 v29993/m8669 v41212/m8674 v36255/m8683 v45794/m86\
    98;v27628/m8582 v37054/m8589 v29741/m8597 v37304/m8601 v29741/m8605 v37304/m8609 v36156/m8620 \
    v42088/m8633 v27958/m8644 v41133/m8652 v30012/m8660 v41217/m8665 v30012/m8670 v41217/m8674 v36\
    273/m8683 v45797/m8696;v27621/m8582 v37048/m8591 v29730/m8597 v37303/m8601 v29713/m8605 v37259\
    /m8609 v36150/m8621 v42070/m8634 v27947/m8644 v41127/m8653 v30017/m8661 v41252/m8665 v30010/m8\
    669 v41211/m8674 v36263/m8684 v45795/m8699;v27629/m8582 v37053/m8589 v29745/m8597 v37305/m860\
    1 v29743/m8605 v37286/m8609 v36157/m8621 v42077/m8634 v27959/m8644 v41131/m8651 v30017/m8660 v\
    41226/m8665 v30014/m8670 v41215/m8674 v36274/m8684 v45788/m8697"

/-- The block column at an offset from column 000 in row 050. -/
noncomputable def Row050From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 050 from column 000. -/
def Row050From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 50) (Row050From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row050From000Witnesses[j.val]?.getD []) (Row050From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 050 from column 000. -/
abbrev Row050From000Claim (j : Fin 60) : Prop := Row050From000Test j = true

theorem Row050From000Tail : ∀ j : Fin 10, Row050From000Claim (indexAfter (n := 60) 50 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row050From000Test (indexAfter (n := 60) 50 j))
    (by checked_rfl)

theorem Row050From000Check : ∀ j : Fin 60, 50 ≤ j.val + 0 → Row050From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 50) Row050From000Tail j hupper


theorem Row050From000OK (j : Fin 60) (hupper : 50 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 50).val] = some F ∧
      decodeFlag root block.flags[(Row050From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row050From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row050From000Check j hupper)



/-- The pattern keys and flag relabelings for row 051 starting at column 000. -/
noncomputable def Row051From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881 v27329 v27804 v29266 v27804 v29266 v\
    35761 v36032 v27318 v37240 v29224 v38938 v29224 v38938 v36005 v44328;v24875 v27325 v27798 v292\
    64 v27790 v29246 v35762 v36026 v27311 v37232 v29225 v38930 v29215 v38920 v36006 v44321;v24883 \
    v27331 v27807 v29267 v27808 v29261 v35764 v36031 v27322 v37243 v29229 v38942 v29232 v38943 v36\
    009 v44331;v27618 v37038 v29724 v37297 v29707 v37289 v36147 v42081 v27943 v41139 v30007 v4124\
    8 v29998 v41242 v36259 v45803;v27611 v37049 v29701 v37291 v29701 v37291 v36141 v42085 v27935 v\
    41138 v29989 v41237 v29989 v41237 v36252 v45802;v27610 v37043 v29718 v37306 v29699 v37288 v361\
    40 v42083 v27934 v41135 v29999 v41243 v29988 v41236 v36251 v45800;v27616 v37044 v29721 v37308 \
    v29706 v37290 v36145 v42084 v27941 v41129 v30002 v41213 v29996 v41241 v36257 v45796;v27612 v37\
    045 v29719 v37307 v29700 v37254 v36142 v42069 v27936 v41136 v30001 v41244 v29990 v41229 v3625\
    3 v45801;v27617 v37046 v29722 v37309 v29708 v37281 v36146 v42078 v27942 v41130 v30004 v41222 v\
    29997 v41239 v36258 v45787"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881/m8580 v27329/m8587 v27804/m8596 v292\
    66/m8600 v27804/m8604 v29266/m8608 v35761/m8615 v36032/m8629 v27318/m8642 v37240/m8650 v29224/\
    m8659 v38938/m8664 v29224/m8668 v38938/m8673 v36005/m8677 v44328/m8692;v24875/m8580 v27325/m85\
    88 v27798/m8596 v29264/m8600 v27790/m8604 v29246/m8608 v35762/m8617 v36026/m8631 v27311/m8642 \
    v37232/m8650 v29225/m8659 v38930/m8664 v29215/m8668 v38920/m8673 v36006/m8679 v44321/m8694;v24\
    883/m8579 v27331/m8588 v27807/m8596 v29267/m8600 v27808/m8604 v29261/m8608 v35764/m8617 v36031\
    /m8632 v27322/m8641 v37243/m8649 v29229/m8659 v38942/m8664 v29232/m8668 v38943/m8673 v36009/m8\
    680 v44331/m8695;v27618/m8582 v37038/m8592 v29724/m8597 v37297/m8601 v29707/m8605 v37289/m860\
    9 v36147/m8620 v42081/m8635 v27943/m8644 v41139/m8654 v30007/m8661 v41248/m8665 v29998/m8669 v\
    41242/m8674 v36259/m8683 v45803/m8698;v27611/m8582 v37049/m8589 v29701/m8597 v37291/m8601 v297\
    01/m8605 v37291/m8609 v36141/m8620 v42085/m8633 v27935/m8644 v41138/m8651 v29989/m8661 v41237/\
    m8665 v29989/m8669 v41237/m8674 v36252/m8683 v45802/m8696;v27610/m8582 v37043/m8592 v29718/m85\
    97 v37306/m8601 v29699/m8605 v37288/m8609 v36140/m8620 v42083/m8635 v27934/m8644 v41135/m8654 \
    v29999/m8661 v41243/m8665 v29988/m8669 v41236/m8674 v36251/m8683 v45800/m8698;v27616/m8582 v37\
    044/m8592 v29721/m8597 v37308/m8601 v29706/m8605 v37290/m8609 v36145/m8620 v42084/m8635 v27941\
    /m8644 v41129/m8652 v30002/m8661 v41213/m8665 v29996/m8669 v41241/m8674 v36257/m8683 v45796/m8\
    696;v27612/m8582 v37045/m8591 v29719/m8597 v37307/m8601 v29700/m8605 v37254/m8609 v36142/m862\
    1 v42069/m8636 v27936/m8644 v41136/m8653 v30001/m8661 v41244/m8665 v29990/m8669 v41229/m8674 v\
    36253/m8684 v45801/m8699;v27617/m8582 v37046/m8592 v29722/m8597 v37309/m8601 v29708/m8605 v372\
    81/m8609 v36146/m8621 v42078/m8634 v27942/m8644 v41130/m8651 v30004/m8661 v41222/m8665 v29997/\
    m8669 v41239/m8674 v36258/m8684 v45787/m8697"

/-- The block column at an offset from column 000 in row 051. -/
noncomputable def Row051From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 051 from column 000. -/
def Row051From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 51) (Row051From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row051From000Witnesses[j.val]?.getD []) (Row051From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 051 from column 000. -/
abbrev Row051From000Claim (j : Fin 60) : Prop := Row051From000Test j = true

theorem Row051From000Tail : ∀ j : Fin 9, Row051From000Claim (indexAfter (n := 60) 51 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row051From000Test (indexAfter (n := 60) 51 j))
    (by checked_rfl)

theorem Row051From000Check : ∀ j : Fin 60, 51 ≤ j.val + 0 → Row051From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 51) Row051From000Tail j hupper


theorem Row051From000OK (j : Fin 60) (hupper : 51 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 51).val] = some F ∧
      decodeFlag root block.flags[(Row051From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row051From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row051From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block033.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block033.Rows048From000

open EN.Certificate.ReplayGluingRows.Block033



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874 v27324 v27789 v29245 v27789 v29245 \
    v35767 v36024 v27310 v37231 v29216 v38919 v29216 v38919 v36012 v44320;v24879 v27328 v27795 v29\
    247 v27803 v29260 v35770 v36025 v27316 v37237 v29220 v38926 v29240 v38936 v36016 v44326;v2762\
    5 v37041 v29716 v37255 v29731 v37298 v36153 v42068 v27951 v41140 v30014 v41235 v30019 v41253 v\
    36266 v45807;v27612 v37045 v29700 v37254 v29719 v37307 v36142 v42069 v27936 v41136 v29990 v412\
    29 v30001 v41244 v36253 v45801;v27613 v37047 v29710 v37257 v29702 v37292 v36142 v42069 v27937 \
    v41137 v30000 v41230 v29991 v41238 v36253 v45801;v27621 v37048 v29713 v37259 v29730 v37303 v36\
    150 v42070 v27947 v41127 v30010 v41211 v30017 v41252 v36263 v45795;v27620 v37049 v29711 v3725\
    8 v29711 v37258 v36149 v42066 v27945 v41138 v30009 v41231 v30009 v41231 v36261 v45806;v27622 v\
    37050 v29714 v37260 v29732 v37285 v36152 v42067 v27948 v41128 v30011 v41220 v30018 v41250 v362\
    65 v45786"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874/m8580 v27324/m8587 v27789/m8596 v29\
    245/m8600 v27789/m8604 v29245/m8608 v35767/m8615 v36024/m8629 v27310/m8642 v37231/m8650 v29216\
    /m8659 v38919/m8664 v29216/m8668 v38919/m8673 v36012/m8677 v44320/m8692;v24879/m8579 v27328/m8\
    587 v27795/m8596 v29247/m8600 v27803/m8604 v29260/m8608 v35770/m8616 v36025/m8630 v27316/m864\
    1 v37237/m8649 v29220/m8659 v38926/m8664 v29240/m8668 v38936/m8673 v36016/m8678 v44326/m8693;v\
    27625/m8581 v37041/m8589 v29716/m8597 v37255/m8601 v29731/m8605 v37298/m8609 v36153/m8620 v420\
    68/m8633 v27951/m8643 v41140/m8652 v30014/m8661 v41235/m8665 v30019/m8669 v41253/m8674 v36266/\
    m8683 v45807/m8696;v27612/m8581 v37045/m8589 v29700/m8597 v37254/m8601 v29719/m8605 v37307/m86\
    09 v36142/m8618 v42069/m8633 v27936/m8643 v41136/m8651 v29990/m8661 v41229/m8665 v30001/m8669 \
    v41244/m8674 v36253/m8681 v45801/m8696;v27613/m8582 v37047/m8590 v29710/m8597 v37257/m8601 v29\
    702/m8605 v37292/m8609 v36142/m8620 v42069/m8635 v27937/m8644 v41137/m8652 v30000/m8661 v41230\
    /m8665 v29991/m8669 v41238/m8674 v36253/m8683 v45801/m8698;v27621/m8581 v37048/m8590 v29713/m8\
    597 v37259/m8601 v29730/m8605 v37303/m8609 v36150/m8618 v42070/m8635 v27947/m8643 v41127/m865\
    2 v30010/m8661 v41211/m8665 v30017/m8669 v41252/m8674 v36263/m8681 v45795/m8696;v27620/m8582 v\
    37049/m8590 v29711/m8597 v37258/m8601 v29711/m8605 v37258/m8609 v36149/m8620 v42066/m8633 v279\
    45/m8644 v41138/m8652 v30009/m8661 v41231/m8665 v30009/m8669 v41231/m8674 v36261/m8683 v45806/\
    m8696;v27622/m8581 v37050/m8590 v29714/m8597 v37260/m8601 v29732/m8605 v37285/m8609 v36152/m86\
    18 v42067/m8633 v27948/m8643 v41128/m8651 v30011/m8661 v41220/m8665 v30018/m8669 v41250/m8674 \
    v36265/m8681 v45786/m8697"

/-- The block column at an offset from column 000 in row 052. -/
noncomputable def Row052From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 052 from column 000. -/
def Row052From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 52) (Row052From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row052From000Witnesses[j.val]?.getD []) (Row052From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 052 from column 000. -/
abbrev Row052From000Claim (j : Fin 60) : Prop := Row052From000Test j = true

theorem Row052From000Tail : ∀ j : Fin 8, Row052From000Claim (indexAfter (n := 60) 52 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row052From000Test (indexAfter (n := 60) 52 j))
    (by checked_rfl)

theorem Row052From000Check : ∀ j : Fin 60, 52 ≤ j.val + 0 → Row052From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 52) Row052From000Tail j hupper


theorem Row052From000OK (j : Fin 60) (hupper : 52 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 52).val] = some F ∧
      decodeFlag root block.flags[(Row052From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row052From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row052From000Check j hupper)



/-- The pattern keys and flag relabelings for row 053 starting at column 000. -/
noncomputable def Row053From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24885 v27335 v27812 v29262 v27812 v2926\
    2 v35773 v36030 v27335 v37249 v29262 v38953 v29262 v38953 v36030 v44338;v27633 v37042 v29752 v\
    37282 v29746 v37300 v36163 v42075 v27963 v41132 v30023 v41257 v30018 v41227 v36280 v45789;v276\
    17 v37046 v29708 v37281 v29722 v37309 v36146 v42078 v27942 v41130 v29997 v41239 v30004 v41222 \
    v36258 v45787;v27615 v37048 v29725 v37284 v29705 v37294 v36144 v42076 v27940 v41127 v30006 v41\
    245 v29995 v41221 v36256 v45784;v27629 v37053 v29743 v37286 v29745 v37305 v36157 v42077 v2795\
    9 v41131 v30014 v41215 v30017 v41226 v36274 v45788;v27622 v37050 v29732 v37285 v29714 v37260 v\
    36152 v42067 v27948 v41128 v30018 v41250 v30011 v41220 v36265 v45786;v27632 v37054 v29747 v372\
    87 v29747 v37287 v36162 v42074 v27962 v41133 v30019 v41224 v30019 v41224 v36279 v45791"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24885/m8580 v27335/m8587 v27812/m8596 v2\
    9262/m8600 v27812/m8604 v29262/m8608 v35773/m8611 v36030/m8629 v27335/m8642 v37249/m8650 v2926\
    2/m8659 v38953/m8664 v29262/m8668 v38953/m8673 v36030/m8677 v44338/m8692;v27633/m8582 v37042/m\
    8589 v29752/m8597 v37282/m8601 v29746/m8605 v37300/m8609 v36163/m8620 v42075/m8635 v27963/m864\
    4 v41132/m8654 v30023/m8661 v41257/m8665 v30018/m8670 v41227/m8674 v36280/m8683 v45789/m8698;v\
    27617/m8581 v37046/m8589 v29708/m8597 v37281/m8601 v29722/m8605 v37309/m8609 v36146/m8618 v420\
    78/m8635 v27942/m8643 v41130/m8654 v29997/m8661 v41239/m8665 v30004/m8669 v41222/m8674 v36258/\
    m8681 v45787/m8698;v27615/m8582 v37048/m8592 v29725/m8597 v37284/m8601 v29705/m8605 v37294/m86\
    09 v36144/m8620 v42076/m8635 v27940/m8644 v41127/m8654 v30006/m8661 v41245/m8665 v29995/m8669 \
    v41221/m8674 v36256/m8683 v45784/m8698;v27629/m8581 v37053/m8590 v29743/m8597 v37286/m8601 v29\
    745/m8605 v37305/m8609 v36157/m8618 v42077/m8635 v27959/m8643 v41131/m8652 v30014/m8660 v41215\
    /m8665 v30017/m8670 v41226/m8674 v36274/m8681 v45788/m8698;v27622/m8582 v37050/m8591 v29732/m8\
    597 v37285/m8601 v29714/m8605 v37260/m8609 v36152/m8621 v42067/m8636 v27948/m8644 v41128/m865\
    4 v30018/m8661 v41250/m8665 v30011/m8669 v41220/m8674 v36265/m8684 v45786/m8698;v27632/m8582 v\
    37054/m8590 v29747/m8597 v37287/m8601 v29747/m8605 v37287/m8609 v36162/m8620 v42074/m8635 v279\
    62/m8644 v41133/m8651 v30019/m8660 v41224/m8665 v30019/m8670 v41224/m8674 v36279/m8683 v45791/\
    m8697"

/-- The block column at an offset from column 000 in row 053. -/
noncomputable def Row053From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 053 from column 000. -/
def Row053From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 53) (Row053From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row053From000Witnesses[j.val]?.getD []) (Row053From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 053 from column 000. -/
abbrev Row053From000Claim (j : Fin 60) : Prop := Row053From000Test j = true

theorem Row053From000Tail : ∀ j : Fin 7, Row053From000Claim (indexAfter (n := 60) 53 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row053From000Test (indexAfter (n := 60) 53 j))
    (by checked_rfl)

theorem Row053From000Check : ∀ j : Fin 60, 53 ≤ j.val + 0 → Row053From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 53) Row053From000Tail j hupper


theorem Row053From000OK (j : Fin 60) (hupper : 53 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 53).val] = some F ∧
      decodeFlag root block.flags[(Row053From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row053From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row053From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block033.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block033.Rows048From000

open EN.Certificate.ReplayGluingRows.Block033



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881 v27318 v27804 v29224 v27804 v2922\
    4 v35761 v36005 v27329 v37240 v29266 v38938 v29266 v38938 v36032 v44328;v24882 v27320 v27805 v\
    29231 v27805 v29231 v35765 v36010 v27320 v37241 v29231 v38939 v29231 v38939 v36010 v44329;v248\
    71 v27304 v27785 v29205 v27785 v29205 v35758 v35999 v27306 v37227 v29212 v38914 v29212 v38914 \
    v36004 v44316;v24875 v27311 v27790 v29215 v27798 v29225 v35762 v36006 v27325 v37232 v29246 v38\
    920 v29264 v38930 v36026 v44321;v24878 v27319 v27800 v29230 v27793 v29226 v35763 v36008 v2731\
    4 v37235 v29239 v38932 v29222 v38923 v36017 v44323;v24883 v27322 v27808 v29232 v27807 v29229 v\
    35764 v36009 v27331 v37243 v29261 v38943 v29267 v38942 v36031 v44331"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881/m8584 v27318/m8593 v27804/m8598 v\
    29224/m8602 v27804/m8606 v29224/m8610 v35761/m8622 v36005/m8637 v27329/m8646 v37240/m8656 v292\
    66/m8662 v38938/m8666 v29266/m8671 v38938/m8675 v36032/m8685 v44328/m8700;v24882/m8586 v27320/\
    m8593 v27805/m8599 v29231/m8602 v27805/m8607 v29231/m8610 v35765/m8622 v36010/m8637 v27320/m86\
    46 v37241/m8658 v29231/m8662 v38939/m8667 v29231/m8671 v38939/m8676 v36010/m8685 v44329/m8702;\
    v24871/m8584 v27304/m8593 v27785/m8598 v29205/m8602 v27785/m8606 v29205/m8610 v35758/m8622 v35\
    999/m8637 v27306/m8646 v37227/m8656 v29212/m8662 v38914/m8666 v29212/m8671 v38914/m8675 v36004\
    /m8685 v44316/m8700;v24875/m8583 v27311/m8593 v27790/m8598 v29215/m8602 v27798/m8606 v29225/m8\
    610 v35762/m8623 v36006/m8638 v27325/m8645 v37232/m8655 v29246/m8662 v38920/m8666 v29264/m867\
    1 v38930/m8675 v36026/m8686 v44321/m8701;v24878/m8586 v27319/m8594 v27800/m8599 v29230/m8602 v\
    27793/m8607 v29226/m8610 v35763/m8624 v36008/m8639 v27314/m8646 v37235/m8658 v29239/m8662 v389\
    32/m8667 v29222/m8671 v38923/m8676 v36017/m8687 v44323/m8703;v24883/m8584 v27322/m8594 v27808/\
    m8598 v29232/m8602 v27807/m8606 v29229/m8610 v35764/m8625 v36009/m8640 v27331/m8645 v37243/m86\
    56 v29261/m8662 v38943/m8666 v29267/m8671 v38942/m8675 v36031/m8688 v44331/m8701"

/-- The block column at an offset from column 000 in row 054. -/
noncomputable def Row054From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 054 from column 000. -/
def Row054From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 54) (Row054From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row054From000Witnesses[j.val]?.getD []) (Row054From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 054 from column 000. -/
abbrev Row054From000Claim (j : Fin 60) : Prop := Row054From000Test j = true

theorem Row054From000Tail : ∀ j : Fin 6, Row054From000Claim (indexAfter (n := 60) 54 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row054From000Test (indexAfter (n := 60) 54 j))
    (by checked_rfl)

theorem Row054From000Check : ∀ j : Fin 60, 54 ≤ j.val + 0 → Row054From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 54) Row054From000Tail j hupper


theorem Row054From000OK (j : Fin 60) (hupper : 54 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 54).val] = some F ∧
      decodeFlag root block.flags[(Row054From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row054From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row054From000Check j hupper)



/-- The pattern keys and flag relabelings for row 055 starting at column 000. -/
noncomputable def Row055From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881 v27329 v27804 v29266 v27804 v292\
    66 v35761 v36032 v27318 v37240 v29224 v38938 v29224 v38938 v36005 v44328;v24871 v27306 v27785 \
    v29212 v27785 v29212 v35758 v36004 v27304 v37227 v29205 v38914 v29205 v38914 v35999 v44316;v24\
    878 v27314 v27793 v29222 v27800 v29239 v35763 v36017 v27319 v37235 v29226 v38923 v29230 v3893\
    2 v36008 v44323;v24875 v27325 v27798 v29264 v27790 v29246 v35762 v36026 v27311 v37232 v29225 v\
    38930 v29215 v38920 v36006 v44321;v24883 v27331 v27807 v29267 v27808 v29261 v35764 v36031 v273\
    22 v37243 v29229 v38942 v29232 v38943 v36009 v44331"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881/m8586 v27329/m8593 v27804/m\
      8599 v29266/m8602 v27804/m8607 v29266/m8610 v35761/m8626 v36032/m8637 v27318/m8646 v3724\
      0/m8658 v29224/m8662 v38938/m8667 v29224/m8671 v38938/m8676 v36005/m8685 v44328/m8702;v2\
      4871/m8586 v27306/m8593 v27785/m8599 v29212/m8602 v27785/m8607 v29212/m8610 v35758/m862\
      6 v36004/m8637 v27304/m8646 v37227/m8658 v29205/m8662 v38914/m8667 v29205/m8671 v38914/m\
      8676 v35999/m8685 v44316/m8702;v24878/m8583 v27314/m8593 v27793/m8598 v29222/m8602 v2780\
      0/m8606 v29239/m8610 v35763/m8627 v36017/m8638 v27319/m8645 v37235/m8655 v29226/m8662 v3\
      8923/m8666 v29230/m8671 v38932/m8675 v36008/m8686 v44323/m8701;v24875/m8586 v27325/m859\
      4 v27798/m8599 v29264/m8602 v27790/m8607 v29246/m8610 v35762/m8628 v36026/m8639 v27311/m\
      8646 v37232/m8658 v29225/m8662 v38930/m8667 v29215/m8671 v38920/m8676 v36006/m8687 v4432\
      1/m8703;v24883/m8585 v27331/m8594 v27807/m8599 v29267/m8602 v27808/m8607 v29261/m8610 v3\
      5764/m8628 v36031/m8640 v27322/m8645 v37243/m8657 v29229/m8662 v38942/m8667 v29232/m867\
      1 v38943/m8676 v36009/m8688 v44331/m8704"

/-- The block column at an offset from column 000 in row 055. -/
noncomputable def Row055From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 055 from column 000. -/
def Row055From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 55) (Row055From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row055From000Witnesses[j.val]?.getD []) (Row055From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 055 from column 000. -/
abbrev Row055From000Claim (j : Fin 60) : Prop := Row055From000Test j = true

theorem Row055From000Tail : ∀ j : Fin 5, Row055From000Claim (indexAfter (n := 60) 55 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row055From000Test (indexAfter (n := 60) 55 j))
    (by checked_rfl)

theorem Row055From000Check : ∀ j : Fin 60, 55 ≤ j.val + 0 → Row055From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 55) Row055From000Tail j hupper


theorem Row055From000OK (j : Fin 60) (hupper : 55 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 55).val] = some F ∧
      decodeFlag root block.flags[(Row055From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row055From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row055From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block033.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block033.Rows056From000

open EN.Certificate.ReplayGluingRows.Block033



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24869 v27302 v27782 v29203 v27782 v29\
    203 v35757 v35998 v27302 v37225 v29203 v38911 v29203 v38911 v35998 v44314;v24870 v27303 v2778\
    3 v29204 v27784 v29206 v35759 v36000 v27305 v37226 v29207 v38912 v29211 v38913 v36002 v44315;v\
    24870 v27305 v27784 v29211 v27783 v29207 v35759 v36002 v27303 v37226 v29206 v38913 v29204 v389\
    12 v36000 v44315;v24872 v27308 v27787 v29213 v27787 v29210 v35760 v36003 v27308 v37229 v29210 \
    v38917 v29213 v38917 v36003 v44318"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24869/m8586 v27302/m8593 v27782/m859\
    9 v29203/m8602 v27782/m8607 v29203/m8610 v35757/m8622 v35998/m8637 v27302/m8646 v37225/m8658 v\
    29203/m8662 v38911/m8667 v29203/m8671 v38911/m8676 v35998/m8685 v44314/m8702;v24870/m8583 v273\
    03/m8593 v27783/m8598 v29204/m8602 v27784/m8606 v29206/m8610 v35759/m8623 v36000/m8638 v27305/\
    m8645 v37226/m8655 v29207/m8662 v38912/m8666 v29211/m8671 v38913/m8675 v36002/m8686 v44315/m87\
    01;v24870/m8586 v27305/m8594 v27784/m8599 v29211/m8602 v27783/m8607 v29207/m8610 v35759/m8628 \
    v36002/m8639 v27303/m8646 v37226/m8658 v29206/m8662 v38913/m8667 v29204/m8671 v38912/m8676 v36\
    000/m8687 v44315/m8703;v24872/m8585 v27308/m8594 v27787/m8599 v29213/m8602 v27787/m8606 v29210\
    /m8610 v35760/m8625 v36003/m8640 v27308/m8645 v37229/m8657 v29210/m8662 v38917/m8667 v29213/m8\
    671 v38917/m8675 v36003/m8688 v44318/m8704"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 056 from column 000. -/
def Row056From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 56) (Row056From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row056From000Witnesses[j.val]?.getD []) (Row056From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 056 from column 000. -/
abbrev Row056From000Claim (j : Fin 60) : Prop := Row056From000Test j = true

theorem Row056From000Tail : ∀ j : Fin 4, Row056From000Claim (indexAfter (n := 60) 56 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row056From000Test (indexAfter (n := 60) 56 j))
    (by checked_rfl)

theorem Row056From000Check : ∀ j : Fin 60, 56 ≤ j.val + 0 → Row056From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 56) Row056From000Tail j hupper


theorem Row056From000OK (j : Fin 60) (hupper : 56 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 56).val] = some F ∧
      decodeFlag root block.flags[(Row056From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row056From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874 v27310 v27789 v29216 v27789 v2\
    9216 v35767 v36012 v27324 v37231 v29245 v38919 v29245 v38919 v36024 v44320;v24876 v27312 v2779\
    9 v29238 v27791 v29217 v35768 v36014 v27312 v37233 v29238 v38931 v29217 v38921 v36014 v44322;v\
    24879 v27316 v27803 v29240 v27795 v29220 v35770 v36016 v27328 v37237 v29260 v38936 v29247 v389\
    26 v36025 v44326"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874/m8584 v27310/m8593 v27789/m859\
    8 v29216/m8602 v27789/m8606 v29216/m8610 v35767/m8622 v36012/m8637 v27324/m8646 v37231/m8656 v\
    29245/m8662 v38919/m8666 v29245/m8671 v38919/m8675 v36024/m8685 v44320/m8700;v24876/m8586 v273\
    12/m8594 v27799/m8599 v29238/m8602 v27791/m8607 v29217/m8610 v35768/m8624 v36014/m8639 v27312/\
    m8646 v37233/m8658 v29238/m8662 v38931/m8667 v29217/m8671 v38921/m8676 v36014/m8687 v44322/m87\
    03;v24879/m8584 v27316/m8594 v27803/m8598 v29240/m8602 v27795/m8606 v29220/m8610 v35770/m8624 \
    v36016/m8639 v27328/m8646 v37237/m8656 v29260/m8662 v38936/m8666 v29247/m8671 v38926/m8675 v36\
    025/m8687 v44326/m8705"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 057 from column 000. -/
def Row057From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 57) (Row057From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row057From000Witnesses[j.val]?.getD []) (Row057From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 057 from column 000. -/
abbrev Row057From000Claim (j : Fin 60) : Prop := Row057From000Test j = true

theorem Row057From000Tail : ∀ j : Fin 3, Row057From000Claim (indexAfter (n := 60) 57 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row057From000Test (indexAfter (n := 60) 57 j))
    (by checked_rfl)

theorem Row057From000Check : ∀ j : Fin 60, 57 ≤ j.val + 0 → Row057From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 57) Row057From000Tail j hupper


theorem Row057From000OK (j : Fin 60) (hupper : 57 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 57).val] = some F ∧
      decodeFlag root block.flags[(Row057From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row057From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block033.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block033.Rows056From000

open EN.Certificate.ReplayGluingRows.Block033



/-- The pattern keys and flag relabelings for row 058 starting at column 000. -/
noncomputable def Row058From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874 v27324 v27789 v29245 v27789 v\
    29245 v35767 v36024 v27310 v37231 v29216 v38919 v29216 v38919 v36012 v44320;v24879 v27328 v277\
    95 v29247 v27803 v29260 v35770 v36025 v27316 v37237 v29220 v38926 v29240 v38936 v36016 v44326"

/-- The serialization and relabeling witnesses for row 058 from column 000. -/
noncomputable def Row058From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874/m8586 v27324/m8593 v27789/m85\
    99 v29245/m8602 v27789/m8607 v29245/m8610 v35767/m8626 v36024/m8637 v27310/m8646 v37231/m8658 \
    v29216/m8662 v38919/m8667 v29216/m8671 v38919/m8676 v36012/m8685 v44320/m8702;v24879/m8585 v27\
    328/m8593 v27795/m8599 v29247/m8602 v27803/m8607 v29260/m8610 v35770/m8627 v36025/m8638 v27316\
    /m8645 v37237/m8657 v29220/m8662 v38926/m8667 v29240/m8671 v38936/m8676 v36016/m8686 v44326/m8\
    706"

/-- The block column at an offset from column 000 in row 058. -/
noncomputable def Row058From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 058 from column 000. -/
def Row058From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 58) (Row058From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row058From000Witnesses[j.val]?.getD []) (Row058From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 058 from column 000. -/
abbrev Row058From000Claim (j : Fin 60) : Prop := Row058From000Test j = true

theorem Row058From000Tail : ∀ j : Fin 2, Row058From000Claim (indexAfter (n := 60) 58 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row058From000Test (indexAfter (n := 60) 58 j))
    (by checked_rfl)

theorem Row058From000Check : ∀ j : Fin 60, 58 ≤ j.val + 0 → Row058From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 58) Row058From000Tail j hupper


theorem Row058From000OK (j : Fin 60) (hupper : 58 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 58).val] = some F ∧
      decodeFlag root block.flags[(Row058From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row058From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row058From000Check j hupper)



/-- The pattern keys and flag relabelings for row 059 starting at column 000. -/
noncomputable def Row059From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24885 v27335 v27812 v29262 v27812 \
    v29262 v35773 v36030 v27335 v37249 v29262 v38953 v29262 v38953 v36030 v44338"

/-- The serialization and relabeling witnesses for row 059 from column 000. -/
noncomputable def Row059From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24885/m8586 v27335/m8593 v27812/m8\
    599 v29262/m8602 v27812/m8607 v29262/m8610 v35773/m8622 v36030/m8637 v27335/m8646 v37249/m865\
    8 v29262/m8662 v38953/m8667 v29262/m8671 v38953/m8676 v36030/m8685 v44338/m8702"

/-- The block column at an offset from column 000 in row 059. -/
noncomputable def Row059From000Column (j : Fin 60) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 059 from column 000. -/
def Row059From000Test (j : Fin 60) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 59) (Row059From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row059From000Witnesses[j.val]?.getD []) (Row059From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 059 from column 000. -/
abbrev Row059From000Claim (j : Fin 60) : Prop := Row059From000Test j = true

theorem Row059From000Tail : ∀ j : Fin 1, Row059From000Claim (indexAfter (n := 60) 59 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row059From000Test (indexAfter (n := 60) 59 j))
    (by checked_rfl)

theorem Row059From000Check : ∀ j : Fin 60, 59 ≤ j.val + 0 → Row059From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 59) Row059From000Tail j hupper


theorem Row059From000OK (j : Fin 60) (hupper : 59 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 59).val] = some F ∧
      decodeFlag root block.flags[(Row059From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row059From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row059From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block033.Rows056From000
end
