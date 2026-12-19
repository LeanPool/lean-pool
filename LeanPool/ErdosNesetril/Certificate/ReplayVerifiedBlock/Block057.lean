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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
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
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P022
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P024
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block055Matrix

/-! Check gluing witnesses and assemble the verified table for block 057. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock057.B0000 -/
section
/- ENReplay.Batches.GluingBlock057.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows000From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02526 v02696;v02539 v02751;v02717 v03\
    055;v02586 v02882;v02738 v03000;v02675 v02979;v02527 v02711;v05442 v05574 v07588 v07672;v0254\
    2 v02766;v05435 v05609 v07616 v07700;v05459 v05637 v07616 v07700;v02727 v03070;v05665 v05809 v\
    07861 v08061;v02596 v02897;v05525 v05726 v07743 v07943;v02745 v03015;v05602 v05773 v07775 v079\
    75;v02690 v02994;v05567 v05766 v07815 v08015;v05630 v05790 v07815 v08015;v07594 v07841 v10399 \
    v10719;v07601 v07848 v10380 v10712;v07607 v07801 v10347 v10572;v07581 v07768 v10333 v10614;v07\
    612 v07808 v10300 v10523;v09492 v09600 v09792 v10044;v09496 v09607 v09785 v10037;v09501 v0958\
    6 v09796 v10023;v09504 v09560 v09774 v10002;v09758 v10030 v10956 v11065"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01372/m8852 v02149/m8879;v01309/m8853 v02065/m8880;v01388/m8853 v02181/m8880;v02513/m8866 v02\
    772/m8885;v02526/m8866 v02696/m8884;v02539/m8864 v02751/m8884;v02717/m8869 v03055/m8886;v02586\
    /m8869 v02882/m8886;v02738/m8869 v03000/m8887;v02675/m8870 v02979/m8886;v02527/m8866 v02711/m8\
    884;v05442/m9466 v05574/m8964 v07588/m9197 v07672/m9198;v02542/m8864 v02766/m8884;v05435/m894\
    6 v05609/m8964 v07616/m9197 v07700/m9198;v05459/m8946 v05637/m8964 v07616/m9523 v07700/m9563;v\
    02727/m8869 v03070/m8886;v05665/m9467 v05809/m9498 v07861/m9525 v08061/m9565;v02596/m8869 v028\
    97/m8886;v05525/m9467 v05726/m9498 v07743/m9525 v07943/m9565;v02745/m8869 v03015/m8887;v05602/\
    m9467 v05773/m9499 v07775/m9525 v07975/m9565;v02690/m8870 v02994/m8886;v05567/m9467 v05766/m94\
    98 v07815/m9525 v08015/m9565;v05630/m9467 v05790/m9498 v07815/m9526 v08015/m9566;v07594/m9468 \
    v07841/m9500 v10399/m9527 v10719/m9567;v07601/m9468 v07848/m9500 v10380/m9527 v10712/m9567;v07\
    607/m9468 v07801/m9500 v10347/m9528 v10572/m9567;v07581/m9470 v07768/m9500 v10333/m9527 v10614\
    /m9567;v07612/m9468 v07808/m9501 v10300/m9527 v10523/m9567;v09492/m9486 v09600/m9508 v09792/m9\
    552 v10044/m9587;v09496/m9486 v09607/m9509 v09785/m9553 v10037/m9587;v09501/m9484 v09586/m950\
    8 v09796/m9552 v10023/m9587;v09504/m9486 v09560/m9508 v09774/m9552 v10002/m9587;v09758/m9490 v\
    10030/m9510 v10956/m9556 v11065/m9588"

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
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02662;v02539 v02675;v02641 v03034;v025\
      65 v02861;v02675 v02958;v02662 v02958;v02546 v02669;v05428 v05560 v07577 v07661;v02546 v\
      02685;v05428 v05595 v07581 v07665;v05454 v05623 v07581 v07665;v02651 v03049;v05651 v0580\
      2 v07835 v08035;v02575 v02876;v05518 v05719 v07730 v07930;v02685 v02973;v05595 v05759 v0\
      7762 v07962;v02669 v02973;v05560 v05759 v07794 v07994;v05623 v05785 v07794 v07994;v0757\
      0 v07828 v10366 v10649;v07570 v07828 v10359 v10642;v07581 v07794 v10319 v10544;v07577 v0\
      7762 v10319 v10586;v07581 v07794 v10288 v10495;v09496 v09567 v09785 v09939;v09504 v0956\
      0 v09781 v09932;v09504 v09553 v09774 v09925;v09501 v09548 v09770 v09918;v09765 v09995 v1\
      0939 v11033"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01293/m8852 v02049/m8879;v01351/m8852 v02128/m8879;v02526/m8862 v02696/m8885;v02539/m88\
      67 v02662/m8885;v02539/m8863 v02675/m8885;v02641/m8869 v03034/m8886;v02565/m8869 v02861/\
      m8886;v02675/m8869 v02958/m8887;v02662/m8869 v02958/m8886;v02546/m8867 v02669/m8885;v054\
      28/m9466 v05560/m8964 v07577/m8989 v07661/m9011;v02546/m8863 v02685/m8885;v05428/m8946 v\
      05595/m8964 v07581/m8989 v07665/m9011;v05454/m8946 v05623/m8964 v07581/m9524 v07665/m956\
      4;v02651/m8869 v03049/m8886;v05651/m9467 v05802/m9498 v07835/m9525 v08035/m9565;v02575/m\
      8869 v02876/m8886;v05518/m9467 v05719/m9498 v07730/m9525 v07930/m9565;v02685/m8869 v0297\
      3/m8887;v05595/m9467 v05759/m9499 v07762/m9525 v07962/m9565;v02669/m8869 v02973/m8886;v0\
      5560/m9467 v05759/m9498 v07794/m9525 v07994/m9565;v05623/m9467 v05785/m9498 v07794/m952\
      6 v07994/m9566;v07570/m9468 v07828/m9500 v10366/m9527 v10649/m9567;v07570/m9469 v07828/m\
      9501 v10359/m9527 v10642/m9567;v07581/m9468 v07794/m9500 v10319/m9528 v10544/m9567;v0757\
      7/m9468 v07762/m9500 v10319/m9527 v10586/m9567;v07581/m9469 v07794/m9501 v10288/m9527 v1\
      0495/m9567;v09496/m9482 v09567/m9509 v09785/m9554 v09939/m9587;v09504/m9488 v09560/m950\
      9 v09781/m9553 v09932/m9587;v09504/m9487 v09553/m9509 v09774/m9554 v09925/m9587;v09501/m\
      9485 v09548/m9509 v09770/m9552 v09918/m9587;v09765/m9490 v09995/m9510 v10939/m9556 v1103\
      3/m9588"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows000From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02539 v02675;v02526 v02738;v02751 v03076;v02607 v02903;v02751 v\
    02979;v02696 v03000;v02542 v02690;v05435 v05567 v07581 v07665;v02527 v02745;v05442 v05602 v076\
    07 v07691;v05459 v05630 v07612 v07696;v02761 v03085;v05672 v05816 v07854 v08054;v02614 v02918;\
    v05532 v05733 v07736 v07936;v02766 v02994;v05609 v05766 v07768 v07968;v02711 v03015;v05574 v05\
    773 v07801 v08001;v05637 v05790 v07808 v08008;v07616 v07854 v10406 v10698;v07616 v07854 v1039\
    2 v10691;v07616 v07815 v10333 v10558;v07588 v07775 v10347 v10600;v07616 v07815 v10300 v10509;v\
    09504 v09593 v09774 v09974;v09501 v09586 v09770 v09967;v09496 v09581 v09785 v09960;v09504 v095\
    53 v09781 v09953;v09774 v10016 v10967 v11058"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01430/m8852 v02260/m8879;v02539/m8865 v02751/m8885;v02539/m8868 v02675/m8884;v02526/m8865 v\
    02738/m8885;v02751/m8869 v03076/m8886;v02607/m8869 v02903/m8886;v02751/m8870 v02979/m8887;v026\
    96/m8870 v03000/m8886;v02542/m8868 v02690/m8884;v05435/m9466 v05567/m8964 v07581/m9197 v07665/\
    m9198;v02527/m8865 v02745/m8885;v05442/m8946 v05602/m8964 v07607/m8989 v07691/m9011;v05459/m94\
    66 v05630/m8964 v07612/m8989 v07696/m9011;v02761/m8869 v03085/m8886;v05672/m9467 v05816/m9498 \
    v07854/m9525 v08054/m9565;v02614/m8869 v02918/m8886;v05532/m9467 v05733/m9498 v07736/m9525 v07\
    936/m9565;v02766/m8870 v02994/m8887;v05609/m9467 v05766/m9499 v07768/m9525 v07968/m9565;v02711\
    /m8870 v03015/m8886;v05574/m9467 v05773/m9498 v07801/m9525 v08001/m9565;v05637/m9467 v05790/m9\
    499 v07808/m9526 v08008/m9566;v07616/m9468 v07854/m9500 v10406/m9527 v10698/m9567;v07616/m946\
    9 v07854/m9501 v10392/m9527 v10691/m9567;v07616/m9470 v07815/m9500 v10333/m9528 v10558/m9567;v\
    07588/m9470 v07775/m9500 v10347/m9527 v10600/m9567;v07616/m9471 v07815/m9501 v10300/m9528 v105\
    09/m9567;v09504/m9489 v09593/m9509 v09774/m9555 v09974/m9587;v09501/m9489 v09586/m9509 v09770/\
    m9553 v09967/m9587;v09496/m9483 v09581/m9509 v09785/m9555 v09960/m9587;v09504/m9485 v09553/m95\
    08 v09781/m9552 v09953/m9587;v09774/m9490 v10016/m9510 v10967/m9557 v11058/m9588"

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
    ";;;v01372 v02149;v01309 v02065;v01388 v02181;v02717 v03055;v02738 v03000;v02586 v02882;v02675 \
    v02979;v01315 v02075;v05001 v05248 v07432 v07522;v01394 v02191;v05030 v05325 v07462 v07552;v05\
    051 v05353 v07462 v07552;v02727 v03070;v05665 v05809 v07861 v08061;v02745 v03015;v05602 v0577\
    3 v07775 v07975;v02596 v02897;v05525 v05726 v07743 v07943;v02690 v02994;v05567 v05766 v07815 v\
    08015;v05630 v05790 v07815 v08015;v09758 v10030 v10956 v11065;v09785 v10037 v10962 v11071;v097\
    47 v09890 v10939 v11033;v09770 v09967 v10967 v11058;v09781 v09932 v10949 v11040;v05449 v06298 \
    v08274 v08761;v05421 v06263 v08239 v08719;v05454 v06312 v08291 v08796;v05459 v06319 v08284 v08\
    789;v07594 v07841 v10399 v10719"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01372/m8871 v02149/m8888;v01309/m8872 v02065/m8889;v01388/m8872 v02181/m8889;v02717/m\
      8874 v03055/m8893;v02738/m8874 v03000/m8892;v02586/m8874 v02882/m8893;v02675/m8875 v0297\
      9/m8893;v01315/m8872 v02075/m8889;v05001/m8947 v05248/m8965 v07432/m9529 v07522/m9568;v0\
      1394/m8872 v02191/m8889;v05030/m9472 v05325/m8965 v07462/m9529 v07552/m9568;v05051/m894\
      7 v05353/m8965 v07462/m9531 v07552/m9570;v02727/m8874 v03070/m8893;v05665/m9473 v05809/m\
      9503 v07861/m9533 v08061/m9572;v02745/m8874 v03015/m8892;v05602/m9473 v05773/m9502 v0777\
      5/m9533 v07975/m9572;v02596/m8874 v02897/m8893;v05525/m9473 v05726/m9503 v07743/m9533 v0\
      7943/m9572;v02690/m8875 v02994/m8893;v05567/m9473 v05766/m9503 v07815/m9533 v08015/m9572\
      \x3bv05630/m9473 v05790/m9503 v07815/m9534 v08015/m9573;v09758/m9478 v10030/m9506 v10956\
      /m9546 v11065/m9581;v09785/m9478 v10037/m9506 v10962/m9546 v11071/m9581;v09747/m9478 v09\
      890/m9506 v10939/m9547 v11033/m9582;v09770/m9476 v09967/m9506 v10967/m9543 v11058/m9582;\
      v09781/m9477 v09932/m9506 v10949/m9549 v11040/m9584;v05449/m9491 v06298/m9511 v08274/m95\
      59 v08761/m9589;v05421/m9491 v06263/m9511 v08239/m9558 v08719/m9589;v05454/m9491 v06312/\
      m9511 v08291/m9559 v08796/m9589;v05459/m9492 v06319/m9511 v08284/m9558 v08789/m9589;v075\
      94/m9495 v07841/m9514 v10399/m9561 v10719/m9592"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows000From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01293 v02049;v01351 v02128;v02641 v03034;v02675 v02958;v02565 v02861;v02662 v02958;v\
      01296 v02055;v04994 v05241 v07420 v07510;v01354 v02134;v05026 v05318 v07425 v07515;v0503\
      0 v05346 v07425 v07515;v02651 v03049;v05651 v05802 v07835 v08035;v02685 v02973;v05595 v0\
      5759 v07762 v07962;v02575 v02876;v05518 v05719 v07730 v07930;v02669 v02973;v05560 v0575\
      9 v07794 v07994;v05623 v05785 v07794 v07994;v09765 v09995 v10939 v11033;v09774 v10002 v1\
      0949 v11040;v09747 v09876 v10933 v11015;v09781 v09953 v10949 v11026;v09770 v09918 v1094\
      6 v11021;v05421 v06221 v08239 v08670;v05416 v06214 v08234 v08663;v05428 v06235 v08267 v0\
      8705;v05435 v06242 v08260 v08698;v07570 v07828 v10366 v10649"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01293/m8871 v02049/m8888;v01351/m8871 v02128/m8888;v02641/m8874 v03034/m8893;v02675/\
      m8874 v02958/m8892;v02565/m8874 v02861/m8893;v02662/m8874 v02958/m8893;v01296/m8871 v020\
      55/m8888;v04994/m8947 v05241/m8965 v07420/m8990 v07510/m9012;v01354/m8871 v02134/m8888;v\
      05026/m8947 v05318/m8965 v07425/m8990 v07515/m9012;v05030/m8947 v05346/m8965 v07425/m953\
      0 v07515/m9569;v02651/m8874 v03049/m8893;v05651/m9473 v05802/m9503 v07835/m9533 v08035/m\
      9572;v02685/m8874 v02973/m8892;v05595/m9473 v05759/m9502 v07762/m9533 v07962/m9572;v0257\
      5/m8874 v02876/m8893;v05518/m9473 v05719/m9503 v07730/m9533 v07930/m9572;v02669/m8874 v0\
      2973/m8893;v05560/m9473 v05759/m9503 v07794/m9533 v07994/m9572;v05623/m9473 v05785/m950\
      3 v07794/m9534 v07994/m9573;v09765/m9478 v09995/m9506 v10939/m9546 v11033/m9581;v09774/m\
      9479 v10002/m9506 v10949/m9546 v11040/m9581;v09747/m9479 v09876/m9506 v10933/m9546 v1101\
      5/m9581;v09781/m9476 v09953/m9506 v10949/m9542 v11026/m9581;v09770/m9477 v09918/m9506 v1\
      0946/m9542 v11021/m9581;v05421/m9492 v06221/m9511 v08239/m9559 v08670/m9589;v05416/m949\
      1 v06214/m9511 v08234/m9559 v08663/m9589;v05428/m9492 v06235/m9511 v08267/m9559 v08705/m\
      9589;v05435/m9492 v06242/m9511 v08260/m9559 v08698/m9589;v07570/m9495 v07828/m9514 v1036\
      6/m9561 v10649/m9592"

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
    ";;;;;v01430 v02260;v02751 v03076;v02751 v02979;v02607 v02903;v02696 v03000;v01357 v02138;v0500\
    8 v05255 v07425 v07515;v01433 v02266;v05037 v05332 v07451 v07541;v05055 v05360 v07457 v07547;v\
    02761 v03085;v05672 v05816 v07854 v08054;v02766 v02994;v05609 v05766 v07768 v07968;v02614 v029\
    18;v05532 v05733 v07736 v07936;v02711 v03015;v05574 v05773 v07801 v08001;v05637 v05790 v07808 \
    v08008;v09774 v10016 v10967 v11058;v09796 v10023 v10967 v11058;v09754 v09883 v10949 v11026;v09\
    785 v09960 v10962 v11053;v09774 v09925 v10949 v11026;v05459 v06326 v08284 v08782;v05435 v0629\
    1 v08260 v08740;v05471 v06375 v08325 v08880;v05485 v06389 v08320 v08873;v07616 v07854 v10406 v\
    10698"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01430/m8871 v02260/m8888;v02751/m8874 v03076/m8893;v02751/m8875 v02979/m8892;v02607/m887\
    4 v02903/m8893;v02696/m8875 v03000/m8893;v01357/m8872 v02138/m8889;v05008/m8947 v05255/m8965 v\
    07425/m9529 v07515/m9568;v01433/m8871 v02266/m8888;v05037/m9472 v05332/m8965 v07451/m8990 v075\
    41/m9012;v05055/m9472 v05360/m8965 v07457/m8990 v07547/m9012;v02761/m8874 v03085/m8893;v05672/\
    m9473 v05816/m9503 v07854/m9533 v08054/m9572;v02766/m8875 v02994/m8892;v05609/m9473 v05766/m95\
    02 v07768/m9533 v07968/m9572;v02614/m8874 v02918/m8893;v05532/m9473 v05733/m9503 v07736/m9533 \
    v07936/m9572;v02711/m8875 v03015/m8893;v05574/m9473 v05773/m9503 v07801/m9533 v08001/m9572;v05\
    637/m9473 v05790/m9502 v07808/m9534 v08008/m9573;v09774/m9478 v10016/m9506 v10967/m9542 v11058\
    /m9581;v09796/m9476 v10023/m9506 v10967/m9544 v11058/m9583;v09754/m9477 v09883/m9506 v10949/m9\
    543 v11026/m9582;v09785/m9476 v09960/m9506 v10962/m9542 v11053/m9581;v09774/m9477 v09925/m950\
    6 v10949/m9545 v11026/m9584;v05459/m9491 v06326/m9511 v08284/m9559 v08782/m9589;v05435/m9491 v\
    06291/m9511 v08260/m9558 v08740/m9589;v05471/m9491 v06375/m9511 v08325/m9559 v08880/m9589;v054\
    85/m9491 v06389/m9511 v08320/m9559 v08873/m9589;v07616/m9495 v07854/m9514 v10406/m9561 v10698/\
    m9592"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows000From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v03246 v03492;v02644 v03040;v06249 v06501 v078\
    35 v08035;v02754 v03080;v06291 v06543 v07854 v08054;v06326 v06578 v07854 v08054;v03269 v03515;\
    v06805 v07005 v08133 v08223;v03212 v03458;v06703 v06903 v08101 v08191;v03212 v03458;v06703 v06\
    903 v08101 v08191;v03257 v03503;v06735 v06935 v08127 v08217;v06760 v06960 v08127 v08217;v1037\
    3 v10705 v11243 v11468;v10380 v10712 v11250 v11475;v10293 v10516 v11216 v11441;v10326 v10607 v\
    11236 v11461;v10340 v10565 v11223 v11448;v09574 v09732 v10009 v10204;v09541 v09713 v09988 v101\
    85;v09586 v09739 v10023 v10211;v09593 v09725 v10016 v10197;v10373 v10705 v11243 v11468"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03262/m8876 v03508/m8894;v03197/m8877 v03443/m8895;v03197/m8878 v03443/m8896;v03246/m88\
    77 v03492/m8895;v02644/m8873 v03040/m8891;v06249/m8948 v06501/m8966 v07835/m8991 v08035/m9013;\
    v02754/m8873 v03080/m8891;v06291/m8948 v06543/m8966 v07854/m8991 v08054/m9013;v06326/m8948 v06\
    578/m8966 v07854/m9532 v08054/m9571;v03269/m8876 v03515/m8894;v06805/m9474 v07005/m9504 v08133\
    /m9535 v08223/m9574;v03212/m8877 v03458/m8895;v06703/m9474 v06903/m9504 v08101/m9536 v08191/m9\
    575;v03212/m8878 v03458/m8896;v06703/m9475 v06903/m9505 v08101/m9540 v08191/m9579;v03257/m887\
    7 v03503/m8895;v06735/m9474 v06935/m9504 v08127/m9536 v08217/m9575;v06760/m9474 v06960/m9504 v\
    08127/m9538 v08217/m9577;v10373/m9480 v10705/m9507 v11243/m9550 v11468/m9585;v10380/m9480 v107\
    12/m9507 v11250/m9550 v11475/m9585;v10293/m9480 v10516/m9507 v11216/m9550 v11441/m9585;v10326/\
    m9480 v10607/m9507 v11236/m9550 v11461/m9585;v10340/m9481 v10565/m9507 v11223/m9551 v11448/m95\
    86;v09574/m9493 v09732/m9513 v10009/m9560 v10204/m9591;v09541/m9493 v09713/m9513 v09988/m9560 \
    v10185/m9591;v09586/m9493 v09739/m9513 v10023/m9560 v10211/m9591;v09593/m9493 v09725/m9512 v10\
    016/m9560 v10197/m9590;v10373/m9496 v10705/m9515 v11243/m9562 v11468/m9593"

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
    ";;;;;;;v03147 v03393;v03163 v03409;v03176 v03422;v02678 v02968;v06235 v06487 v07762 v07962;v02\
    757 v02989;v06277 v06529 v07768 v07968;v06312 v06564 v07768 v07968;v03207 v03453;v06786 v0698\
    6 v08101 v08191;v03157 v03403;v06682 v06882 v08085 v08175;v03170 v03416;v06689 v06889 v08090 v\
    08180;v03186 v03432;v06722 v06922 v08094 v08184;v06747 v06947 v08094 v08184;v10359 v10642 v111\
    08 v11333;v10366 v10649 v11108 v11333;v10288 v10495 v11095 v11320;v10319 v10586 v11102 v11327;\
    v10319 v10544 v11095 v11320;v09581 v09699 v09960 v10171;v09553 v09692 v09953 v10164;v09593 v09\
    685 v09974 v10157;v09586 v09678 v09967 v10150;v10387 v10670 v11156 v11381"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03147/m8876 v03393/m8894;v03163/m8876 v03409/m8894;v03176/m8876 v03422/m8894;v026\
      78/m8873 v02968/m8890;v06235/m8948 v06487/m8966 v07762/m8991 v07962/m9013;v02757/m9015 v\
      02989/m8890;v06277/m8948 v06529/m8966 v07768/m8991 v07968/m9013;v06312/m8948 v06564/m896\
      6 v07768/m9532 v07968/m9571;v03207/m8876 v03453/m8894;v06786/m9474 v06986/m9504 v08101/m\
      9535 v08191/m9574;v03157/m8876 v03403/m8894;v06682/m9474 v06882/m9504 v08085/m9535 v0817\
      5/m9574;v03170/m8876 v03416/m8894;v06689/m9475 v06889/m9505 v08090/m9535 v08180/m9574;v0\
      3186/m8876 v03432/m8894;v06722/m9474 v06922/m9504 v08094/m9535 v08184/m9574;v06747/m947\
      4 v06947/m9504 v08094/m9537 v08184/m9576;v10359/m9480 v10642/m9507 v11108/m9550 v11333/m\
      9585;v10366/m9480 v10649/m9507 v11108/m9551 v11333/m9586;v10288/m9481 v10495/m9507 v1109\
      5/m9550 v11320/m9585;v10319/m9480 v10586/m9507 v11102/m9550 v11327/m9585;v10319/m9481 v1\
      0544/m9507 v11095/m9551 v11320/m9586;v09581/m9494 v09699/m9512 v09960/m9560 v10171/m9590\
      \x3bv09553/m9493 v09692/m9512 v09953/m9560 v10164/m9590;v09593/m9494 v09685/m9512 v09974\
      /m9560 v10157/m9590;v09586/m9494 v09678/m9512 v09967/m9560 v10150/m9590;v10387/m9497 v10\
      670/m9515 v11156/m9562 v11381/m9593"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows008From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03176 v03422;v02568 v02867;v06228 v06480 v07730 v07930;v02610 v02909;v0\
    6270 v06522 v07736 v07936;v06305 v06557 v07736 v07936;v03207 v03453;v06786 v06986 v08101 v0819\
    1;v03170 v03416;v06689 v06889 v08090 v08180;v03157 v03403;v06682 v06882 v08085 v08175;v03186 v\
    03432;v06722 v06922 v08094 v08184;v06747 v06947 v08094 v08184;v10387 v10670 v11156 v11381;v103\
    92 v10677 v11163 v11388;v10293 v10502 v11135 v11360;v10340 v10593 v11149 v11374;v10326 v10551 \
    v11142 v11367;v09520 v09645 v09834 v10091;v09513 v09638 v09827 v10084;v09527 v09659 v09848 v10\
    105;v09527 v09652 v09841 v10098;v10359 v10642 v11108 v11333"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03147/m9016 v03393/m9018;v03176/m9016 v03422/m9018;v02568/m8873 v02867/m8891;v06228/m\
    8948 v06480/m8966 v07730/m8991 v07930/m9013;v02610/m8873 v02909/m8891;v06270/m8948 v06522/m896\
    6 v07736/m8991 v07936/m9013;v06305/m8948 v06557/m8966 v07736/m9532 v07936/m9571;v03207/m9016 v\
    03453/m9018;v06786/m9475 v06986/m9505 v08101/m9539 v08191/m9578;v03170/m9016 v03416/m9018;v066\
    89/m9474 v06889/m9504 v08090/m9539 v08180/m9578;v03157/m9016 v03403/m9018;v06682/m9475 v06882/\
    m9505 v08085/m9539 v08175/m9578;v03186/m9016 v03432/m9018;v06722/m9475 v06922/m9505 v08094/m95\
    39 v08184/m9578;v06747/m9475 v06947/m9505 v08094/m9541 v08184/m9580;v10387/m9481 v10670/m9507 \
    v11156/m9550 v11381/m9585;v10392/m9481 v10677/m9507 v11163/m9550 v11388/m9585;v10293/m9481 v10\
    502/m9507 v11135/m9550 v11360/m9585;v10340/m9480 v10593/m9507 v11149/m9550 v11374/m9585;v10326\
    /m9481 v10551/m9507 v11142/m9550 v11367/m9585;v09520/m9493 v09645/m9513 v09834/m9560 v10091/m9\
    591;v09513/m9493 v09638/m9513 v09827/m9560 v10084/m9591;v09527/m9493 v09659/m9513 v09848/m956\
    0 v10105/m9591;v09527/m9494 v09652/m9513 v09841/m9560 v10098/m9591;v10359/m9496 v10642/m9515 v\
    11108/m9562 v11333/m9593"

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
    ";;;;;;;;;v03234 v03480;v02665 v02964;v06242 v06494 v07794 v07994;v02702 v03006;v06284 v06\
      536 v07801 v08001;v06319 v06571 v07808 v08008;v03253 v03499;v06799 v06999 v08127 v08217;\
      v03191 v03437;v06696 v06896 v08094 v08184;v03191 v03437;v06696 v06896 v08094 v08184;v032\
      41 v03487;v06729 v06929 v08118 v08208;v06754 v06954 v08123 v08213;v10392 v10691 v11189 v\
      11414;v10406 v10698 v11189 v11414;v10300 v10509 v11176 v11401;v10347 v10600 v11183 v1140\
      8;v10333 v10558 v11176 v11401;v09553 v09685 v09925 v10157;v09548 v09678 v09918 v10150;v0\
      9567 v09699 v09939 v10171;v09560 v09692 v09932 v10164;v10392 v10691 v11189 v11414"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03234/m8876 v03480/m8894;v02665/m8873 v02964/m8891;v06242/m8948 v06494/m8966 v0\
      7794/m8991 v07994/m9013;v02702/m9015 v03006/m8891;v06284/m8948 v06536/m8966 v07801/m899\
      1 v08001/m9013;v06319/m8948 v06571/m8966 v07808/m8991 v08008/m9013;v03253/m8876 v03499/m\
      8894;v06799/m9474 v06999/m9504 v08127/m9535 v08217/m9574;v03191/m8877 v03437/m8895;v0669\
      6/m9474 v06896/m9504 v08094/m9536 v08184/m9575;v03191/m8878 v03437/m8896;v06696/m9475 v0\
      6896/m9505 v08094/m9540 v08184/m9579;v03241/m8876 v03487/m8894;v06729/m9474 v06929/m950\
      4 v08118/m9535 v08208/m9574;v06754/m9474 v06954/m9504 v08123/m9535 v08213/m9574;v10392/m\
      9480 v10691/m9507 v11189/m9550 v11414/m9585;v10406/m9481 v10698/m9507 v11189/m9551 v1141\
      4/m9586;v10300/m9481 v10509/m9507 v11176/m9550 v11401/m9585;v10347/m9480 v10600/m9507 v1\
      1183/m9550 v11408/m9585;v10333/m9481 v10558/m9507 v11176/m9551 v11401/m9586;v09553/m949\
      4 v09685/m9513 v09925/m9560 v10157/m9591;v09548/m9494 v09678/m9513 v09918/m9560 v10150/m\
      9591;v09567/m9494 v09699/m9513 v09939/m9560 v10171/m9591;v09560/m9494 v09692/m9513 v0993\
      2/m9560 v10164/m9591;v10392/m9496 v10691/m9515 v11189/m9562 v11414/m9593"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows008From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v01299 v02059;v04997 v05245 v07424 v07514;v01359 v02141;v05028 v05322 v07431 v07521;\
    v05033 v05350 v07431 v07521;v02653 v03052;v05655 v05806 v07839 v08039;v02687 v02977;v05599 v05\
    764 v07766 v07966;v02577 v02879;v05522 v05723 v07734 v07934;v02671 v02976;v05564 v05763 v0779\
    9 v07999;v05627 v05788 v07799 v07999;v09766 v10000 v10942 v11039;v09776 v10007 v10952 v11046;v\
    09749 v09881 v10935 v11020;v09783 v09958 v10955 v11032;v09772 v09923 v10948 v11025;v05424 v062\
    25 v08244 v08675;v05418 v06218 v08237 v08668;v05431 v06239 v08272 v08710;v05438 v06246 v08265 \
    v08703;v07573 v07832 v10370 v10654"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v01299/m8871 v02059/m8888;v04997/m8947 v05245/m8965 v07424/m9529 v07514/m9568;v01359\
    /m8871 v02141/m8888;v05028/m8947 v05322/m8965 v07431/m8990 v07521/m9012;v05033/m8947 v05350/m8\
    965 v07431/m9530 v07521/m9569;v02653/m8874 v03052/m8893;v05655/m9473 v05806/m9503 v07839/m953\
    3 v08039/m9572;v02687/m8874 v02977/m8892;v05599/m9473 v05764/m9502 v07766/m9533 v07966/m9572;v\
    02577/m8874 v02879/m8893;v05522/m9473 v05723/m9503 v07734/m9533 v07934/m9572;v02671/m8874 v029\
    76/m8893;v05564/m9473 v05763/m9503 v07799/m9533 v07999/m9572;v05627/m9473 v05788/m9503 v07799/\
    m9534 v07999/m9573;v09766/m9478 v10000/m9506 v10942/m9546 v11039/m9581;v09776/m9479 v10007/m95\
    06 v10952/m9546 v11046/m9581;v09749/m9479 v09881/m9506 v10935/m9547 v11020/m9582;v09783/m9479 \
    v09958/m9506 v10955/m9542 v11032/m9581;v09772/m9479 v09923/m9506 v10948/m9549 v11025/m9584;v05\
    424/m9492 v06225/m9511 v08244/m9559 v08675/m9589;v05418/m9491 v06218/m9511 v08237/m9558 v08668\
    /m9589;v05431/m9492 v06239/m9511 v08272/m9559 v08710/m9589;v05438/m9492 v06246/m9511 v08265/m9\
    559 v08703/m9589;v07573/m9495 v07832/m9514 v10370/m9561 v10654/m9592"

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
    ";;;;;;;;;;;v16862 v16883 v17059 v17090 v17059 v17090 v17518 v17533 v24630 v24657 v24760 v2481\
    5 v24760 v24815 v25313 v25342;v05010 v05259 v07430 v07520;v16863 v16884 v17060 v17091 v17065 v\
    17096 v17519 v17534 v24632 v24659 v24762 v24817 v24781 v24836 v25315 v25344;v16864 v16885 v170\
    60 v17091 v17070 v17101 v17519 v17534 v24631 v24658 v24761 v24816 v24775 v24830 v25314 v25343;\
    v06254 v06506 v07840 v08040;v16962 v17007 v17327 v17366 v17192 v17231 v17587 v17618 v24919 v24\
    974 v25379 v25415 v25011 v25049 v25515 v25573;v06240 v06492 v07767 v07967;v16944 v16989 v1732\
    5 v17364 v17176 v17215 v17576 v17607 v24905 v24960 v25376 v25412 v25000 v25038 v25501 v25559;v\
    06233 v06485 v07735 v07935;v16937 v16982 v17324 v17363 v17170 v17209 v17571 v17602 v24890 v249\
    45 v25366 v25402 v24991 v25029 v25484 v25542;v06247 v06499 v07800 v08000;v16950 v16995 v17326 \
    v17365 v17182 v17221 v17581 v17612 v24911 v24966 v25377 v25413 v25005 v25043 v25507 v25565;v16\
    955 v17000 v17326 v17365 v17187 v17226 v17581 v17612 v24898 v24953 v25375 v25411 v24999 v2503\
    7 v25493 v25551;v19023 v19068 v19205 v19239 v20227 v20266 v20662 v20681 v27765 v27831 v27796 v\
    27897 v29738 v29804 v29923 v29969;v19024 v19069 v19206 v19240 v20228 v20267 v20663 v20682 v277\
    61 v27827 v27792 v27893 v29736 v29802 v29921 v29967;v19020 v19065 v19202 v19236 v20208 v20247 \
    v20659 v20678 v27763 v27829 v27794 v27895 v29712 v29778 v29918 v29964;v19022 v19067 v19204 v19\
    238 v20220 v20259 v20661 v20680 v27764 v27830 v27795 v27896 v29727 v29793 v29920 v29966;v1902\
    1 v19066 v19203 v19237 v20214 v20253 v20660 v20679 v27760 v27826 v27791 v27892 v29703 v29769 v\
    29909 v29955;v17977 v18024 v18088 v18161 v18964 v19437 v20039 v20078 v24633 v24763 v24660 v248\
    18 v26063 v26599 v28143 v28209;v17976 v18023 v18087 v18160 v18963 v19436 v20038 v20077 v24630 \
    v24760 v24657 v24815 v26062 v26598 v28142 v28208;v17978 v18026 v18090 v18163 v18965 v19439 v20\
    037 v20076 v24634 v24764 v24661 v24819 v26065 v26603 v28141 v28207;v17978 v18025 v18089 v1816\
    2 v18966 v19440 v20036 v20075 v24631 v24761 v24658 v24816 v26066 v26602 v28139 v28205;v18967 v\
    18998 v19106 v19161 v19948 v19973 v20490 v20538 v27765 v27796 v27831 v27897 v27954 v28014 v293\
    90 v29468"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v16862/m9601 v16883/m9627 v17059/m9648 v17090/m9675 v17059/m9699 v17090/m9730 \
      v17518/m9756 v17533/m9810 v24630/m9863 v24657/m9893 v24760/m9918 v24815/m9942 v24760/m99\
      64 v24815/m9984 v25313/m10003 v25342/m10038;v05010/m9458 v05259/m9462 v07430/m9516 v0752\
      0/m9594;v16863/m9601 v16884/m9627 v17060/m9648 v17091/m9675 v17065/m9699 v17096/m9730 v1\
      7519/m9756 v17534/m9810 v24632/m9863 v24659/m9893 v24762/m9918 v24817/m9942 v24781/m996\
      4 v24836/m9984 v25315/m10003 v25344/m10038;v16864/m9601 v16885/m9627 v17060/m9649 v17091\
      /m9676 v17070/m9699 v17101/m9730 v17519/m9758 v17534/m9812 v24631/m9863 v24658/m9893 v24\
      761/m9918 v24816/m9942 v24775/m9964 v24830/m9984 v25314/m10004 v25343/m10039;v06254/m945\
      9 v06506/m9463 v07840/m9517 v08040/m9595;v16962/m9602 v17007/m9628 v17327/m9650 v17366/m\
      9677 v17192/m9701 v17231/m9732 v17587/m9760 v17618/m9814 v24919/m9865 v24974/m9895 v2537\
      9/m9919 v25415/m9943 v25011/m9966 v25049/m9986 v25515/m10006 v25573/m10041;v06240/m9459 \
      v06492/m9463 v07767/m9517 v07967/m9595;v16944/m9602 v16989/m9628 v17325/m9650 v17364/m96\
      77 v17176/m9701 v17215/m9732 v17576/m9760 v17607/m9814 v24905/m9865 v24960/m9895 v25376/\
      m9919 v25412/m9943 v25000/m9965 v25038/m9985 v25501/m10006 v25559/m10041;v06233/m9459 v0\
      6485/m9463 v07735/m9517 v07935/m9595;v16937/m9602 v16982/m9628 v17324/m9650 v17363/m967\
      7 v17170/m9701 v17209/m9732 v17571/m9760 v17602/m9814 v24890/m9865 v24945/m9895 v25366/m\
      9920 v25402/m9944 v24991/m9966 v25029/m9986 v25484/m10006 v25542/m10041;v06247/m9459 v06\
      499/m9463 v07800/m9517 v08000/m9595;v16950/m9602 v16995/m9628 v17326/m9650 v17365/m9677 \
      v17182/m9701 v17221/m9732 v17581/m9760 v17612/m9814 v24911/m9865 v24966/m9895 v25377/m99\
      19 v25413/m9943 v25005/m9966 v25043/m9986 v25507/m10006 v25565/m10041;v16955/m9602 v1700\
      0/m9628 v17326/m9651 v17365/m9678 v17187/m9701 v17226/m9732 v17581/m9762 v17612/m9816 v2\
      4898/m9865 v24953/m9895 v25375/m9919 v25411/m9943 v24999/m9966 v25037/m9986 v25493/m1000\
      7 v25551/m10042;v19023/m9607 v19068/m9633 v19205/m9656 v19239/m9683 v20227/m9706 v20266/\
      m9737 v20662/m9773 v20681/m9827 v27765/m9870 v27831/m9900 v27796/m9923 v27897/m9947 v297\
      38/m9969 v29804/m9989 v29923/m10016 v29969/m10051;v19024/m9607 v19069/m9633 v19206/m965\
      6 v19240/m9683 v20228/m9706 v20267/m9737 v20663/m9773 v20682/m9827 v27761/m9870 v27827/m\
      9900 v27792/m9923 v27893/m9947 v29736/m9969 v29802/m9989 v29921/m10016 v29967/m10051;v19\
      020/m9607 v19065/m9633 v19202/m9656 v19236/m9683 v20208/m9706 v20247/m9737 v20659/m9773 \
      v20678/m9827 v27763/m9870 v27829/m9900 v27794/m9923 v27895/m9947 v29712/m9969 v29778/m99\
      89 v29918/m10016 v29964/m10051;v19022/m9607 v19067/m9633 v19204/m9656 v19238/m9683 v2022\
      0/m9706 v20259/m9737 v20661/m9773 v20680/m9827 v27764/m9870 v27830/m9900 v27795/m9923 v2\
      7896/m9947 v29727/m9969 v29793/m9989 v29920/m10016 v29966/m10051;v19021/m9607 v19066/m96\
      33 v19203/m9656 v19237/m9683 v20214/m9706 v20253/m9737 v20660/m9773 v20679/m9827 v27760/\
      m9870 v27826/m9900 v27791/m9923 v27892/m9947 v29703/m9969 v29769/m9989 v29909/m10017 v29\
      955/m10052;v17977/m9616 v18024/m9637 v18088/m9664 v18161/m9689 v18964/m9714 v19437/m974\
      3 v20039/m9793 v20078/m9847 v24633/m9877 v24763/m9904 v24660/m9928 v24818/m9951 v26063/m\
      9973 v26599/m9993 v28143/m10023 v28209/m10058;v17976/m9616 v18023/m9637 v18087/m9664 v18\
      160/m9689 v18963/m9714 v19436/m9743 v20038/m9793 v20077/m9847 v24630/m9877 v24760/m9904 \
      v24657/m9928 v24815/m9951 v26062/m9973 v26598/m9993 v28142/m10023 v28208/m10058;v17978/m\
      9616 v18026/m9637 v18090/m9664 v18163/m9689 v18965/m9714 v19439/m9743 v20037/m9793 v2007\
      6/m9847 v24634/m9877 v24764/m9904 v24661/m9928 v24819/m9951 v26065/m9973 v26603/m9993 v2\
      8141/m10023 v28207/m10058;v17978/m9615 v18025/m9637 v18089/m9664 v18162/m9689 v18966/m97\
      14 v19440/m9743 v20036/m9793 v20075/m9847 v24631/m9877 v24761/m9904 v24658/m9928 v24816/\
      m9951 v26066/m9973 v26602/m9993 v28139/m10023 v28205/m10058;v18967/m9620 v18998/m9641 v1\
      9106/m9668 v19161/m9693 v19948/m9722 v19973/m9748 v20490/m9798 v20538/m9852 v27765/m988\
      3 v27796/m9909 v27831/m9934 v27897/m9956 v27954/m9977 v28014/m9996 v29390/m10027 v29468/\
      m10061"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock057.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows008From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01436 v02270;v05041 v05336 v07456 v07546;v05059 v05364 v07461 v07551;v02763 v0308\
    7;v05676 v05819 v07859 v08059;v02769 v02998;v05613 v05771 v07773 v07973;v02616 v02921;v05536 v\
    05737 v07741 v07941;v02714 v03018;v05578 v05777 v07806 v08006;v05641 v05795 v07813 v08013;v097\
    75 v10021 v10970 v11064;v09797 v10028 v10970 v11064;v09755 v09888 v10954 v11031;v09789 v09965 \
    v10966 v11057;v09779 v09930 v10954 v11031;v05461 v06330 v08289 v08787;v05437 v06295 v08263 v08\
    745;v05473 v06379 v08330 v08885;v05487 v06393 v08323 v08878;v07619 v07858 v10409 v10703"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01436/m8871 v02270/m8888;v05041/m9472 v05336/m8965 v07456/m9529 v07546/m9568;v050\
    59/m9472 v05364/m8965 v07461/m9531 v07551/m9570;v02763/m8874 v03087/m8893;v05676/m9473 v05819/\
    m9503 v07859/m9533 v08059/m9572;v02769/m8875 v02998/m8892;v05613/m9473 v05771/m9502 v07773/m95\
    33 v07973/m9572;v02616/m8874 v02921/m8893;v05536/m9473 v05737/m9503 v07741/m9533 v07941/m9572;\
    v02714/m8875 v03018/m8893;v05578/m9473 v05777/m9503 v07806/m9533 v08006/m9572;v05641/m9473 v05\
    795/m9502 v07813/m9534 v08013/m9573;v09775/m9478 v10021/m9506 v10970/m9546 v11064/m9581;v09797\
    /m9478 v10028/m9506 v10970/m9548 v11064/m9583;v09755/m9478 v09888/m9506 v10954/m9543 v11031/m9\
    582;v09789/m9476 v09965/m9506 v10966/m9543 v11057/m9582;v09779/m9477 v09930/m9506 v10954/m954\
    5 v11031/m9584;v05461/m9491 v06330/m9511 v08289/m9559 v08787/m9589;v05437/m9491 v06295/m9511 v\
    08263/m9558 v08745/m9589;v05473/m9491 v06379/m9511 v08330/m9559 v08885/m9589;v05487/m9491 v063\
    93/m9511 v08323/m9558 v08878/m9589;v07619/m9495 v07858/m9514 v10409/m9561 v10703/m9592"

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
    ";;;;;;;;;;;;;v16868 v16889 v17066 v17097 v17066 v17097 v17523 v17538 v24642 v24669 v2478\
      3 v24838 v24783 v24838 v25327 v25356;v16869 v16890 v17067 v17098 v17071 v17102 v17524 v1\
      7539 v24638 v24665 v24782 v24837 v24777 v24832 v25323 v25352;v06296 v06548 v07860 v08060\
      \x3bv16965 v17010 v17335 v17374 v17195 v17234 v17590 v17621 v24926 v24981 v25389 v25425 \
      v25014 v25052 v25523 v25581;v06282 v06534 v07774 v07974;v16945 v16990 v17332 v17371 v171\
      77 v17216 v17577 v17608 v24907 v24962 v25383 v25419 v25001 v25039 v25503 v25561;v06275 v\
      06527 v07742 v07942;v16938 v16983 v17331 v17370 v17171 v17210 v17572 v17603 v24892 v2494\
      7 v25369 v25405 v24993 v25031 v25486 v25544;v06289 v06541 v07807 v08007;v16951 v16996 v1\
      7333 v17372 v17183 v17222 v17582 v17613 v24913 v24968 v25387 v25423 v25006 v25044 v2550\
      9 v25567;v16956 v17001 v17334 v17373 v17188 v17227 v17583 v17614 v24900 v24955 v25377 v2\
      5413 v25001 v25039 v25496 v25554;v19030 v19075 v19211 v19245 v20231 v20270 v20668 v2068\
      7 v27772 v27839 v27803 v27905 v29747 v29813 v29935 v29981;v19031 v19076 v19211 v19245 v2\
      0232 v20271 v20668 v20687 v27768 v27835 v27799 v27901 v29745 v29811 v29933 v29979;v1902\
      7 v19072 v19209 v19243 v20209 v20248 v20661 v20680 v27770 v27837 v27801 v27903 v29714 v2\
      9780 v29920 v29966;v19029 v19074 v19210 v19244 v20221 v20260 v20666 v20685 v27771 v2783\
      8 v27802 v27904 v29729 v29795 v29932 v29978;v19028 v19073 v19209 v19243 v20215 v20254 v2\
      0661 v20680 v27761 v27834 v27792 v27900 v29705 v29771 v29911 v29957;v17982 v18037 v1810\
      1 v18182 v18976 v19452 v20052 v20091 v24639 v24778 v24666 v24833 v26084 v26622 v28167 v2\
      8233;v17981 v18036 v18100 v18181 v18972 v19447 v20051 v20090 v24631 v24775 v24658 v2483\
      0 v26077 v26614 v28166 v28232;v17984 v18039 v18103 v18184 v18980 v19460 v20049 v20088 v2\
      4640 v24779 v24667 v24834 v26095 v26644 v28165 v28231;v17983 v18038 v18102 v18183 v1898\
      3 v19463 v20048 v20087 v24637 v24776 v24664 v24831 v26099 v26640 v28163 v28229;v18972 v1\
      9003 v19121 v19176 v19951 v19976 v20498 v20546 v27777 v27808 v27846 v27912 v27962 v2802\
      3 v29405 v29483"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v16868/m9601 v16889/m9627 v17066/m9648 v17097/m9675 v17066/m9699 v17097/m973\
      0 v17523/m9756 v17538/m9810 v24642/m9863 v24669/m9893 v24783/m9918 v24838/m9942 v24783/m\
      9964 v24838/m9984 v25327/m10003 v25356/m10038;v16869/m9601 v16890/m9627 v17067/m9648 v17\
      098/m9675 v17071/m9699 v17102/m9730 v17524/m9757 v17539/m9811 v24638/m9864 v24665/m9894 \
      v24782/m9918 v24837/m9942 v24777/m9964 v24832/m9984 v25323/m10005 v25352/m10040;v06296/m\
      9459 v06548/m9463 v07860/m9517 v08060/m9595;v16965/m9602 v17010/m9628 v17335/m9650 v1737\
      4/m9677 v17195/m9701 v17234/m9732 v17590/m9760 v17621/m9814 v24926/m9865 v24981/m9895 v2\
      5389/m9919 v25425/m9943 v25014/m9966 v25052/m9986 v25523/m10006 v25581/m10041;v06282/m94\
      59 v06534/m9463 v07774/m9517 v07974/m9595;v16945/m9602 v16990/m9628 v17332/m9650 v17371/\
      m9677 v17177/m9701 v17216/m9732 v17577/m9760 v17608/m9814 v24907/m9865 v24962/m9895 v253\
      83/m9920 v25419/m9944 v25001/m9965 v25039/m9985 v25503/m10006 v25561/m10041;v06275/m945\
      9 v06527/m9463 v07742/m9517 v07942/m9595;v16938/m9602 v16983/m9628 v17331/m9650 v17370/m\
      9677 v17171/m9701 v17210/m9732 v17572/m9760 v17603/m9814 v24892/m9865 v24947/m9895 v2536\
      9/m9920 v25405/m9944 v24993/m9966 v25031/m9986 v25486/m10006 v25544/m10041;v06289/m9459 \
      v06541/m9463 v07807/m9517 v08007/m9595;v16951/m9602 v16996/m9628 v17333/m9650 v17372/m96\
      77 v17183/m9701 v17222/m9732 v17582/m9760 v17613/m9814 v24913/m9865 v24968/m9895 v25387/\
      m9919 v25423/m9943 v25006/m9966 v25044/m9986 v25509/m10006 v25567/m10041;v16956/m9602 v1\
      7001/m9628 v17334/m9650 v17373/m9677 v17188/m9701 v17227/m9732 v17583/m9762 v17614/m981\
      6 v24900/m9865 v24955/m9895 v25377/m9920 v25413/m9944 v25001/m9966 v25039/m9986 v25496/m\
      10007 v25554/m10042;v19030/m9607 v19075/m9633 v19211/m9656 v19245/m9683 v20231/m9706 v20\
      270/m9737 v20668/m9773 v20687/m9827 v27772/m9870 v27839/m9900 v27803/m9923 v27905/m9947 \
      v29747/m9969 v29813/m9989 v29935/m10016 v29981/m10051;v19031/m9607 v19076/m9633 v19211/m\
      9657 v19245/m9684 v20232/m9706 v20271/m9737 v20668/m9777 v20687/m9831 v27768/m9870 v2783\
      5/m9900 v27799/m9923 v27901/m9947 v29745/m9969 v29811/m9989 v29933/m10016 v29979/m10051;\
      v19027/m9607 v19072/m9633 v19209/m9656 v19243/m9683 v20209/m9706 v20248/m9737 v20661/m97\
      74 v20680/m9828 v27770/m9870 v27837/m9900 v27801/m9923 v27903/m9947 v29714/m9969 v29780/\
      m9989 v29920/m10017 v29966/m10052;v19029/m9607 v19074/m9633 v19210/m9656 v19244/m9683 v2\
      0221/m9706 v20260/m9737 v20666/m9773 v20685/m9827 v27771/m9870 v27838/m9900 v27802/m992\
      3 v27904/m9947 v29729/m9969 v29795/m9989 v29932/m10016 v29978/m10051;v19028/m9607 v19073\
      /m9633 v19209/m9657 v19243/m9684 v20215/m9706 v20254/m9737 v20661/m9778 v20680/m9832 v27\
      761/m9871 v27834/m9900 v27792/m9924 v27900/m9947 v29705/m9969 v29771/m9989 v29911/m1001\
      7 v29957/m10052;v17982/m9615 v18037/m9637 v18101/m9664 v18182/m9689 v18976/m9714 v19452/\
      m9743 v20052/m9793 v20091/m9847 v24639/m9877 v24778/m9904 v24666/m9928 v24833/m9951 v260\
      84/m9973 v26622/m9993 v28167/m10023 v28233/m10058;v17981/m9615 v18036/m9637 v18100/m966\
      4 v18181/m9689 v18972/m9714 v19447/m9743 v20051/m9793 v20090/m9847 v24631/m9876 v24775/m\
      9904 v24658/m9927 v24830/m9951 v26077/m9973 v26614/m9993 v28166/m10023 v28232/m10058;v17\
      984/m9615 v18039/m9637 v18103/m9664 v18184/m9689 v18980/m9714 v19460/m9743 v20049/m9793 \
      v20088/m9847 v24640/m9877 v24779/m9904 v24667/m9928 v24834/m9951 v26095/m9973 v26644/m99\
      93 v28165/m10023 v28231/m10058;v17983/m9615 v18038/m9637 v18102/m9664 v18183/m9689 v1898\
      3/m9714 v19463/m9743 v20048/m9793 v20087/m9847 v24637/m9877 v24776/m9904 v24664/m9928 v2\
      4831/m9951 v26099/m9973 v26640/m9993 v28163/m10023 v28229/m10058;v18972/m9620 v19003/m96\
      41 v19121/m9668 v19176/m9693 v19951/m9720 v19976/m9748 v20498/m9798 v20546/m9852 v27777/\
      m9883 v27808/m9909 v27846/m9934 v27912/m9956 v27962/m9976 v28023/m9996 v29405/m10027 v29\
      483/m10061"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows008From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v16872 v16893 v17071 v17102 v17071 v17102 v17524 v17539 v24637 v24664 v24776 v24\
    831 v24776 v24831 v25322 v25351;v06331 v06583 v07860 v08060;v16967 v17012 v17340 v17379 v1719\
    5 v17234 v17590 v17621 v24923 v24978 v25385 v25421 v25012 v25050 v25520 v25578;v06317 v06569 v\
    07774 v07974;v16946 v16991 v17338 v17377 v17177 v17216 v17577 v17608 v24906 v24961 v25382 v254\
    18 v24999 v25037 v25502 v25560;v06310 v06562 v07742 v07942;v16939 v16984 v17337 v17376 v17171 \
    v17210 v17572 v17603 v24891 v24946 v25368 v25404 v24992 v25030 v25485 v25543;v06324 v06576 v07\
    814 v08014;v16952 v16997 v17339 v17378 v17184 v17223 v17583 v17614 v24912 v24967 v25383 v2541\
    9 v25005 v25043 v25508 v25566;v16957 v17002 v17339 v17378 v17188 v17227 v17583 v17614 v24899 v\
    24954 v25376 v25412 v25000 v25038 v25495 v25553;v19036 v19081 v19215 v19249 v20231 v20270 v206\
    68 v20687 v27777 v27846 v27808 v27912 v29743 v29809 v29930 v29976;v19037 v19082 v19215 v19249 \
    v20232 v20271 v20668 v20687 v27769 v27842 v27800 v27908 v29741 v29807 v29928 v29974;v19033 v19\
    078 v19213 v19247 v20209 v20248 v20661 v20680 v27775 v27844 v27806 v27910 v29713 v29779 v2991\
    9 v29965;v19035 v19080 v19214 v19248 v20222 v20261 v20667 v20686 v27776 v27845 v27807 v27911 v\
    29728 v29794 v29927 v29973;v19034 v19079 v19213 v19247 v20215 v20254 v20661 v20680 v27762 v278\
    41 v27793 v27907 v29704 v29770 v29910 v29956;v17986 v18042 v18106 v18187 v18976 v19452 v20052 \
    v20091 v24643 v24784 v24670 v24839 v26082 v26621 v28160 v28226;v17982 v18041 v18105 v18186 v18\
    972 v19447 v20051 v20090 v24632 v24781 v24659 v24836 v26075 v26613 v28159 v28225;v17988 v1804\
    4 v18108 v18189 v18981 v19461 v20050 v20089 v24644 v24785 v24671 v24840 v26093 v26643 v28158 v\
    28224;v17987 v18043 v18107 v18188 v18983 v19463 v20048 v20087 v24638 v24782 v24665 v24837 v260\
    97 v26639 v28156 v28222;v18976 v19007 v19127 v19182 v19951 v19976 v20498 v20546 v27772 v27803 \
    v27839 v27905 v27959 v28019 v29401 v29479"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v16872/m9601 v16893/m9627 v17071/m9649 v17102/m9676 v17071/m9700 v17102/m97\
      31 v17524/m9759 v17539/m9813 v24637/m9863 v24664/m9893 v24776/m9918 v24831/m9942 v24776/\
      m9964 v24831/m9984 v25322/m10003 v25351/m10038;v06331/m9459 v06583/m9463 v07860/m9518 v0\
      8060/m9596;v16967/m9602 v17012/m9628 v17340/m9650 v17379/m9677 v17195/m9702 v17234/m973\
      3 v17590/m9761 v17621/m9815 v24923/m9865 v24978/m9895 v25385/m9919 v25421/m9943 v25012/m\
      9965 v25050/m9985 v25520/m10006 v25578/m10041;v06317/m9459 v06569/m9463 v07774/m9518 v07\
      974/m9596;v16946/m9602 v16991/m9628 v17338/m9650 v17377/m9677 v17177/m9702 v17216/m9733 \
      v17577/m9761 v17608/m9815 v24906/m9865 v24961/m9895 v25382/m9919 v25418/m9943 v24999/m99\
      65 v25037/m9985 v25502/m10006 v25560/m10041;v06310/m9459 v06562/m9463 v07742/m9518 v0794\
      2/m9596;v16939/m9602 v16984/m9628 v17337/m9650 v17376/m9677 v17171/m9702 v17210/m9733 v1\
      7572/m9761 v17603/m9815 v24891/m9865 v24946/m9895 v25368/m9920 v25404/m9944 v24992/m996\
      6 v25030/m9986 v25485/m10006 v25543/m10041;v06324/m9459 v06576/m9463 v07814/m9517 v08014\
      /m9595;v16952/m9602 v16997/m9628 v17339/m9650 v17378/m9677 v17184/m9701 v17223/m9732 v17\
      583/m9760 v17614/m9814 v24912/m9865 v24967/m9895 v25383/m9919 v25419/m9943 v25005/m9965 \
      v25043/m9985 v25508/m10006 v25566/m10041;v16957/m9602 v17002/m9628 v17339/m9651 v17378/m\
      9678 v17188/m9702 v17227/m9733 v17583/m9763 v17614/m9817 v24899/m9865 v24954/m9895 v2537\
      6/m9920 v25412/m9944 v25000/m9966 v25038/m9986 v25495/m10007 v25553/m10042;v19036/m9607 \
      v19081/m9633 v19215/m9656 v19249/m9683 v20231/m9707 v20270/m9738 v20668/m9775 v20687/m98\
      29 v27777/m9870 v27846/m9900 v27808/m9923 v27912/m9947 v29743/m9969 v29809/m9989 v29930/\
      m10016 v29976/m10051;v19037/m9607 v19082/m9633 v19215/m9657 v19249/m9684 v20232/m9707 v2\
      0271/m9738 v20668/m9779 v20687/m9833 v27769/m9871 v27842/m9900 v27800/m9924 v27908/m994\
      7 v29741/m9969 v29807/m9989 v29928/m10016 v29974/m10051;v19033/m9607 v19078/m9633 v19213\
      /m9656 v19247/m9683 v20209/m9707 v20248/m9738 v20661/m9776 v20680/m9830 v27775/m9870 v27\
      844/m9900 v27806/m9923 v27910/m9947 v29713/m9969 v29779/m9989 v29919/m10017 v29965/m1005\
      2;v19035/m9607 v19080/m9633 v19214/m9656 v19248/m9683 v20222/m9706 v20261/m9737 v20667/m\
      9775 v20686/m9829 v27776/m9870 v27845/m9900 v27807/m9923 v27911/m9947 v29728/m9969 v2979\
      4/m9989 v29927/m10016 v29973/m10051;v19034/m9607 v19079/m9633 v19213/m9657 v19247/m9684 \
      v20215/m9707 v20254/m9738 v20661/m9780 v20680/m9834 v27762/m9871 v27841/m9900 v27793/m99\
      24 v27907/m9947 v29704/m9969 v29770/m9989 v29910/m10017 v29956/m10052;v17986/m9615 v1804\
      2/m9637 v18106/m9664 v18187/m9689 v18976/m9715 v19452/m9744 v20052/m9794 v20091/m9848 v2\
      4643/m9877 v24784/m9904 v24670/m9928 v24839/m9951 v26082/m9973 v26621/m9993 v28160/m1002\
      3 v28226/m10058;v17982/m9616 v18041/m9637 v18105/m9664 v18186/m9689 v18972/m9715 v19447/\
      m9744 v20051/m9794 v20090/m9848 v24632/m9876 v24781/m9904 v24659/m9927 v24836/m9951 v260\
      75/m9973 v26613/m9993 v28159/m10023 v28225/m10058;v17988/m9615 v18044/m9637 v18108/m966\
      4 v18189/m9689 v18981/m9714 v19461/m9743 v20050/m9794 v20089/m9848 v24644/m9877 v24785/m\
      9904 v24671/m9928 v24840/m9951 v26093/m9973 v26643/m9993 v28158/m10023 v28224/m10058;v17\
      987/m9615 v18043/m9637 v18107/m9664 v18188/m9689 v18983/m9715 v19463/m9744 v20048/m9794 \
      v20087/m9848 v24638/m9876 v24782/m9904 v24665/m9927 v24837/m9951 v26097/m9973 v26639/m99\
      93 v28156/m10023 v28222/m10058;v18976/m9620 v19007/m9641 v19127/m9668 v19182/m9693 v1995\
      1/m9721 v19976/m9749 v20498/m9799 v20546/m9853 v27772/m9883 v27803/m9909 v27839/m9934 v2\
      7905/m9956 v27959/m9976 v28019/m9996 v29401/m10027 v29479/m10061"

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
    ";;;;;;;;;;;;;;;v03273 v03519;v06809 v07009 v08136 v08226;v03216 v03462;v06708 v06908 v08105 v0\
    8195;v03216 v03462;v06708 v06908 v08105 v08195;v03260 v03506;v06739 v06939 v08131 v08221;v0676\
    4 v06964 v08131 v08221;v10377 v10710 v11249 v11474;v10384 v10717 v11255 v11480;v10297 v10521 v\
    11222 v11447;v10330 v10612 v11242 v11467;v10345 v10570 v11229 v11454;v09579 v09738 v10015 v102\
    10;v09546 v09719 v09994 v10191;v09591 v09743 v10029 v10215;v09598 v09731 v10022 v10203;v10377 \
    v10710 v11249 v11474"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v03273/m8876 v03519/m8894;v06809/m9474 v07009/m9504 v08136/m9536 v08226/m9\
      575;v03216/m8877 v03462/m8895;v06708/m9474 v06908/m9504 v08105/m9536 v08195/m9575;v03216\
      /m8878 v03462/m8896;v06708/m9475 v06908/m9505 v08105/m9540 v08195/m9579;v03260/m8877 v03\
      506/m8895;v06739/m9474 v06939/m9504 v08131/m9536 v08221/m9575;v06764/m9474 v06964/m9504 \
      v08131/m9538 v08221/m9577;v10377/m9480 v10710/m9507 v11249/m9550 v11474/m9585;v10384/m94\
      80 v10717/m9507 v11255/m9550 v11480/m9585;v10297/m9480 v10521/m9507 v11222/m9550 v11447/\
      m9585;v10330/m9480 v10612/m9507 v11242/m9550 v11467/m9585;v10345/m9481 v10570/m9507 v112\
      29/m9551 v11454/m9586;v09579/m9493 v09738/m9513 v10015/m9560 v10210/m9591;v09546/m9493 v\
      09719/m9513 v09994/m9560 v10191/m9591;v09591/m9493 v09743/m9513 v10029/m9560 v10215/m959\
      1;v09598/m9493 v09731/m9512 v10022/m9560 v10203/m9590;v10377/m9496 v10710/m9515 v11249/m\
      9562 v11474/m9593"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows016From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v17253 v17276 v17417 v17451 v17417 v17451 v17635 v17652 v25450 v25479 v25527 v\
    25585 v25527 v25585 v25599 v25618;v06791 v06991 v08106 v08196;v17244 v17267 v17413 v17447 v173\
    98 v17432 v17629 v17646 v25437 v25466 v25521 v25579 v25498 v25556 v25594 v25613;v06791 v06991 \
    v08106 v08196;v17244 v17267 v17413 v17447 v17398 v17432 v17629 v17646 v25437 v25466 v25521 v25\
    579 v25498 v25556 v25594 v25613;v06803 v07003 v08132 v08222;v17249 v17272 v17416 v17450 v1740\
    5 v17439 v17634 v17651 v25447 v25476 v25524 v25582 v25511 v25569 v25598 v25617;v17252 v17275 v\
    17416 v17450 v17409 v17443 v17634 v17651 v25443 v25472 v25516 v25574 v25505 v25563 v25595 v256\
    14;v19140 v19195 v19291 v19333 v20499 v20547 v20718 v20755 v27964 v28030 v28030 v28073 v30022 \
    v30065 v30144 v30235;v19141 v19196 v19292 v19334 v20500 v20548 v20719 v20756 v27960 v28027 v28\
    020 v28069 v30021 v30064 v30141 v30232;v19131 v19186 v19287 v19329 v20469 v20517 v20713 v2075\
    0 v27960 v28020 v28027 v28069 v30013 v30056 v30129 v30220;v19138 v19193 v19290 v19332 v20484 v\
    20532 v20717 v20754 v27963 v28024 v28029 v28072 v30018 v30061 v30138 v30229;v19135 v19190 v192\
    88 v19330 v20476 v20524 v20714 v20751 v27955 v28015 v28015 v28064 v29997 v30040 v30123 v30214;\
    v18246 v18275 v18337 v18372 v20165 v20204 v20313 v20361 v24928 v25015 v24983 v25053 v28585 v28\
    651 v28838 v28916;v18243 v18272 v18334 v18369 v20164 v20203 v20312 v20360 v24919 v25011 v2497\
    4 v25049 v28583 v28649 v28836 v28914;v18248 v18276 v18339 v18373 v20162 v20201 v20310 v20358 v\
    24929 v25016 v24984 v25054 v28580 v28646 v28833 v28911;v18247 v18274 v18338 v18371 v20158 v201\
    97 v20306 v20354 v24923 v25012 v24978 v25050 v28571 v28637 v28824 v28902;v19140 v19195 v19291 \
    v19333 v20499 v20547 v20718 v20755 v27964 v28030 v28030 v28073 v30022 v30065 v30144 v30235"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v17253/m9603 v17276/m9629 v17417/m9652 v17451/m9679 v17417/m9703 v17451/m\
      9734 v17635/m9764 v17652/m9818 v25450/m9866 v25479/m9896 v25527/m9921 v25585/m9945 v2552\
      7/m9967 v25585/m9987 v25599/m10008 v25618/m10043;v06791/m9460 v06991/m9464 v08106/m9520 \
      v08196/m9598;v17244/m9604 v17267/m9630 v17413/m9652 v17447/m9679 v17398/m9703 v17432/m97\
      34 v17629/m9766 v17646/m9820 v25437/m9867 v25466/m9897 v25521/m9921 v25579/m9945 v25498/\
      m9967 v25556/m9987 v25594/m10010 v25613/m10045;v06791/m9461 v06991/m9465 v08106/m9522 v0\
      8196/m9600;v17244/m9606 v17267/m9632 v17413/m9654 v17447/m9681 v17398/m9705 v17432/m973\
      6 v17629/m9771 v17646/m9825 v25437/m9869 v25466/m9899 v25521/m9922 v25579/m9946 v25498/m\
      9968 v25556/m9988 v25594/m10015 v25613/m10050;v06803/m9460 v07003/m9464 v08132/m9520 v08\
      222/m9598;v17249/m9604 v17272/m9630 v17416/m9652 v17450/m9679 v17405/m9703 v17439/m9734 \
      v17634/m9766 v17651/m9820 v25447/m9867 v25476/m9897 v25524/m9921 v25582/m9945 v25511/m99\
      67 v25569/m9987 v25598/m10010 v25617/m10045;v17252/m9604 v17275/m9630 v17416/m9653 v1745\
      0/m9680 v17409/m9703 v17443/m9734 v17634/m9768 v17651/m9822 v25443/m9867 v25472/m9897 v2\
      5516/m9921 v25574/m9945 v25505/m9967 v25563/m9987 v25595/m10012 v25614/m10047;v19140/m96\
      08 v19195/m9634 v19291/m9658 v19333/m9685 v20499/m9708 v20547/m9739 v20718/m9781 v20755/\
      m9835 v27964/m9872 v28030/m9901 v28030/m9925 v28073/m9948 v30022/m9970 v30065/m9990 v301\
      44/m10018 v30235/m10053;v19141/m9608 v19196/m9634 v19292/m9658 v19334/m9685 v20500/m970\
      8 v20548/m9739 v20719/m9781 v20756/m9835 v27960/m9873 v28027/m9901 v28020/m9925 v28069/m\
      9949 v30021/m9970 v30064/m9990 v30141/m10018 v30232/m10053;v19131/m9608 v19186/m9634 v19\
      287/m9658 v19329/m9685 v20469/m9708 v20517/m9739 v20713/m9781 v20750/m9835 v27960/m9872 \
      v28020/m9901 v28027/m9925 v28069/m9948 v30013/m9970 v30056/m9990 v30129/m10018 v30220/m1\
      0053;v19138/m9608 v19193/m9634 v19290/m9658 v19332/m9685 v20484/m9708 v20532/m9739 v2071\
      7/m9781 v20754/m9835 v27963/m9872 v28024/m9901 v28029/m9925 v28072/m9948 v30018/m9970 v3\
      0061/m9990 v30138/m10018 v30229/m10053;v19135/m9608 v19190/m9634 v19288/m9659 v19330/m96\
      86 v20476/m9708 v20524/m9739 v20714/m9783 v20751/m9837 v27955/m9872 v28015/m9901 v28015/\
      m9925 v28064/m9948 v29997/m9970 v30040/m9990 v30123/m10018 v30214/m10053;v18246/m9617 v1\
      8275/m9639 v18337/m9665 v18372/m9691 v20165/m9716 v20204/m9745 v20313/m9795 v20361/m984\
      9 v24928/m9878 v25015/m9906 v24983/m9929 v25053/m9953 v28585/m9974 v28651/m9994 v28838/m\
      10024 v28916/m10059;v18243/m9617 v18272/m9639 v18334/m9665 v18369/m9691 v20164/m9716 v20\
      203/m9745 v20312/m9795 v20360/m9849 v24919/m9878 v25011/m9906 v24974/m9929 v25049/m9953 \
      v28583/m9974 v28649/m9994 v28836/m10024 v28914/m10059;v18248/m9617 v18276/m9639 v18339/m\
      9665 v18373/m9691 v20162/m9716 v20201/m9745 v20310/m9795 v20358/m9849 v24929/m9878 v2501\
      6/m9906 v24984/m9929 v25054/m9953 v28580/m9974 v28646/m9994 v28833/m10024 v28911/m10059;\
      v18247/m9617 v18274/m9638 v18338/m9665 v18371/m9690 v20158/m9716 v20197/m9745 v20306/m97\
      95 v20354/m9849 v24923/m9878 v25012/m9905 v24978/m9929 v25050/m9952 v28571/m9974 v28637/\
      m9994 v28824/m10024 v28902/m10059;v19140/m9621 v19195/m9642 v19291/m9669 v19333/m9694 v2\
      0499/m9723 v20547/m9750 v20718/m9800 v20755/m9854 v27964/m9885 v28030/m9910 v28030/m993\
      5 v28073/m9958 v30022/m9979 v30065/m9998 v30144/m10028 v30235/m10062"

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
    ";;;;;;;;;;;;;;;;;v03162 v03408;v06687 v06887 v08089 v08179;v03175 v03421;v06694 v06894 v0\
      8093 v08183;v03195 v03441;v06727 v06927 v08100 v08190;v06752 v06952 v08100 v08190;v1036\
      3 v10647 v11114 v11339;v10370 v10654 v11114 v11339;v10291 v10500 v11101 v11326;v10323 v1\
      0591 v11107 v11332;v10324 v10549 v11101 v11326;v09585 v09705 v09966 v10177;v09558 v0969\
      8 v09959 v10170;v09599 v09691 v09980 v10163;v09592 v09684 v09973 v10156;v10390 v10675 v1\
      1162 v11387"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v03162/m8876 v03408/m8894;v06687/m9474 v06887/m9504 v08089/m9536 v08179/\
      m9575;v03175/m8876 v03421/m8894;v06694/m9475 v06894/m9505 v08093/m9540 v08183/m9579;v031\
      95/m8876 v03441/m8894;v06727/m9474 v06927/m9504 v08100/m9535 v08190/m9574;v06752/m9474 v\
      06952/m9504 v08100/m9537 v08190/m9576;v10363/m9480 v10647/m9507 v11114/m9550 v11339/m958\
      5;v10370/m9480 v10654/m9507 v11114/m9551 v11339/m9586;v10291/m9480 v10500/m9507 v11101/m\
      9550 v11326/m9585;v10323/m9480 v10591/m9507 v11107/m9550 v11332/m9585;v10324/m9481 v1054\
      9/m9507 v11101/m9551 v11326/m9586;v09585/m9493 v09705/m9512 v09966/m9560 v10177/m9590;v0\
      9558/m9493 v09698/m9512 v09959/m9560 v10170/m9590;v09599/m9494 v09691/m9512 v09980/m956\
      0 v10163/m9590;v09592/m9494 v09684/m9512 v09973/m9560 v10156/m9590;v10390/m9496 v10675/m\
      9515 v11162/m9562 v11387/m9593"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows016From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v17240 v17263 v17395 v17429 v17395 v17429 v17626 v17643 v25433 v25462 v2549\
    4 v25552 v25494 v25552 v25590 v25609;v06694 v06894 v08093 v08183;v17241 v17264 v17396 v17430 v\
    17396 v17430 v17627 v17644 v25434 v25463 v25495 v25553 v25495 v25553 v25592 v25611;v06701 v069\
    01 v08099 v08189;v17242 v17265 v17397 v17431 v17402 v17436 v17628 v17645 v25435 v25464 v25496 \
    v25554 v25508 v25566 v25593 v25612;v17243 v17266 v17397 v17431 v17407 v17441 v17628 v17645 v25\
    432 v25461 v25493 v25551 v25502 v25560 v25591 v25610;v19105 v19160 v19265 v19307 v20489 v2053\
    7 v20695 v20732 v27943 v27985 v27994 v28052 v29998 v30041 v30089 v30180;v19106 v19161 v19265 v\
    19307 v20490 v20538 v20695 v20732 v27941 v27983 v27990 v28050 v29996 v30039 v30087 v30178;v191\
    02 v19157 v19263 v19305 v20466 v20514 v20693 v20730 v27939 v27981 v27992 v28048 v29993 v30036 \
    v30084 v30175;v19104 v19159 v19264 v19306 v20480 v20528 v20694 v20731 v27940 v27982 v27993 v28\
    049 v29995 v30038 v30086 v30177;v19103 v19158 v19263 v19305 v20473 v20521 v20693 v20730 v2793\
    8 v27980 v27989 v28047 v29992 v30035 v30083 v30174;v18234 v18267 v18325 v18364 v20147 v20186 v\
    20295 v20343 v24908 v25003 v24963 v25041 v28558 v28624 v28811 v28889;v18233 v18266 v18324 v183\
    63 v20146 v20185 v20294 v20342 v24905 v25000 v24960 v25038 v28557 v28623 v28810 v28888;v18236 \
    v18265 v18327 v18362 v20145 v20184 v20293 v20341 v24909 v25002 v24964 v25040 v28556 v28622 v28\
    809 v28887;v18235 v18264 v18326 v18361 v20144 v20183 v20292 v20340 v24906 v24999 v24961 v2503\
    7 v28554 v28620 v28807 v28885;v19113 v19168 v19273 v19315 v20493 v20541 v20702 v20739 v27943 v\
    27994 v27985 v28052 v30007 v30050 v30099 v30190"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v17240/m9603 v17263/m9629 v17395/m9652 v17429/m9679 v17395/m9703 v17429\
      /m9734 v17626/m9764 v17643/m9818 v25433/m9866 v25462/m9896 v25494/m9921 v25552/m9945 v25\
      494/m9967 v25552/m9987 v25590/m10008 v25609/m10043;v06694/m9460 v06894/m9464 v08093/m951\
      9 v08183/m9597;v17241/m9603 v17264/m9629 v17396/m9652 v17430/m9679 v17396/m9705 v17430/m\
      9736 v17627/m9764 v17644/m9818 v25434/m9866 v25463/m9896 v25495/m9921 v25553/m9945 v2549\
      5/m9968 v25553/m9988 v25592/m10008 v25611/m10043;v06701/m9460 v06901/m9464 v08099/m9519 \
      v08189/m9597;v17242/m9603 v17265/m9629 v17397/m9652 v17431/m9679 v17402/m9703 v17436/m97\
      34 v17628/m9764 v17645/m9818 v25435/m9866 v25464/m9896 v25496/m9921 v25554/m9945 v25508/\
      m9967 v25566/m9987 v25593/m10008 v25612/m10043;v17243/m9603 v17266/m9629 v17397/m9653 v1\
      7431/m9680 v17407/m9703 v17441/m9734 v17628/m9767 v17645/m9821 v25432/m9866 v25461/m989\
      6 v25493/m9921 v25551/m9945 v25502/m9967 v25560/m9987 v25591/m10009 v25610/m10044;v19105\
      /m9608 v19160/m9634 v19265/m9658 v19307/m9685 v20489/m9708 v20537/m9739 v20695/m9781 v20\
      732/m9835 v27943/m9872 v27985/m9901 v27994/m9925 v28052/m9948 v29998/m9971 v30041/m9991 \
      v30089/m10018 v30180/m10053;v19106/m9608 v19161/m9634 v19265/m9659 v19307/m9686 v20490/m\
      9708 v20538/m9739 v20695/m9783 v20732/m9837 v27941/m9872 v27983/m9901 v27990/m9925 v2805\
      0/m9948 v29996/m9971 v30039/m9991 v30087/m10018 v30178/m10053;v19102/m9608 v19157/m9634 \
      v19263/m9658 v19305/m9685 v20466/m9708 v20514/m9739 v20693/m9781 v20730/m9835 v27939/m98\
      72 v27981/m9901 v27992/m9925 v28048/m9948 v29993/m9971 v30036/m9991 v30084/m10018 v30175\
      /m10053;v19104/m9608 v19159/m9634 v19264/m9658 v19306/m9685 v20480/m9708 v20528/m9739 v2\
      0694/m9781 v20731/m9835 v27940/m9872 v27982/m9901 v27993/m9925 v28049/m9948 v29995/m997\
      1 v30038/m9991 v30086/m10018 v30177/m10053;v19103/m9608 v19158/m9634 v19263/m9659 v19305\
      /m9686 v20473/m9708 v20521/m9739 v20693/m9783 v20730/m9837 v27938/m9872 v27980/m9901 v27\
      989/m9925 v28047/m9948 v29992/m9971 v30035/m9991 v30083/m10018 v30174/m10053;v18234/m961\
      7 v18267/m9638 v18325/m9665 v18364/m9690 v20147/m9716 v20186/m9745 v20295/m9795 v20343/m\
      9849 v24908/m9878 v25003/m9905 v24963/m9929 v25041/m9952 v28558/m9974 v28624/m9994 v2881\
      1/m10024 v28889/m10059;v18233/m9617 v18266/m9638 v18324/m9665 v18363/m9690 v20146/m9716 \
      v20185/m9745 v20294/m9795 v20342/m9849 v24905/m9878 v25000/m9905 v24960/m9929 v25038/m99\
      52 v28557/m9974 v28623/m9994 v28810/m10024 v28888/m10059;v18236/m9617 v18265/m9638 v1832\
      7/m9665 v18362/m9690 v20145/m9716 v20184/m9745 v20293/m9795 v20341/m9849 v24909/m9878 v2\
      5002/m9905 v24964/m9929 v25040/m9952 v28556/m9974 v28622/m9994 v28809/m10024 v28887/m100\
      59;v18235/m9617 v18264/m9638 v18326/m9665 v18361/m9690 v20144/m9716 v20183/m9745 v20292/\
      m9795 v20340/m9849 v24906/m9878 v24999/m9905 v24961/m9929 v25037/m9952 v28554/m9974 v286\
      20/m9994 v28807/m10024 v28885/m10059;v19113/m9621 v19168/m9642 v19273/m9669 v19315/m969\
      4 v20493/m9723 v20541/m9750 v20702/m9800 v20739/m9854 v27943/m9884 v27994/m9910 v27985/m\
      9935 v28052/m9957 v30007/m9978 v30050/m9997 v30099/m10028 v30190/m10062"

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
    ";;;;;;;;;;;;;;;;;;;v03162 v03408;v06687 v06887 v08089 v08179;v03195 v03441;v06727 v06927 v0810\
    0 v08190;v06752 v06952 v08100 v08190;v10390 v10675 v11162 v11387;v10397 v10682 v11169 v11394;v\
    10298 v10507 v11141 v11366;v10344 v10598 v11155 v11380;v10331 v10556 v11148 v11373;v09525 v096\
    51 v09840 v10097;v09518 v09644 v09833 v10090;v09532 v09665 v09854 v10111;v09533 v09658 v09847 \
    v10104;v10363 v10647 v11114 v11339"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v03162/m9016 v03408/m9018;v06687/m9475 v06887/m9505 v08089/m9540 v08179/m95\
    79;v03195/m9016 v03441/m9018;v06727/m9475 v06927/m9505 v08100/m9539 v08190/m9578;v06752/m9475 \
    v06952/m9505 v08100/m9541 v08190/m9580;v10390/m9480 v10675/m9507 v11162/m9550 v11387/m9585;v10\
    397/m9481 v10682/m9507 v11169/m9550 v11394/m9585;v10298/m9481 v10507/m9507 v11141/m9550 v11366\
    /m9585;v10344/m9480 v10598/m9507 v11155/m9550 v11380/m9585;v10331/m9481 v10556/m9507 v11148/m9\
    550 v11373/m9585;v09525/m9493 v09651/m9513 v09840/m9560 v10097/m9591;v09518/m9493 v09644/m951\
    3 v09833/m9560 v10090/m9591;v09532/m9493 v09665/m9513 v09854/m9560 v10111/m9591;v09533/m9494 v\
    09658/m9513 v09847/m9560 v10104/m9591;v10363/m9496 v10647/m9515 v11114/m9562 v11339/m9593"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows016From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v17240 v17263 v17395 v17429 v17395 v17429 v17626 v17643 v25433 v25462 v254\
    94 v25552 v25494 v25552 v25590 v25609;v06701 v06901 v08099 v08189;v17242 v17265 v17397 v17431 \
    v17402 v17436 v17628 v17645 v25435 v25464 v25496 v25554 v25508 v25566 v25593 v25612;v17243 v17\
    266 v17397 v17431 v17407 v17441 v17628 v17645 v25432 v25461 v25493 v25551 v25502 v25560 v2559\
    1 v25610;v19113 v19168 v19273 v19315 v20493 v20541 v20702 v20739 v27943 v27994 v27985 v28052 v\
    30007 v30050 v30099 v30190;v19114 v19169 v19274 v19316 v20494 v20542 v20703 v20740 v27939 v279\
    92 v27981 v28048 v30005 v30048 v30097 v30188;v19110 v19165 v19270 v19312 v20467 v20515 v20699 \
    v20736 v27941 v27990 v27983 v28050 v30002 v30045 v30094 v30185;v19112 v19167 v19272 v19314 v20\
    481 v20529 v20701 v20738 v27942 v27991 v27984 v28051 v30004 v30047 v30096 v30187;v19111 v1916\
    6 v19271 v19313 v20474 v20522 v20700 v20737 v27938 v27989 v27980 v28047 v29994 v30037 v30093 v\
    30184;v18221 v18258 v18304 v18350 v20141 v20180 v20282 v20330 v24893 v24994 v24948 v25032 v285\
    41 v28607 v28784 v28862;v18220 v18257 v18303 v18349 v20140 v20179 v20281 v20329 v24890 v24991 \
    v24945 v25029 v28540 v28606 v28783 v28861;v18223 v18260 v18306 v18352 v20139 v20178 v20280 v20\
    328 v24894 v24995 v24949 v25033 v28539 v28605 v28782 v28860;v18222 v18259 v18305 v18351 v2013\
    8 v20177 v20279 v20327 v24891 v24992 v24946 v25030 v28537 v28603 v28780 v28858;v19105 v19160 v\
    19265 v19307 v20489 v20537 v20695 v20732 v27943 v27985 v27994 v28052 v29998 v30041 v30089 v301\
    80"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v17240/m9605 v17263/m9631 v17395/m9654 v17429/m9681 v17395/m9705 v174\
      29/m9736 v17626/m9770 v17643/m9824 v25433/m9868 v25462/m9898 v25494/m9922 v25552/m9946 v\
      25494/m9968 v25552/m9988 v25590/m10013 v25609/m10048;v06701/m9461 v06901/m9465 v08099/m9\
      521 v08189/m9599;v17242/m9605 v17265/m9631 v17397/m9654 v17431/m9681 v17402/m9705 v17436\
      /m9736 v17628/m9770 v17645/m9824 v25435/m9868 v25464/m9898 v25496/m9922 v25554/m9946 v25\
      508/m9968 v25566/m9988 v25593/m10013 v25612/m10048;v17243/m9605 v17266/m9631 v17397/m965\
      5 v17431/m9682 v17407/m9705 v17441/m9736 v17628/m9772 v17645/m9826 v25432/m9868 v25461/m\
      9898 v25493/m9922 v25551/m9946 v25502/m9968 v25560/m9988 v25591/m10014 v25610/m10049;v19\
      113/m9608 v19168/m9634 v19273/m9658 v19315/m9685 v20493/m9708 v20541/m9739 v20702/m9781 \
      v20739/m9835 v27943/m9873 v27994/m9901 v27985/m9925 v28052/m9949 v30007/m9971 v30050/m99\
      91 v30099/m10018 v30190/m10053;v19114/m9608 v19169/m9634 v19274/m9658 v19316/m9685 v2049\
      4/m9708 v20542/m9739 v20703/m9781 v20740/m9835 v27939/m9873 v27992/m9901 v27981/m9925 v2\
      8048/m9949 v30005/m9971 v30048/m9991 v30097/m10018 v30188/m10053;v19110/m9608 v19165/m96\
      34 v19270/m9658 v19312/m9685 v20467/m9708 v20515/m9739 v20699/m9781 v20736/m9835 v27941/\
      m9873 v27990/m9901 v27983/m9925 v28050/m9949 v30002/m9971 v30045/m9991 v30094/m10018 v30\
      185/m10053;v19112/m9608 v19167/m9634 v19272/m9658 v19314/m9685 v20481/m9708 v20529/m973\
      9 v20701/m9781 v20738/m9835 v27942/m9873 v27991/m9901 v27984/m9925 v28051/m9949 v30004/m\
      9971 v30047/m9991 v30096/m10018 v30187/m10053;v19111/m9608 v19166/m9634 v19271/m9658 v19\
      313/m9685 v20474/m9708 v20522/m9739 v20700/m9781 v20737/m9835 v27938/m9873 v27989/m9901 \
      v27980/m9925 v28047/m9949 v29994/m9970 v30037/m9990 v30093/m10018 v30184/m10053;v18221/m\
      9617 v18258/m9639 v18304/m9665 v18350/m9691 v20141/m9716 v20180/m9745 v20282/m9795 v2033\
      0/m9849 v24893/m9878 v24994/m9906 v24948/m9929 v25032/m9953 v28541/m9974 v28607/m9994 v2\
      8784/m10024 v28862/m10059;v18220/m9617 v18257/m9639 v18303/m9665 v18349/m9691 v20140/m97\
      16 v20179/m9745 v20281/m9795 v20329/m9849 v24890/m9878 v24991/m9906 v24945/m9929 v25029/\
      m9953 v28540/m9974 v28606/m9994 v28783/m10024 v28861/m10059;v18223/m9617 v18260/m9639 v1\
      8306/m9665 v18352/m9691 v20139/m9716 v20178/m9745 v20280/m9795 v20328/m9849 v24894/m987\
      8 v24995/m9906 v24949/m9929 v25033/m9953 v28539/m9974 v28605/m9994 v28782/m10024 v28860/\
      m10059;v18222/m9617 v18259/m9639 v18305/m9665 v18351/m9691 v20138/m9716 v20177/m9745 v20\
      279/m9795 v20327/m9849 v24891/m9878 v24992/m9906 v24946/m9929 v25030/m9953 v28537/m9974 \
      v28603/m9994 v28780/m10024 v28858/m10059;v19105/m9621 v19160/m9642 v19265/m9669 v19307/m\
      9694 v20489/m9723 v20537/m9750 v20695/m9800 v20732/m9854 v27943/m9885 v27985/m9910 v2799\
      4/m9935 v28052/m9958 v29998/m9978 v30041/m9997 v30089/m10028 v30180/m10062"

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
    ";;;;;;;;;;;;;;;;;;;;;v03245 v03491;v06733 v06933 v08122 v08212;v06758 v06958 v08126 v08216;v10\
    396 v10696 v11195 v11420;v10409 v10703 v11195 v11420;v10305 v10514 v11182 v11407;v10351 v1060\
    5 v11188 v11413;v10338 v10563 v11182 v11407;v09559 v09691 v09931 v10163;v09552 v09684 v09924 v\
    10156;v09573 v09705 v09945 v10177;v09566 v09698 v09938 v10170;v10396 v10696 v11195 v11420"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v03245/m8876 v03491/m8894;v06733/m9474 v06933/m9504 v08122/m9536 v08212/m\
    9575;v06758/m9474 v06958/m9504 v08126/m9538 v08216/m9577;v10396/m9480 v10696/m9507 v11195/m955\
    0 v11420/m9585;v10409/m9480 v10703/m9507 v11195/m9551 v11420/m9586;v10305/m9481 v10514/m9507 v\
    11182/m9550 v11407/m9585;v10351/m9480 v10605/m9507 v11188/m9550 v11413/m9585;v10338/m9481 v105\
    63/m9507 v11182/m9551 v11407/m9586;v09559/m9494 v09691/m9513 v09931/m9560 v10163/m9591;v09552/\
    m9493 v09684/m9513 v09924/m9560 v10156/m9591;v09573/m9494 v09705/m9513 v09945/m9560 v10177/m95\
    91;v09566/m9494 v09698/m9513 v09938/m9560 v10170/m9591;v10396/m9496 v10696/m9515 v11195/m9562 \
    v11420/m9593"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows016From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v17247 v17270 v17403 v17437 v17403 v17437 v17632 v17649 v25445 v25474 v2\
    5509 v25567 v25509 v25567 v25597 v25616;v17248 v17271 v17404 v17438 v17408 v17442 v17633 v1765\
    0 v25441 v25470 v25507 v25565 v25503 v25561 v25593 v25612;v19120 v19175 v19279 v19321 v20497 v\
    20545 v20709 v20746 v27951 v28009 v28002 v28060 v30019 v30062 v30116 v30207;v19121 v19176 v192\
    79 v19321 v20498 v20546 v20709 v20746 v27947 v28007 v27998 v28056 v30017 v30060 v30114 v30205;\
    v19117 v19172 v19277 v19319 v20468 v20516 v20706 v20743 v27949 v28005 v28000 v28058 v30011 v30\
    054 v30111 v30202;v19119 v19174 v19278 v19320 v20482 v20530 v20707 v20744 v27950 v28006 v2800\
    1 v28059 v30016 v30059 v30113 v30204;v19118 v19173 v19277 v19319 v20475 v20523 v20706 v20743 v\
    27946 v28004 v27997 v28055 v29995 v30038 v30110 v30201;v18228 v18265 v18319 v18362 v20154 v201\
    93 v20302 v20350 v24901 v25002 v24956 v25040 v28565 v28631 v28818 v28896;v18227 v18264 v18318 \
    v18361 v20153 v20192 v20301 v20349 v24898 v24999 v24953 v25037 v28564 v28630 v28817 v28895;v18\
    230 v18267 v18321 v18364 v20151 v20190 v20299 v20347 v24902 v25003 v24957 v25041 v28563 v2862\
    9 v28816 v28894;v18229 v18266 v18320 v18363 v20150 v20189 v20298 v20346 v24899 v25000 v24954 v\
    25038 v28561 v28627 v28814 v28892;v19120 v19175 v19279 v19321 v20497 v20545 v20709 v20746 v279\
    51 v28009 v28002 v28060 v30019 v30062 v30116 v30207"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v17247/m9603 v17270/m9629 v17403/m9652 v17437/m9679 v17403/m9703 v17437/\
    m9734 v17632/m9764 v17649/m9818 v25445/m9866 v25474/m9896 v25509/m9921 v25567/m9945 v25509/m99\
    67 v25567/m9987 v25597/m10011 v25616/m10046;v17248/m9603 v17271/m9629 v17404/m9652 v17438/m967\
    9 v17408/m9703 v17442/m9734 v17633/m9765 v17650/m9819 v25441/m9867 v25470/m9897 v25507/m9921 v\
    25565/m9945 v25503/m9967 v25561/m9987 v25593/m10012 v25612/m10047;v19120/m9608 v19175/m9634 v1\
    9279/m9658 v19321/m9685 v20497/m9708 v20545/m9739 v20709/m9781 v20746/m9835 v27951/m9873 v2800\
    9/m9901 v28002/m9925 v28060/m9949 v30019/m9971 v30062/m9991 v30116/m10018 v30207/m10053;v19121\
    /m9608 v19176/m9634 v19279/m9659 v19321/m9686 v20498/m9708 v20546/m9739 v20709/m9783 v20746/m9\
    837 v27947/m9873 v28007/m9901 v27998/m9925 v28056/m9949 v30017/m9971 v30060/m9991 v30114/m1001\
    8 v30205/m10053;v19117/m9608 v19172/m9634 v19277/m9658 v19319/m9685 v20468/m9708 v20516/m9739 \
    v20706/m9781 v20743/m9835 v27949/m9873 v28005/m9901 v28000/m9925 v28058/m9949 v30011/m9970 v30\
    054/m9990 v30111/m10018 v30202/m10053;v19119/m9608 v19174/m9634 v19278/m9658 v19320/m9685 v204\
    82/m9708 v20530/m9739 v20707/m9781 v20744/m9835 v27950/m9873 v28006/m9901 v28001/m9925 v28059/\
    m9949 v30016/m9971 v30059/m9991 v30113/m10018 v30204/m10053;v19118/m9608 v19173/m9634 v19277/m\
    9659 v19319/m9686 v20475/m9708 v20523/m9739 v20706/m9783 v20743/m9837 v27946/m9873 v28004/m990\
    1 v27997/m9925 v28055/m9949 v29995/m9970 v30038/m9990 v30110/m10018 v30201/m10053;v18228/m961\
    7 v18265/m9639 v18319/m9665 v18362/m9691 v20154/m9716 v20193/m9745 v20302/m9795 v20350/m9849 v\
    24901/m9878 v25002/m9906 v24956/m9929 v25040/m9953 v28565/m9974 v28631/m9994 v28818/m10024 v28\
    896/m10059;v18227/m9617 v18264/m9639 v18318/m9665 v18361/m9691 v20153/m9716 v20192/m9745 v2030\
    1/m9795 v20349/m9849 v24898/m9878 v24999/m9906 v24953/m9929 v25037/m9953 v28564/m9974 v28630/m\
    9994 v28817/m10024 v28895/m10059;v18230/m9617 v18267/m9639 v18321/m9665 v18364/m9691 v20151/m9\
    716 v20190/m9745 v20299/m9795 v20347/m9849 v24902/m9878 v25003/m9906 v24957/m9929 v25041/m995\
    3 v28563/m9974 v28629/m9994 v28816/m10024 v28894/m10059;v18229/m9617 v18266/m9639 v18320/m966\
    5 v18363/m9691 v20150/m9716 v20189/m9745 v20298/m9795 v20346/m9849 v24899/m9878 v25000/m9906 v\
    24954/m9929 v25038/m9953 v28561/m9974 v28627/m9994 v28814/m10024 v28892/m10059;v19120/m9621 v1\
    9175/m9642 v19279/m9669 v19321/m9694 v20497/m9723 v20545/m9750 v20709/m9800 v20746/m9854 v2795\
    1/m9884 v28009/m9910 v28002/m9935 v28060/m9957 v30019/m9978 v30062/m9997 v30116/m10028 v30207/\
    m10062"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v17251 v17274 v17408 v17442 v17408 v17442 v17633 v17650 v25440 v25\
      469 v25501 v25559 v25501 v25559 v25592 v25611;v19126 v19181 v19283 v19325 v20497 v20545 \
      v20709 v20746 v27951 v28002 v28009 v28060 v30014 v30057 v30108 v30199;v19127 v19182 v192\
      83 v19325 v20498 v20546 v20709 v20746 v27949 v28000 v28005 v28058 v30012 v30055 v30106 v\
      30197;v19123 v19178 v19281 v19323 v20468 v20516 v20706 v20743 v27947 v27998 v28007 v2805\
      6 v30010 v30053 v30103 v30194;v19125 v19180 v19282 v19324 v20483 v20531 v20708 v20745 v2\
      7948 v27999 v28008 v28057 v30011 v30054 v30105 v30196;v19124 v19179 v19281 v19323 v2047\
      5 v20523 v20706 v20743 v27946 v27997 v28004 v28055 v29993 v30036 v30102 v30193;v18239 v1\
      8270 v18330 v18367 v20154 v20193 v20302 v20350 v24914 v25007 v24969 v25045 v28550 v2861\
      6 v28803 v28881;v18238 v18269 v18329 v18366 v20153 v20192 v20301 v20349 v24911 v25005 v2\
      4966 v25043 v28549 v28615 v28802 v28880;v18241 v18270 v18332 v18367 v20152 v20191 v2030\
      0 v20348 v24915 v25007 v24970 v25045 v28548 v28614 v28801 v28879;v18240 v18269 v18331 v1\
      8366 v20150 v20189 v20298 v20346 v24912 v25005 v24967 v25043 v28546 v28612 v28799 v28877\
      \x3bv19126 v19181 v19283 v19325 v20497 v20545 v20709 v20746 v27951 v28002 v28009 v28060 \
      v30014 v30057 v30108 v30199"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v17251/m9603 v17274/m9629 v17408/m9653 v17442/m9680 v17408/m9704 v17442\
    /m9735 v17633/m9769 v17650/m9823 v25440/m9866 v25469/m9896 v25501/m9921 v25559/m9945 v25501/m9\
    967 v25559/m9987 v25592/m10011 v25611/m10046;v19126/m9608 v19181/m9634 v19283/m9658 v19325/m96\
    85 v20497/m9709 v20545/m9740 v20709/m9782 v20746/m9836 v27951/m9872 v28002/m9901 v28009/m9925 \
    v28060/m9948 v30014/m9971 v30057/m9991 v30108/m10018 v30199/m10053;v19127/m9608 v19182/m9634 v\
    19283/m9659 v19325/m9686 v20498/m9709 v20546/m9740 v20709/m9784 v20746/m9838 v27949/m9872 v280\
    00/m9901 v28005/m9925 v28058/m9948 v30012/m9971 v30055/m9991 v30106/m10018 v30197/m10053;v1912\
    3/m9608 v19178/m9634 v19281/m9658 v19323/m9685 v20468/m9709 v20516/m9740 v20706/m9782 v20743/m\
    9836 v27947/m9872 v27998/m9901 v28007/m9925 v28056/m9948 v30010/m9971 v30053/m9991 v30103/m100\
    18 v30194/m10053;v19125/m9608 v19180/m9634 v19282/m9658 v19324/m9685 v20483/m9708 v20531/m973\
    9 v20708/m9782 v20745/m9836 v27948/m9872 v27999/m9901 v28008/m9925 v28057/m9948 v30011/m9971 v\
    30054/m9991 v30105/m10018 v30196/m10053;v19124/m9608 v19179/m9634 v19281/m9659 v19323/m9686 v2\
    0475/m9709 v20523/m9740 v20706/m9784 v20743/m9838 v27946/m9872 v27997/m9901 v28004/m9925 v2805\
    5/m9948 v29993/m9970 v30036/m9990 v30102/m10018 v30193/m10053;v18239/m9617 v18270/m9639 v18330\
    /m9665 v18367/m9691 v20154/m9717 v20193/m9746 v20302/m9796 v20350/m9850 v24914/m9878 v25007/m9\
    906 v24969/m9929 v25045/m9953 v28550/m9974 v28616/m9994 v28803/m10024 v28881/m10059;v18238/m96\
    17 v18269/m9639 v18329/m9665 v18366/m9691 v20153/m9717 v20192/m9746 v20301/m9796 v20349/m9850 \
    v24911/m9878 v25005/m9906 v24966/m9929 v25043/m9953 v28549/m9974 v28615/m9994 v28802/m10024 v2\
    8880/m10059;v18241/m9617 v18270/m9638 v18332/m9665 v18367/m9690 v20152/m9717 v20191/m9746 v203\
    00/m9796 v20348/m9850 v24915/m9878 v25007/m9905 v24970/m9929 v25045/m9952 v28548/m9974 v28614/\
    m9994 v28801/m10024 v28879/m10059;v18240/m9617 v18269/m9638 v18331/m9665 v18366/m9690 v20150/m\
    9717 v20189/m9746 v20298/m9796 v20346/m9850 v24912/m9878 v25005/m9905 v24967/m9929 v25043/m995\
    2 v28546/m9974 v28612/m9994 v28799/m10024 v28877/m10059;v19126/m9621 v19181/m9642 v19283/m966\
    9 v19325/m9694 v20497/m9724 v20545/m9751 v20709/m9801 v20746/m9855 v27951/m9885 v28002/m9910 v\
    28009/m9935 v28060/m9958 v30014/m9978 v30057/m9997 v30108/m10028 v30199/m10062"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock057.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows024From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v21090 v21127 v21179 v21225 v21179 v21225 v21397 v21414 v33333 v33371 \
    v33581 v33659 v33581 v33659 v34419 v34457;v21091 v21128 v21180 v21226 v21181 v21227 v21398 v21\
    415 v33331 v33369 v33576 v33654 v33579 v33657 v34417 v34455;v21092 v21112 v21182 v21219 v2117\
    0 v21202 v21392 v21409 v33321 v33359 v33567 v33645 v33546 v33624 v34408 v34446;v21093 v21124 v\
    21184 v21223 v21175 v21214 v21396 v21413 v33327 v33365 v33572 v33650 v33554 v33632 v34413 v344\
    51;v21094 v21119 v21183 v21220 v21177 v21209 v21393 v21410 v33313 v33351 v33561 v33639 v33537 \
    v33615 v34401 v34439;v27449 v27504 v27626 v27684 v27766 v27853 v29748 v29814 v29669 v33103 v34\
    923 v35041 v29744 v33212 v37125 v37204;v27450 v27506 v27630 v27686 v27767 v27854 v29749 v2981\
    5 v29662 v33096 v34920 v35038 v29740 v33207 v37122 v37203;v27451 v27501 v27629 v27681 v27768 v\
    27835 v29745 v29811 v29671 v33106 v34925 v35043 v29745 v33214 v37126 v37194;v27452 v27497 v276\
    28 v27677 v27769 v27842 v29741 v29807 v29672 v33107 v34914 v35034 v29746 v33215 v37124 v37189;\
    v27778 v27809 v27956 v28025 v27956 v28025 v30020 v30063 v35681 v35771 v35722 v35821 v35722 v35\
    821 v37644 v37695"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v21090/m9609 v21127/m9635 v21179/m9660 v21225/m9687 v21179/m9710 v2122\
    5/m9741 v21397/m9785 v21414/m9839 v33333/m9874 v33371/m9902 v33581/m9926 v33659/m9950 v33581/m\
    9972 v33659/m9992 v34419/m10019 v34457/m10054;v21091/m9609 v21128/m9635 v21180/m9660 v21226/m9\
    687 v21181/m9710 v21227/m9741 v21398/m9786 v21415/m9840 v33331/m9874 v33369/m9902 v33576/m992\
    6 v33654/m9950 v33579/m9972 v33657/m9992 v34417/m10020 v34455/m10055;v21092/m9612 v21112/m963\
    6 v21182/m9660 v21219/m9687 v21170/m9710 v21202/m9741 v21392/m9787 v21409/m9841 v33321/m9875 v\
    33359/m9903 v33567/m9926 v33645/m9950 v33546/m9972 v33624/m9992 v34408/m10021 v34446/m10056;v2\
    1093/m9610 v21124/m9636 v21184/m9660 v21223/m9687 v21175/m9710 v21214/m9741 v21396/m9787 v2141\
    3/m9841 v33327/m9875 v33365/m9903 v33572/m9926 v33650/m9950 v33554/m9972 v33632/m9992 v34413/m\
    10021 v34451/m10056;v21094/m9610 v21119/m9636 v21183/m9660 v21220/m9688 v21177/m9712 v21209/m9\
    741 v21393/m9789 v21410/m9843 v33313/m9875 v33351/m9903 v33561/m9926 v33639/m9950 v33537/m997\
    2 v33615/m9992 v34401/m10022 v34439/m10057;v27449/m9619 v27504/m9640 v27626/m9666 v27684/m969\
    2 v27766/m9719 v27853/m9747 v29748/m9797 v29814/m9851 v29669/m9879 v33103/m9907 v34923/m9931 v\
    35041/m9954 v29744/m9975 v33212/m9995 v37125/m10026 v37204/m10060;v27450/m9619 v27506/m9640 v2\
    7630/m9666 v27686/m9692 v27767/m9719 v27854/m9747 v29749/m9797 v29815/m9851 v29662/m9879 v3309\
    6/m9907 v34920/m9930 v35038/m9954 v29740/m9975 v33207/m9995 v37122/m10026 v37203/m10060;v27451\
    /m9619 v27501/m9640 v27629/m9666 v27681/m9692 v27768/m9719 v27835/m9747 v29745/m9797 v29811/m9\
    851 v29671/m9879 v33106/m9907 v34925/m9931 v35043/m9954 v29745/m9975 v33214/m9995 v37126/m1002\
    6 v37194/m10060;v27452/m9619 v27497/m9640 v27628/m9666 v27677/m9692 v27769/m9719 v27842/m9747 \
    v29741/m9797 v29807/m9851 v29672/m9880 v33107/m9907 v34914/m9930 v35034/m9954 v29746/m9975 v33\
    215/m9995 v37124/m10025 v37189/m10060;v27778/m9622 v27809/m9643 v27956/m9670 v28025/m9695 v279\
    56/m9726 v28025/m9752 v30020/m9802 v30063/m9856 v35681/m9888 v35771/m9913 v35722/m9936 v35821/\
    m9959 v35722/m9980 v35821/m9999 v37644/m10029 v37695/m10063"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v21096 v21130 v21181 v21227 v21181 v21227 v21398 v21415 v33330 v3336\
    8 v33575 v33653 v33575 v33653 v34416 v34454;v21093 v21113 v21184 v21221 v21171 v21203 v21393 v\
    21410 v33319 v33357 v33566 v33644 v33544 v33622 v34407 v34445;v21097 v21125 v21186 v21224 v211\
    75 v21214 v21396 v21413 v33325 v33363 v33571 v33649 v33552 v33630 v34412 v34450;v21098 v21120 \
    v21184 v21221 v21177 v21209 v21393 v21410 v33311 v33349 v33560 v33638 v33535 v33613 v34400 v34\
    438;v27454 v27505 v27627 v27685 v27771 v27857 v29750 v29816 v29670 v33104 v34924 v35042 v2972\
    9 v33194 v37117 v37201;v27459 v27508 v27633 v27688 v27776 v27861 v29752 v29818 v29665 v33098 v\
    34921 v35039 v29728 v33193 v37116 v37200;v27463 v27502 v27632 v27682 v27772 v27839 v29747 v298\
    13 v29671 v33106 v34925 v35043 v29730 v33196 v37120 v37192;v27463 v27498 v27629 v27678 v27777 \
    v27846 v29743 v29809 v29672 v33107 v34914 v35034 v29731 v33197 v37119 v37187;v27779 v27810 v27\
    957 v28026 v27960 v28027 v30021 v30064 v35682 v35772 v35723 v35822 v35716 v35815 v37643 v37694"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v21096/m9609 v21130/m9635 v21181/m9661 v21227/m9688 v21181/m9711 v212\
    27/m9742 v21398/m9791 v21415/m9845 v33330/m9874 v33368/m9902 v33575/m9926 v33653/m9950 v33575/\
    m9972 v33653/m9992 v34416/m10019 v34454/m10054;v21093/m9612 v21113/m9636 v21184/m9662 v21221/m\
    9687 v21171/m9710 v21203/m9741 v21393/m9787 v21410/m9841 v33319/m9875 v33357/m9903 v33566/m992\
    6 v33644/m9950 v33544/m9972 v33622/m9992 v34407/m10021 v34445/m10056;v21097/m9612 v21125/m963\
    6 v21186/m9660 v21224/m9687 v21175/m9711 v21214/m9742 v21396/m9788 v21413/m9842 v33325/m9875 v\
    33363/m9903 v33571/m9926 v33649/m9950 v33552/m9972 v33630/m9992 v34412/m10021 v34450/m10056;v2\
    1098/m9610 v21120/m9636 v21184/m9663 v21221/m9688 v21177/m9713 v21209/m9742 v21393/m9792 v2141\
    0/m9846 v33311/m9875 v33349/m9903 v33560/m9926 v33638/m9950 v33535/m9972 v33613/m9992 v34400/m\
    10022 v34438/m10057;v27454/m9619 v27505/m9640 v27627/m9666 v27685/m9692 v27771/m9719 v27857/m9\
    747 v29750/m9797 v29816/m9851 v29670/m9879 v33104/m9907 v34924/m9931 v35042/m9954 v29729/m997\
    5 v33194/m9995 v37117/m10026 v37201/m10060;v27459/m9619 v27508/m9640 v27633/m9666 v27688/m969\
    2 v27776/m9719 v27861/m9747 v29752/m9797 v29818/m9851 v29665/m9879 v33098/m9907 v34921/m9930 v\
    35039/m9954 v29728/m9975 v33193/m9995 v37116/m10026 v37200/m10060;v27463/m9619 v27502/m9640 v2\
    7632/m9666 v27682/m9692 v27772/m9718 v27839/m9747 v29747/m9797 v29813/m9851 v29671/m9881 v3310\
    6/m9908 v34925/m9933 v35043/m9955 v29730/m9975 v33196/m9995 v37120/m10026 v37192/m10060;v27463\
    /m9618 v27498/m9640 v27629/m9667 v27678/m9692 v27777/m9718 v27846/m9747 v29743/m9797 v29809/m9\
    851 v29672/m9882 v33107/m9908 v34914/m9932 v35034/m9955 v29731/m9975 v33197/m9995 v37119/m1002\
    6 v37187/m10060;v27779/m9622 v27810/m9643 v27957/m9670 v28026/m9695 v27960/m9726 v28027/m9752 \
    v30021/m9802 v30064/m9856 v35682/m9886 v35772/m9911 v35723/m9936 v35822/m9959 v35716/m9980 v35\
    815/m9999 v37643/m10030 v37694/m10064"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows024From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v21092 v21109 v21170 v21199 v21170 v21199 v21389 v21406 v33317 v3335\
    5 v33542 v33620 v33542 v33620 v34405 v34443;v21094 v21111 v21172 v21201 v21177 v21212 v21391 v\
    21408 v33318 v33356 v33543 v33621 v33550 v33628 v34406 v34444;v21093 v21110 v21171 v21200 v211\
    75 v21207 v21390 v21407 v33309 v33347 v33541 v33619 v33533 v33611 v34397 v34435;v27445 v27479 \
    v27616 v27651 v27758 v27848 v29706 v29772 v29662 v33087 v34920 v35029 v29735 v33201 v37106 v37\
    159;v27446 v27481 v27618 v27653 v27759 v27849 v29707 v29773 v29661 v33086 v34918 v35027 v2973\
    4 v33200 v37105 v37158;v27447 v27478 v27615 v27650 v27761 v27834 v29705 v29771 v29666 v33092 v\
    34922 v35031 v29736 v33203 v37102 v37155;v27447 v27477 v27614 v27649 v27762 v27841 v29704 v297\
    70 v29667 v33093 v34913 v35026 v29737 v33204 v37101 v37154;v27763 v27794 v27941 v27983 v27953 \
    v28013 v29996 v30039 v35679 v35769 v35705 v35804 v35720 v35819 v37631 v37682"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v21092/m9613 v21109/m9635 v21170/m9662 v21199/m9687 v21170/m9712 v21\
    199/m9741 v21389/m9785 v21406/m9839 v33317/m9874 v33355/m9902 v33542/m9926 v33620/m9950 v33542\
    /m9972 v33620/m9992 v34405/m10019 v34443/m10054;v21094/m9613 v21111/m9635 v21172/m9662 v21201/\
    m9687 v21177/m9710 v21212/m9741 v21391/m9785 v21408/m9839 v33318/m9874 v33356/m9902 v33543/m99\
    26 v33621/m9950 v33550/m9972 v33628/m9992 v34406/m10019 v34444/m10054;v21093/m9613 v21110/m963\
    5 v21171/m9662 v21200/m9687 v21175/m9712 v21207/m9741 v21390/m9786 v21407/m9840 v33309/m9875 v\
    33347/m9903 v33541/m9926 v33619/m9950 v33533/m9972 v33611/m9992 v34397/m10022 v34435/m10057;v2\
    7445/m9619 v27479/m9640 v27616/m9667 v27651/m9692 v27758/m9719 v27848/m9747 v29706/m9797 v2977\
    2/m9851 v29662/m9880 v33087/m9907 v34920/m9931 v35029/m9954 v29735/m9975 v33201/m9995 v37106/m\
    10025 v37159/m10060;v27446/m9619 v27481/m9640 v27618/m9667 v27653/m9692 v27759/m9719 v27849/m9\
    747 v29707/m9797 v29773/m9851 v29661/m9879 v33086/m9907 v34918/m9931 v35027/m9954 v29734/m997\
    5 v33200/m9995 v37105/m10025 v37158/m10060;v27447/m9619 v27478/m9640 v27615/m9667 v27650/m969\
    2 v27761/m9719 v27834/m9747 v29705/m9797 v29771/m9851 v29666/m9880 v33092/m9907 v34922/m9931 v\
    35031/m9954 v29736/m9975 v33203/m9995 v37102/m10025 v37155/m10060;v27447/m9618 v27477/m9640 v2\
    7614/m9667 v27649/m9692 v27762/m9719 v27841/m9747 v29704/m9797 v29770/m9851 v29667/m9880 v3309\
    3/m9907 v34913/m9930 v35026/m9954 v29737/m9975 v33204/m9995 v37101/m10025 v37154/m10060;v27763\
    /m9622 v27794/m9643 v27941/m9671 v27983/m9695 v27953/m9726 v28013/m9752 v29996/m9802 v30039/m9\
    856 v35679/m9886 v35769/m9911 v35705/m9936 v35804/m9959 v35720/m9980 v35819/m9999 v37631/m1002\
    9 v37682/m10063"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v21099 v21123 v21178 v21213 v21178 v21213 v21395 v21412 v33324 v333\
    62 v33551 v33629 v33551 v33629 v34411 v34449;v21098 v21118 v21177 v21212 v21176 v21208 v21391 \
    v21408 v33310 v33348 v33549 v33627 v33534 v33612 v34398 v34436;v27455 v27492 v27621 v27672 v27\
    772 v27856 v29730 v29796 v29672 v33108 v34914 v35022 v29747 v33216 v37120 v37176;v27460 v2749\
    4 v27625 v27674 v27777 v27860 v29731 v29797 v29667 v33102 v34913 v35021 v29743 v33211 v37119 v\
    37175;v27458 v27491 v27624 v27671 v27771 v27838 v29729 v29795 v29674 v33115 v34915 v35023 v297\
    50 v33223 v37117 v37172;v27457 v27490 v27623 v27670 v27776 v27845 v29728 v29794 v29676 v33117 \
    v34912 v35020 v29752 v33225 v37116 v37171;v27775 v27806 v27947 v28007 v27959 v28022 v30017 v30\
    060 v35674 v35764 v35697 v35796 v35724 v35823 v37637 v37688"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v21099/m9611 v21123/m9635 v21178/m9660 v21213/m9687 v21178/m9710 v2\
    1213/m9741 v21395/m9785 v21412/m9839 v33324/m9874 v33362/m9902 v33551/m9926 v33629/m9950 v3355\
    1/m9972 v33629/m9992 v34411/m10019 v34449/m10054;v21098/m9614 v21118/m9636 v21177/m9661 v21212\
    /m9688 v21176/m9712 v21208/m9741 v21391/m9789 v21408/m9843 v33310/m9875 v33348/m9903 v33549/m9\
    926 v33627/m9950 v33534/m9972 v33612/m9992 v34398/m10022 v34436/m10057;v27455/m9619 v27492/m96\
    40 v27621/m9666 v27672/m9692 v27772/m9719 v27856/m9747 v29730/m9797 v29796/m9851 v29672/m9879 \
    v33108/m9907 v34914/m9931 v35022/m9954 v29747/m9975 v33216/m9995 v37120/m10025 v37176/m10060;v\
    27460/m9618 v27494/m9640 v27625/m9666 v27674/m9692 v27777/m9719 v27860/m9747 v29731/m9797 v297\
    97/m9851 v29667/m9879 v33102/m9907 v34913/m9931 v35021/m9954 v29743/m9975 v33211/m9995 v37119/\
    m10025 v37175/m10060;v27458/m9618 v27491/m9640 v27624/m9666 v27671/m9692 v27771/m9718 v27838/m\
    9747 v29729/m9797 v29795/m9851 v29674/m9879 v33115/m9907 v34915/m9931 v35023/m9954 v29750/m997\
    5 v33223/m9995 v37117/m10025 v37172/m10060;v27457/m9618 v27490/m9640 v27623/m9666 v27670/m969\
    2 v27776/m9718 v27845/m9747 v29728/m9797 v29794/m9851 v29676/m9879 v33117/m9907 v34912/m9931 v\
    35020/m9954 v29752/m9975 v33225/m9995 v37116/m10025 v37171/m10060;v27775/m9622 v27806/m9643 v2\
    7947/m9670 v28007/m9695 v27959/m9726 v28022/m9752 v30017/m9802 v30060/m9856 v35674/m9886 v3576\
    4/m9911 v35697/m9936 v35796/m9959 v35724/m9980 v35823/m9999 v37637/m10029 v37688/m10063"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows024From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v21097 v21117 v21175 v21207 v21175 v21207 v21390 v21407 v33308 v33\
    346 v33532 v33610 v33532 v33610 v34396 v34434;v27453 v27486 v27623 v27666 v27770 v27855 v2971\
    5 v29781 v29665 v33090 v34921 v35030 v29714 v33177 v37096 v37149;v27455 v27488 v27625 v27668 v\
    27775 v27859 v29716 v29782 v29664 v33089 v34919 v35028 v29713 v33176 v37095 v37148;v27452 v274\
    85 v27622 v27665 v27770 v27837 v29714 v29780 v29666 v33092 v34922 v35031 v29715 v33179 v37096 \
    v37145;v27451 v27484 v27621 v27664 v27775 v27844 v29713 v29779 v29667 v33093 v34913 v35026 v29\
    716 v33180 v37095 v37144;v27770 v27801 v27949 v28000 v27958 v28018 v30012 v30055 v35680 v3577\
    0 v35706 v35805 v35711 v35810 v37623 v37674"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v21097/m9613 v21117/m9635 v21175/m9663 v21207/m9688 v21175/m9\
      713 v21207/m9742 v21390/m9790 v21407/m9844 v33308/m9874 v33346/m9902 v33532/m9926 v33610\
      /m9950 v33532/m9972 v33610/m9992 v34396/m10019 v34434/m10054;v27453/m9618 v27486/m9640 v\
      27623/m9667 v27666/m9692 v27770/m9719 v27855/m9747 v29715/m9797 v29781/m9851 v29665/m988\
      2 v33090/m9908 v34921/m9933 v35030/m9955 v29714/m9975 v33177/m9995 v37096/m10026 v37149/\
      m10060;v27455/m9618 v27488/m9640 v27625/m9667 v27668/m9692 v27775/m9719 v27859/m9747 v29\
      716/m9797 v29782/m9851 v29664/m9879 v33089/m9908 v34919/m9933 v35028/m9955 v29713/m9975 \
      v33176/m9995 v37095/m10026 v37148/m10060;v27452/m9618 v27485/m9640 v27622/m9667 v27665/m\
      9692 v27770/m9718 v27837/m9747 v29714/m9797 v29780/m9851 v29666/m9882 v33092/m9908 v3492\
      2/m9933 v35031/m9955 v29715/m9975 v33179/m9995 v37096/m10025 v37145/m10060;v27451/m9618 \
      v27484/m9640 v27621/m9667 v27664/m9692 v27775/m9718 v27844/m9747 v29713/m9797 v29779/m98\
      51 v29667/m9882 v33093/m9908 v34913/m9932 v35026/m9955 v29716/m9975 v33180/m9995 v37095/\
      m10025 v37144/m10060;v27770/m9622 v27801/m9643 v27949/m9671 v28000/m9695 v27958/m9725 v2\
      8018/m9752 v30012/m9802 v30055/m9856 v35680/m9887 v35770/m9912 v35706/m9937 v35805/m996\
      0 v35711/m9980 v35810/m9999 v37623/m10029 v37674/m10063"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18207 v18620 v19032 v19522 v19032 v19522 v20812 v20938 v25628 v2\
    5847 v25999 v26737 v25999 v26737 v30309 v30756;v18202 v18614 v19019 v19507 v19026 v19515 v2080\
    8 v20933 v25622 v25840 v25984 v26720 v25992 v26729 v30304 v30750;v18208 v18622 v19037 v19528 v\
    19034 v19525 v20814 v20941 v25629 v25850 v26005 v26743 v26003 v26741 v30311 v30759;v18209 v186\
    23 v19036 v19527 v19035 v19526 v20813 v20940 v25631 v25849 v26001 v26742 v26004 v26740 v30310 \
    v30758;v20109 v20159 v21095 v21129 v20229 v20307 v21185 v21228 v28468 v28578 v31403 v31470 v28\
    699 v28831 v31537 v31589"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18207/m9623 v18620/m9644 v19032/m9672 v19522/m9696 v19032/m9727 \
    v19522/m9753 v20812/m9803 v20938/m9857 v25628/m9890 v25847/m9914 v25999/m9938 v26737/m9961 v25\
    999/m9981 v26737/m10000 v30309/m10031 v30756/m10065;v18202/m9623 v18614/m9644 v19019/m9672 v19\
    507/m9696 v19026/m9727 v19515/m9753 v20808/m9804 v20933/m9858 v25622/m9889 v25840/m9914 v25984\
    /m9938 v26720/m9961 v25992/m9981 v26729/m10000 v30304/m10032 v30750/m10066;v18208/m9624 v18622\
    /m9645 v19037/m9672 v19528/m9696 v19034/m9727 v19525/m9753 v20814/m9805 v20941/m9859 v25629/m9\
    890 v25850/m9915 v26005/m9938 v26743/m9961 v26003/m9981 v26741/m10000 v30311/m10033 v30759/m10\
    067;v18209/m9624 v18623/m9645 v19036/m9672 v19527/m9696 v19035/m9727 v19526/m9753 v20813/m980\
    6 v20940/m9860 v25631/m9889 v25849/m9915 v26001/m9938 v26742/m9961 v26004/m9981 v26740/m10000 \
    v30310/m10034 v30758/m10068;v20109/m9625 v20159/m9646 v21095/m9673 v21129/m9697 v20229/m9728 v\
    20307/m9754 v21185/m9808 v21228/m9861 v28468/m9891 v28578/m9916 v31403/m9940 v31470/m9962 v286\
    99/m9982 v28831/m10001 v31537/m10036 v31589/m10069"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows024From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18201 v18613 v19018 v19506 v19018 v19506 v20807 v20932 v25621 v\
    25839 v25983 v26719 v25983 v26719 v30303 v30749;v18203 v18616 v19031 v19521 v19021 v19510 v208\
    11 v20937 v25623 v25843 v25998 v26735 v25988 v26724 v30307 v30754;v18204 v18617 v19030 v19520 \
    v19022 v19511 v20810 v20936 v25627 v25842 v25994 v26734 v25989 v26723 v30306 v30753;v20104 v20\
    156 v21096 v21130 v20226 v20304 v21181 v21227 v28459 v28569 v31399 v31468 v28690 v28822 v3153\
    2 v31587"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18201/m9623 v18613/m9644 v19018/m9672 v19506/m9696 v19018/m972\
    7 v19506/m9753 v20807/m9803 v20932/m9857 v25621/m9890 v25839/m9914 v25983/m9938 v26719/m9961 v\
    25983/m9981 v26719/m10000 v30303/m10031 v30749/m10065;v18203/m9624 v18616/m9645 v19031/m9672 v\
    19521/m9696 v19021/m9727 v19510/m9753 v20811/m9805 v20937/m9859 v25623/m9890 v25843/m9915 v259\
    98/m9938 v26735/m9961 v25988/m9981 v26724/m10000 v30307/m10033 v30754/m10067;v18204/m9624 v186\
    17/m9645 v19030/m9672 v19520/m9696 v19022/m9727 v19511/m9753 v20810/m9805 v20936/m9859 v25627/\
    m9890 v25842/m9915 v25994/m9938 v26734/m9961 v25989/m9981 v26723/m10000 v30306/m10033 v30753/m\
    10067;v20104/m9625 v20156/m9646 v21096/m9673 v21130/m9697 v20226/m9728 v20304/m9754 v21181/m98\
    08 v21227/m9861 v28459/m9891 v28569/m9916 v31399/m9940 v31468/m9962 v28690/m9982 v28822/m1000\
    1 v31532/m10036 v31587/m10069"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18212 v18629 v19046 v19543 v19046 v19543 v20822 v20952 v25633 \
    v25862 v26023 v26765 v26023 v26765 v30321 v30773;v18213 v18630 v19045 v19542 v19049 v19546 v20\
    820 v20950 v25635 v25859 v26014 v26764 v26025 v26761 v30318 v30770;v20113 v20162 v21097 v2112\
    5 v20232 v20310 v21186 v21224 v28470 v28580 v31404 v31461 v28701 v28833 v31538 v31583"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18212/m9623 v18629/m9644 v19046/m9672 v19543/m9696 v19046/m972\
    7 v19543/m9753 v20822/m9803 v20952/m9857 v25633/m9890 v25862/m9914 v26023/m9938 v26765/m9961 v\
    26023/m9981 v26765/m10000 v30321/m10031 v30773/m10065;v18213/m9623 v18630/m9644 v19045/m9672 v\
    19542/m9696 v19049/m9727 v19546/m9753 v20820/m9806 v20950/m9860 v25635/m9889 v25859/m9915 v260\
    14/m9938 v26764/m9961 v26025/m9981 v26761/m10000 v30318/m10034 v30770/m10068;v20113/m9625 v201\
    62/m9646 v21097/m9673 v21125/m9697 v20232/m9728 v20310/m9754 v21186/m9808 v21224/m9861 v28470/\
    m9891 v28580/m9916 v31404/m9940 v31461/m9962 v28701/m9982 v28833/m10001 v31538/m10036 v31583/m\
    10069"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block057.Rows032From000

open EN.Certificate.ReplayGluingRows.Block057



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18215 v18632 v19048 v19545 v19048 v19545 v20819 v20949 v2564\
    0 v25858 v26015 v26760 v26015 v26760 v30317 v30769;v20114 v20161 v21098 v21120 v20231 v20309 v\
    21184 v21221 v28469 v28579 v31401 v31456 v28700 v28832 v31535 v31579"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18215/m9623 v18632/m9644 v19048/m9672 v19545/m9696 v19048/m97\
    27 v19545/m9753 v20819/m9803 v20949/m9857 v25640/m9890 v25858/m9914 v26015/m9938 v26760/m9961 \
    v26015/m9981 v26760/m10000 v30317/m10031 v30769/m10065;v20114/m9625 v20161/m9646 v21098/m9673 \
    v21120/m9697 v20231/m9728 v20309/m9754 v21184/m9807 v21221/m9861 v28469/m9891 v28579/m9916 v31\
    401/m9939 v31456/m9962 v28700/m9982 v28832/m10001 v31535/m10035 v31579/m10069"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21090 v21127 v21179 v21225 v21179 v21225 v21397 v21414 v3333\
    3 v33371 v33581 v33659 v33581 v33659 v34419 v34457"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21090/m9626 v21127/m9647 v21179/m9674 v21225/m9698 v21179/m9\
    729 v21225/m9755 v21397/m9809 v21414/m9862 v33333/m9892 v33371/m9917 v33581/m9941 v33659/m996\
    3 v33581/m9983 v33659/m10002 v34419/m10037 v34457/m10070"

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

end EN.Certificate.ReplayGluingRows.Block057.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block057 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block057



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block057.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block057.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block057.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block057.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block057.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block057.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block057.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block057.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block057
end
end
