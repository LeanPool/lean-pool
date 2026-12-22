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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size7Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block016Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock016.B0004

/-! Check a group of gluing witnesses for block 016. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows032From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15939 v15952 v15952 v16010 v15952 v16010 v16209 v16390 v1\
    5952 v16209 v16010 v16390 v16010 v16390 v16390 v17726;v00748;v03794 v03863 v03863 v04190;v1594\
    0 v15953 v15953 v16011 v15953 v16011 v16210 v16391 v15953 v16210 v16011 v16391 v16011 v16391 v\
    16391 v17727;v03794 v03848 v03848 v04143;v15940 v15950 v15953 v16007 v15950 v16003 v16206 v163\
    80 v15953 v16206 v16011 v16386 v16007 v16380 v16386 v17723;v00735;v03799 v04073 v04073 v04323;\
    v03789 v03856 v03856 v04182;v15941 v15991 v16186 v16354 v15991 v16065 v16821 v17179 v16186 v16\
    821 v16797 v18315 v16354 v17179 v18315 v19275;v00747;v03805 v04085 v04085 v04335;v03793 v0386\
    1 v03861 v04187;v15942 v15993 v16188 v16356 v15993 v16067 v16823 v17181 v16188 v16823 v16799 v\
    18317 v16356 v17181 v18317 v19276;v03793 v03845 v03845 v04140;v15942 v15993 v16187 v16355 v159\
    93 v16067 v16817 v17174 v16187 v16817 v16792 v18300 v16355 v17174 v18300 v19261;v03810 v04091 \
    v04091 v04341;v15943 v15994 v16189 v16359 v15994 v16068 v16824 v17183 v16189 v16824 v16801 v18\
    321 v16359 v17183 v18321 v19278;v03838 v04155 v04155 v04399;v15948 v16005 v16203 v16384 v1600\
    5 v16079 v16846 v17218 v16203 v16846 v16840 v18358 v16384 v17218 v18358 v19317;v03848 v04167 v\
    04167 v04411;v15950 v16007 v16206 v16386 v16007 v16081 v16848 v17220 v16206 v16848 v16843 v183\
    60 v16386 v17220 v18360 v19318"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15939/m501 v15952/m509 v15952/m517 v16010/m525 v15952/m53\
    0 v16010/m538 v16209/m543 v16390/m550 v15952/m554 v16209/m562 v16010/m569 v16390/m575 v16010/m\
    582 v16390/m587 v16390/m591 v17726/m598;v00748/m27;v03794/m81 v03863/m105 v03863/m489 v04190/m\
    497;v15940/m501 v15953/m509 v15953/m517 v16011/m525 v15953/m530 v16011/m538 v16210/m543 v16391\
    /m550 v15953/m554 v16210/m562 v16011/m569 v16391/m575 v16011/m582 v16391/m587 v16391/m591 v177\
    27/m598;v03794/m473 v03848/m480 v03848/m490 v04143/m497;v15940/m502 v15950/m510 v15953/m518 v1\
    6007/m525 v15950/m531 v16003/m538 v16206/m544 v16380/m550 v15953/m555 v16206/m563 v16011/m570 \
    v16386/m576 v16007/m582 v16380/m587 v16386/m592 v17723/m599;v00735/m27;v03799/m478 v04073/m48\
    4 v04073/m495 v04323/m499;v03789/m81 v03856/m105 v03856/m489 v04182/m497;v15941/m505 v15991/m5\
    13 v16186/m521 v16354/m527 v15991/m534 v16065/m540 v16821/m547 v17179/m552 v16186/m558 v16821/\
    m566 v16797/m573 v18315/m579 v16354/m584 v17179/m589 v18315/m595 v19275/m602;v00747/m30;v03805\
    /m478 v04085/m484 v04085/m495 v04335/m499;v03793/m84 v03861/m107 v03861/m491 v04187/m498;v1594\
    2/m505 v15993/m513 v16188/m521 v16356/m527 v15993/m534 v16067/m540 v16823/m547 v17181/m552 v16\
    188/m558 v16823/m566 v16799/m573 v18317/m579 v16356/m584 v17181/m589 v18317/m595 v19276/m602;v\
    03793/m474 v03845/m480 v03845/m490 v04140/m497;v15942/m507 v15993/m515 v16187/m522 v16355/m52\
    7 v15993/m536 v16067/m541 v16817/m548 v17174/m552 v16187/m559 v16817/m567 v16792/m573 v18300/m\
    579 v16355/m584 v17174/m589 v18300/m595 v19261/m602;v03810/m478 v04091/m484 v04091/m495 v04341\
    /m499;v15943/m505 v15994/m513 v16189/m521 v16359/m527 v15994/m534 v16068/m540 v16824/m547 v171\
    83/m552 v16189/m558 v16824/m566 v16801/m573 v18321/m579 v16359/m584 v17183/m589 v18321/m595 v1\
    9278/m602;v03838/m479 v04155/m485 v04155/m496 v04399/m500;v15948/m508 v16005/m516 v16203/m523 \
    v16384/m528 v16005/m537 v16079/m542 v16846/m549 v17218/m553 v16203/m560 v16846/m568 v16840/m57\
    4 v18358/m580 v16384/m585 v17218/m590 v18358/m596 v19317/m603;v03848/m479 v04167/m485 v04167/m\
    496 v04411/m500;v15950/m508 v16007/m516 v16206/m523 v16386/m528 v16007/m537 v16081/m542 v16848\
    /m549 v17220/m553 v16206/m560 v16848/m568 v16843/m574 v18360/m580 v16386/m585 v17220/m590 v183\
    60/m596 v19318/m603"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00046;v00136;v00736;v00160;v00748;v00067;v00214;v00159;v\
    00785;v00044;v00249;v00134;v00822;v00158;v00838;v00265;v00859;v00362;v00924;v00421;v00956"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00046/m1;v00136/m4;v00736/m30;v00160/m7;v00748/m33;v0006\
    7/m1;v00214/m8;v00159/m4;v00785/m40;v00044/m1;v00249/m8;v00134/m6;v00822/m40;v00158/m7;v00838/\
    m40;v00265/m9;v00859/m40;v00362/m10;v00924/m42;v00421/m10;v00956/m42"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows032From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows032From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00736 v00956;v03790 v03858 v03858 v04185;v00748 v00924;\
    v03794 v03848 v03863 v04167;v00159;v00785 v01329;v00747 v00966;v03805 v04085 v04769 v05559;v00\
    134;v00822 v01387;v00734 v00953;v03816 v04103 v04821 v05622;v00746 v00920;v03822 v04108 v0480\
    1 v05594;v00859 v01408;v03828 v04115 v04827 v05643;v00924 v01577;v03848 v04167 v04873 v05758;v\
    00956 v01635;v03858 v04185 v04889 v05784"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00736/m30 v00956/m61;v03790/m84 v03858/m97 v03858/m107 \
    v04185/m115;v00748/m34 v00924/m62;v03794/m86 v03848/m98 v03863/m109 v04167/m115;v00159/m4;v007\
    85/m43 v01329/m63;v00747/m30 v00966/m61;v03805/m88 v04085/m99 v04769/m110 v05559/m116;v00134/m\
    6;v00822/m43 v01387/m63;v00734/m36 v00953/m61;v03816/m88 v04103/m99 v04821/m110 v05622/m116;v0\
    0746/m38 v00920/m62;v03822/m89 v04108/m99 v04801/m111 v05594/m116;v00859/m43 v01408/m63;v03828\
    /m88 v04115/m99 v04827/m110 v05643/m116;v00924/m45 v01577/m65;v03848/m93 v04167/m103 v04873/m1\
    12 v05758/m117;v00956/m45 v01635/m65;v03858/m93 v04185/m103 v04889/m113 v05784/m118"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15939 v15952 v15952 v16010 v15952 v16010 v16209 v1639\
    0 v15952 v16209 v16010 v16390 v16010 v16390 v16390 v17726;v03794 v03848 v03848 v04143;v15940 v\
    15950 v15953 v16007 v15950 v16003 v16206 v16380 v15953 v16206 v16011 v16386 v16007 v16380 v163\
    86 v17723;v00747;v03805 v04085 v04085 v04335;v03793 v03861 v03861 v04187;v15942 v15993 v16188 \
    v16356 v15993 v16067 v16823 v17181 v16188 v16823 v16799 v18317 v16356 v17181 v18317 v19276;v00\
    734;v03816 v04103 v04103 v04353;v03788 v03855 v03855 v04181;v15944 v15996 v16196 v16365 v1599\
    6 v16070 v16827 v17186 v16196 v16827 v16808 v18328 v16365 v17186 v18328 v19280;v03792 v03844 v\
    03844 v04139;v15945 v15997 v16193 v16361 v15997 v16071 v16818 v17175 v16193 v16818 v16794 v183\
    02 v16361 v17175 v18302 v19262;v03828 v04115 v04115 v04359;v15946 v15998 v16198 v16369 v15998 \
    v16072 v16828 v17188 v16198 v16828 v16810 v18332 v16369 v17188 v18332 v19282;v03848 v04167 v04\
    167 v04411;v15950 v16007 v16206 v16386 v16007 v16081 v16848 v17220 v16206 v16848 v16843 v1836\
    0 v16386 v17220 v18360 v19318;v03858 v04185 v04185 v04429;v15952 v16010 v16209 v16390 v16010 v\
    16084 v16852 v17225 v16209 v16852 v16852 v18365 v16390 v17225 v18365 v19322"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15939/m503 v15952/m511 v15952/m519 v16010/m526 v1\
      5952/m532 v16010/m539 v16209/m545 v16390/m551 v15952/m556 v16209/m564 v16010/m571 v16390\
      /m577 v16010/m583 v16390/m588 v16390/m593 v17726/m600;v03794/m475 v03848/m481 v03848/m49\
      2 v04143/m498;v15940/m504 v15950/m512 v15953/m520 v16007/m526 v15950/m533 v16003/m539 v1\
      6206/m546 v16380/m551 v15953/m557 v16206/m565 v16011/m572 v16386/m578 v16007/m583 v16380\
      /m588 v16386/m594 v17723/m601;v00747/m30;v03805/m478 v04085/m484 v04085/m495 v04335/m499\
      \x3bv03793/m84 v03861/m107 v03861/m491 v04187/m498;v15942/m505 v15993/m513 v16188/m521 v\
      16356/m527 v15993/m534 v16067/m540 v16823/m547 v17181/m552 v16188/m558 v16823/m566 v1679\
      9/m573 v18317/m579 v16356/m584 v17181/m589 v18317/m595 v19276/m602;v00734/m36;v03816/m47\
      8 v04103/m484 v04103/m495 v04353/m499;v03788/m476 v03855/m482 v03855/m493 v04181/m498;v1\
      5944/m505 v15996/m513 v16196/m521 v16365/m527 v15996/m534 v16070/m540 v16827/m547 v17186\
      /m552 v16196/m558 v16827/m566 v16808/m573 v18328/m579 v16365/m584 v17186/m589 v18328/m59\
      5 v19280/m602;v03792/m477 v03844/m483 v03844/m494 v04139/m498;v15945/m506 v15997/m514 v1\
      6193/m522 v16361/m527 v15997/m535 v16071/m540 v16818/m548 v17175/m552 v16193/m559 v16818\
      /m567 v16794/m573 v18302/m579 v16361/m584 v17175/m589 v18302/m595 v19262/m602;v03828/m47\
      8 v04115/m484 v04115/m495 v04359/m499;v15946/m505 v15998/m513 v16198/m521 v16369/m527 v1\
      5998/m534 v16072/m540 v16828/m547 v17188/m552 v16198/m558 v16828/m566 v16810/m573 v18332\
      /m579 v16369/m584 v17188/m589 v18332/m595 v19282/m602;v03848/m479 v04167/m485 v04167/m49\
      6 v04411/m500;v15950/m508 v16007/m516 v16206/m523 v16386/m528 v16007/m537 v16081/m542 v1\
      6848/m549 v17220/m553 v16206/m560 v16848/m568 v16843/m574 v18360/m580 v16386/m585 v17220\
      /m590 v18360/m596 v19318/m603;v03858/m479 v04185/m485 v04185/m496 v04429/m500;v15952/m50\
      8 v16010/m516 v16209/m524 v16390/m529 v16010/m537 v16084/m542 v16852/m549 v17225/m553 v1\
      6209/m561 v16852/m568 v16852/m574 v18365/m581 v16390/m586 v17225/m590 v18365/m597 v19322\
      /m603"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows032From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows040From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00748 v00903;v03794 v03842 v03848 v04137;v00159;v0078\
    5 v01308;v00747 v00921;v03805 v04078 v04763 v05503;v00158;v00838 v01329;v00746 v00920;v03822 v\
    04085 v04801 v05517;v00746 v00901;v03822 v04085 v04794 v05510;v00859 v01371;v03828 v04097 v048\
    08 v05538;v00924 v01556;v03848 v04160 v04862 v05704;v00968 v01577;v03863 v04167 v04873 v05718"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00748/m35 v00903/m59;v03794/m87 v03842/m95 v03848/m10\
    8 v04137/m114;v00159/m5;v00785/m44 v01308/m63;v00747/m31 v00921/m59;v03805/m90 v04078/m99 v047\
    63/m110 v05503/m116;v00158/m7;v00838/m43 v01329/m64;v00746/m37 v00920/m61;v03822/m88 v04085/m1\
    01 v04801/m110 v05517/m116;v00746/m39 v00901/m61;v03822/m92 v04085/m102 v04794/m110 v05510/m11\
    6;v00859/m44 v01371/m64;v03828/m90 v04097/m101 v04808/m110 v05538/m116;v00924/m46 v01556/m65;v\
    03848/m94 v04160/m103 v04862/m113 v05704/m117;v00968/m45 v01577/m66;v03863/m93 v04167/m104 v04\
    873/m113 v05718/m117"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15940 v15949 v15950 v16002 v15950 v16002 v16204 v163\
    77 v15953 v16205 v16007 v16379 v16007 v16379 v16385 v17722;v00747;v03805 v04078 v04085 v04329;\
    v03793 v03845 v03861 v04163;v15942 v15992 v16187 v16348 v15993 v16066 v16817 v17168 v16188 v16\
    822 v16798 v18308 v16356 v17180 v18316 v19268;v00746;v03822 v04085 v04108 v04335;v03792 v0384\
    4 v03860 v04162;v15945 v15993 v16193 v16350 v15997 v16067 v16818 v17169 v16197 v16823 v16804 v\
    18310 v16366 v17181 v18323 v19269;v03792 v03840 v03844 v04133;v15945 v15993 v16192 v16349 v159\
    97 v16067 v16816 v17167 v16193 v16817 v16793 v18299 v16361 v17174 v18301 v19260;v03828 v04097 \
    v04115 v04348;v15946 v15995 v16194 v16353 v15998 v16069 v16819 v17171 v16198 v16825 v16807 v18\
    314 v16369 v17184 v18327 v19272;v03848 v04160 v04167 v04405;v15950 v16006 v16204 v16378 v1600\
    7 v16080 v16842 v17207 v16206 v16847 v16842 v18354 v16386 v17219 v18359 v19310;v03863 v04167 v\
    04190 v04411;v15953 v16007 v16206 v16380 v16011 v16081 v16843 v17208 v16210 v16848 v16848 v183\
    55 v16391 v17220 v18360 v19311"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15940/m634 v15949/m509 v15950/m649 v16002/m525 v1595\
    0/m654 v16002/m538 v16204/m667 v16377/m550 v15953/m672 v16205/m680 v16007/m688 v16379/m575 v16\
    007/m693 v16379/m587 v16385/m591 v17722/m598;v00747/m31;v03805/m608 v04078/m484 v04085/m624 v0\
    4329/m499;v03793/m604 v03845/m105 v03861/m619 v04163/m497;v15942/m635 v15992/m513 v16187/m521 \
    v16348/m527 v15993/m655 v16066/m540 v16817/m547 v17168/m552 v16188/m673 v16822/m566 v16798/m57\
    3 v18308/m579 v16356/m694 v17180/m589 v18316/m595 v19268/m602;v00746/m37;v03822/m478 v04085/m6\
    14 v04108/m495 v04335/m630;v03792/m605 v03844/m482 v03860/m620 v04162/m498;v15945/m505 v15993/\
    m642 v16193/m521 v16350/m527 v15997/m534 v16067/m661 v16818/m547 v17169/m552 v16197/m558 v1682\
    3/m681 v16804/m573 v18310/m579 v16366/m584 v17181/m698 v18323/m595 v19269/m602;v03792/m606 v03\
    840/m109 v03844/m621 v04133/m498;v15945/m636 v15993/m643 v16192/m521 v16349/m527 v15997/m656 v\
    16067/m662 v16816/m547 v17167/m552 v16193/m674 v16817/m682 v16793/m573 v18299/m579 v16361/m69\
    4 v17174/m698 v18301/m595 v19260/m602;v03828/m608 v04097/m614 v04115/m624 v04348/m630;v15946/m\
    635 v15995/m642 v16194/m521 v16353/m527 v15998/m655 v16069/m661 v16819/m547 v17171/m552 v16198\
    /m673 v16825/m681 v16807/m573 v18314/m579 v16369/m694 v17184/m698 v18327/m595 v19272/m602;v038\
    48/m609 v04160/m485 v04167/m625 v04405/m500;v15950/m637 v16006/m516 v16204/m524 v16378/m528 v1\
    6007/m657 v16080/m542 v16842/m549 v17207/m553 v16206/m675 v16847/m568 v16842/m574 v18354/m580 \
    v16386/m695 v17219/m590 v18359/m597 v19310/m603;v03863/m479 v04167/m615 v04190/m496 v04411/m63\
    1;v15953/m508 v16007/m644 v16206/m524 v16380/m528 v16011/m537 v16081/m663 v16843/m549 v17208/m\
    553 v16210/m561 v16848/m683 v16848/m574 v18355/m581 v16391/m586 v17220/m699 v18360/m597 v19311\
    /m603"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows040From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows040From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00042;v00179;v00132;v00763;v00064;v00213;v00155;v00\
    784;v00155;v00784;v00209;v00800;v00302;v00890;v00361;v00923"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00042/m0;v00179/m9;v00132/m2;v00763/m40;v00064/m1;v\
    00213/m8;v00155/m4;v00784/m40;v00155/m5;v00784/m41;v00209/m9;v00800/m40;v00302/m10;v00890/m42;\
    v00361/m10;v00923/m42"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00759 v01847;v00763 v01290;v03875 v04496 v04993 v0\
    6213;v00213;v00796 v01863;v00784 v01327;v03881 v04502 v05007 v06227;v00784 v01306;v03881 v0450\
    2 v05000 v06220;v00779 v01884;v03880 v04508 v05006 v06255;v01118 v02048;v03972 v04565 v05496 v\
    06661;v01161 v02085;v03985 v04577 v05517 v06681"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00759/m122 v01847/m155;v00763/m40 v01290/m151;v038\
    75/m197 v04496/m208 v04993/m223 v06213/m232;v00213/m8;v00796/m122 v01863/m155;v00784/m40 v0132\
    7/m151;v03881/m195 v04502/m208 v05007/m222 v06227/m232;v00784/m41 v01306/m152;v03881/m196 v045\
    02/m210 v05000/m222 v06220/m232;v00779/m123 v01884/m156;v03880/m198 v04508/m209 v05006/m223 v0\
    6255/m232;v01118/m127 v02048/m159;v03972/m202 v04565/m215 v05496/m225 v06661/m234;v01161/m126 \
    v02085/m159;v03985/m202 v04577/m215 v05517/m225 v06681/m234"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows040From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows040From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00732 v00946;v03798 v04071 v04755 v05542;v00155;v\
    00784 v01327;v00743 v00959;v03804 v04083 v04768 v05556;v00743 v00909;v03804 v04083 v04762 v055\
    49;v00800 v01348;v03809 v04089 v04774 v05577;v00890 v01538;v03837 v04153 v04856 v05743;v00923 \
    v01575;v03847 v04165 v04872 v05755"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00732/m27 v00946/m59;v03798/m88 v04071/m99 v04755\
    /m110 v05542/m116;v00155/m4;v00784/m43 v01327/m63;v00743/m30 v00959/m61;v03804/m88 v04083/m99 \
    v04768/m110 v05556/m116;v00743/m32 v00909/m60;v03804/m91 v04083/m100 v04762/m111 v05549/m116;v\
    00800/m43 v01348/m63;v03809/m88 v04089/m99 v04774/m110 v05577/m116;v00890/m45 v01538/m65;v0383\
    7/m93 v04153/m103 v04856/m112 v05743/m117;v00923/m45 v01575/m65;v03847/m93 v04165/m103 v04872/\
    m112 v05755/m117"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15956 v16140 v16260 v16550 v16260 v16550 v1\
      8277 v18709 v16398 v21692 v18019 v22190 v18019 v22190 v25641 v26292;v00784;v03881 v0450\
      2 v05007 v06227;v03804 v04083 v04768 v05556;v15957 v16141 v16262 v16552 v16262 v16552 v1\
      8279 v18711 v16401 v21693 v18022 v22192 v18022 v22192 v25643 v26293;v03804 v04076 v0476\
      2 v05500;v15957 v16141 v16261 v16551 v16262 v16552 v18278 v18710 v16400 v21686 v18020 v2\
      2182 v18021 v22191 v25642 v26284;v03880 v04508 v04999 v06234;v15958 v16142 v16264 v1655\
      6 v16263 v16553 v18280 v18713 v16399 v21695 v18024 v22197 v18023 v22195 v25644 v26296;v0\
      3972 v04565 v05219 v06465;v15975 v16152 v16347 v16616 v16304 v16587 v18307 v18746 v1674\
      4 v21715 v18252 v22365 v18155 v22290 v25695 v26346;v03985 v04577 v05240 v06479;v15977 v1\
      6154 v16350 v16619 v16307 v16589 v18310 v18749 v16747 v21717 v18256 v22368 v18159 v2229\
      2 v25699 v26347"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15956/m638 v16140/m645 v16260/m650 v16550/m652 v\
    16260/m658 v16550/m664 v18277/m668 v18709/m670 v16398/m676 v21692/m684 v18019/m689 v22190/m69\
    1 v18019/m696 v22190/m700 v25641/m702 v26292/m705;v00784/m40;v03881/m610 v04502/m616 v05007/m6\
    26 v06227/m632;v03804/m189 v04083/m218 v04768/m622 v05556/m629;v15957/m638 v16141/m645 v16262/\
    m650 v16552/m652 v16262/m658 v16552/m664 v18279/m668 v18711/m670 v16401/m676 v21693/m684 v1802\
    2/m689 v22192/m691 v18022/m696 v22192/m700 v25643/m702 v26293/m705;v03804/m607 v04076/m613 v04\
    762/m623 v05500/m629;v15957/m640 v16141/m647 v16261/m650 v16551/m652 v16262/m659 v16552/m665 v\
    18278/m668 v18710/m670 v16400/m677 v21686/m685 v18020/m689 v22182/m691 v18021/m696 v22191/m70\
    0 v25642/m703 v26284/m705;v03880/m611 v04508/m617 v04999/m627 v06234/m632;v15958/m639 v16142/m\
    646 v16264/m650 v16556/m652 v16263/m658 v16553/m664 v18280/m668 v18713/m670 v16399/m678 v21695\
    /m686 v18024/m689 v22197/m691 v18023/m696 v22195/m700 v25644/m703 v26296/m705;v03972/m612 v045\
    65/m618 v05219/m628 v06465/m633;v15975/m641 v16152/m648 v16347/m651 v16616/m653 v16304/m660 v1\
    6587/m666 v18307/m669 v18746/m671 v16744/m679 v21715/m687 v18252/m690 v22365/m692 v18155/m697 \
    v22290/m701 v25695/m704 v26346/m706;v03985/m612 v04577/m618 v05240/m628 v06479/m633;v15977/m64\
    1 v16154/m648 v16350/m651 v16619/m653 v16307/m660 v16589/m666 v18310/m669 v18749/m671 v16747/m\
    679 v21717/m687 v18256/m690 v22368/m692 v18159/m697 v22292/m701 v25699/m704 v26347/m706"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows040From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows040From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00039;v00248;v00128;v00821;v00152;v00837;v\
      00268;v00858;v00361;v00923;v00420;v00955"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00039/m1;v00248/m8;v00128/m6;v00821/m40;v00152/\
    m7;v00837/m40;v00268/m9;v00858/m40;v00361/m10;v00923/m42;v00420/m11;v00955/m120"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00870 v01916;v00821 v01385;v03887 v04519 v0505\
    0 v06304;v00837 v01326;v03892 v04524 v05025 v06269;v00853 v01937;v03896 v04531 v05054 v06332;v\
    01161 v02085;v03985 v04577 v05517 v06681;v01258 v02164;v04029 v04601 v05622 v06746"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00870/m122 v01916/m155;v00821/m40 v01385/m152;\
    v03887/m195 v04519/m208 v05050/m222 v06304/m232;v00837/m40 v01326/m152;v03892/m195 v04524/m20\
    8 v05025/m222 v06269/m232;v00853/m123 v01937/m156;v03896/m198 v04531/m209 v05054/m223 v06332/m\
    232;v01161/m126 v02085/m159;v03985/m202 v04577/m215 v05517/m225 v06681/m234;v01258/m126 v02164\
    /m159;v04029/m202 v04601/m215 v05622/m225 v06746/m234"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows040From000

end
