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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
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
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P002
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
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block016Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock017.B0004

/-! Check a group of gluing witnesses for block 017. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows032From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16011 v16172 v16386 v16657 v16386 v16657 v18359 v18809 v1\
    6841 v21735 v18347 v22438 v18347 v22438 v25728 v26395;v04197 v04683 v05765 v06928;v16012 v1617\
    3 v16393 v16665 v16387 v16658 v18363 v18814 v16844 v21738 v18362 v22466 v18351 v22442 v25732 v\
    26402;v00918;v03984 v04576 v05502 v06672;v16024 v16439 v16439 v17753 v16913 v18469 v22228 v228\
    11 v16913 v22228 v18469 v22811 v18987 v26107 v26107 v30633;v00963;v04034 v04605 v05558 v06719;\
    v16030 v16451 v16451 v17758 v16919 v18485 v22244 v22820 v16919 v22244 v18485 v22820 v18995 v26\
    118 v26118 v30640;v04048 v04618 v05565 v06726;v16031 v16453 v16454 v17760 v16920 v18486 v2224\
    5 v22821 v16922 v22248 v18488 v22824 v18996 v26119 v26120 v30641;v04142 v04656 v05703 v06872;v\
    16048 v16487 v16582 v17826 v16971 v18560 v22283 v22853 v17136 v22398 v18738 v23079 v19144 v262\
    18 v26317 v30670;v04189 v04676 v05757 v06919;v16058 v16499 v16601 v17838 v16988 v18585 v22299 \
    v22862 v17144 v22414 v18757 v23095 v19156 v26239 v26330 v30680;v04166 v04655 v05709 v06827;v16\
    053 v16493 v16595 v17833 v16979 v18569 v22274 v22845 v17143 v22406 v18756 v23088 v19154 v2622\
    8 v26328 v30661;v04196 v04682 v05764 v06926;v16059 v16500 v16604 v17840 v16989 v18586 v22300 v\
    22863 v17146 v22417 v18760 v23099 v19157 v26240 v26332 v30681;v16060 v16501 v16603 v17841 v169\
    91 v18588 v22303 v22866 v17145 v22415 v18758 v23096 v19158 v26241 v26331 v30683;v00920;v04801 \
    v05594 v07232 v07761"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16011/m942 v16172/m951 v16386/m961 v16657/m967 v16386/m97\
    5 v16657/m981 v18359/m738 v18809/m740 v16841/m741 v21735/m742 v18347/m1007 v22438/m744 v18347/\
    m1015 v22438/m746 v25728/m1021 v26395/m749;v04197/m913 v04683/m921 v05765/m717 v06928/m718;v16\
    012/m941 v16173/m950 v16393/m961 v16665/m967 v16387/m735 v16658/m736 v18363/m986 v18814/m989 v\
    16844/m995 v21738/m1000 v18362/m743 v22466/m744 v18351/m1015 v22442/m746 v25732/m1021 v26402/m\
    1025;v00918/m119;v03984/m910 v04576/m918 v05502/m931 v06672/m935;v16024/m944 v16439/m956 v1643\
    9/m964 v17753/m970 v16913/m978 v18469/m984 v22228/m987 v22811/m990 v16913/m996 v22228/m1004 v1\
    8469/m1008 v22811/m1011 v18987/m1016 v26107/m1019 v26107/m1023 v30633/m1026;v00963/m120;v04034\
    /m909 v04605/m919 v05558/m931 v06719/m936;v16030/m943 v16451/m955 v16451/m963 v17758/m969 v169\
    19/m978 v18485/m984 v22244/m987 v22820/m990 v16919/m996 v22244/m1004 v18485/m1008 v22820/m101\
    1 v18995/m1016 v26118/m1019 v26118/m1023 v30640/m1026;v04048/m910 v04618/m918 v05565/m931 v067\
    26/m935;v16031/m944 v16453/m956 v16454/m964 v17760/m970 v16920/m978 v18486/m984 v22245/m987 v2\
    2821/m990 v16922/m996 v22248/m1004 v18488/m1008 v22824/m1011 v18996/m1016 v26119/m1019 v26120/\
    m1023 v30641/m1026;v04142/m912 v04656/m920 v05703/m717 v06872/m718;v16048/m948 v16487/m959 v16\
    582/m966 v17826/m973 v16971/m980 v18560/m985 v22283/m988 v22853/m992 v17136/m998 v22398/m1005 \
    v18738/m1009 v23079/m1013 v19144/m1017 v26218/m1020 v26317/m1024 v30670/m1028;v04189/m711 v046\
    76/m925 v05757/m717 v06919/m937;v16058/m946 v16499/m957 v16601/m965 v17838/m972 v16988/m980 v1\
    8585/m985 v22299/m988 v22862/m992 v17144/m998 v22414/m1005 v18757/m1009 v23095/m1013 v19156/m1\
    017 v26239/m1020 v26330/m1024 v30680/m1028;v04166/m913 v04655/m926 v05709/m932 v06827/m937;v16\
    053/m949 v16493/m960 v16595/m966 v17833/m973 v16979/m980 v18569/m985 v22274/m988 v22845/m992 v\
    17143/m999 v22406/m1006 v18756/m1009 v23088/m1013 v19154/m1017 v26228/m1020 v26328/m1024 v3066\
    1/m1028;v04196/m913 v04682/m923 v05764/m717 v06926/m718;v16059/m949 v16500/m960 v16604/m966 v1\
    7840/m973 v16989/m980 v18586/m985 v22300/m988 v22863/m992 v17146/m999 v22417/m1006 v18760/m100\
    9 v23099/m1013 v19157/m1017 v26240/m1020 v26332/m1024 v30681/m1028;v16060/m948 v16501/m959 v16\
    603/m966 v17841/m973 v16991/m980 v18588/m985 v22303/m988 v22866/m992 v17145/m998 v22415/m1005 \
    v18758/m1009 v23096/m1013 v19158/m1017 v26241/m1020 v26331/m1024 v30683/m1028;v00920/m119;v048\
    01/m915 v05594/m929 v07232/m934 v07761/m939"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01693 v02419;v04208 v04693 v05808 v06992;v00392;v01139 v\
    02105;v03977 v05225 v05225 v07482;v00440;v01236 v02179;v04021 v05295 v05295 v07495;v01202 v022\
    37;v04009 v05274 v05281 v07489;v01518 v02343;v04264 v05893 v06437 v08941;v01655 v02386;v04306 \
    v05939 v06563 v09013;v01618 v02358;v04300 v05933 v06528 v08987;v01692 v02418;v04283 v05916 v06\
    605 v09040;v04290 v05923 v06598 v09047;v00394;v02005 v02749"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01693/m128 v02419/m161;v04208/m203 v04693/m216 v05808/m2\
    26 v06992/m235;v00392/m10;v01139/m125 v02105/m157;v03977/m779 v05225/m795 v05225/m802 v07482/m\
    809;v00440/m11;v01236/m125 v02179/m158;v04021/m779 v05295/m795 v05295/m802 v07495/m809;v01202/\
    m125 v02237/m157;v04009/m779 v05274/m795 v05281/m802 v07489/m809;v01518/m128 v02343/m161;v0426\
    4/m784 v05893/m799 v06437/m805 v08941/m812;v01655/m128 v02386/m163;v04306/m784 v05939/m799 v06\
    563/m805 v09013/m812;v01618/m129 v02358/m165;v04300/m784 v05933/m799 v06528/m805 v08987/m812;v\
    01692/m128 v02418/m161;v04283/m784 v05916/m799 v06605/m805 v09040/m812;v04290/m784 v05923/m79\
    9 v06598/m805 v09047/m812;v00394/m10;v02005/m132 v02749/m174"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows032From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows032From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16014 v16175 v16395 v16669 v16395 v16669 v18370 v1\
      8825 v16856 v21751 v18369 v22481 v18369 v22481 v25736 v26425;v00935;v03990 v04582 v0553\
      0 v06707;v16023 v16440 v16440 v17754 v16914 v18472 v22232 v22816 v16914 v22232 v18472 v2\
      2816 v18991 v26112 v26112 v30638;v00978;v04041 v04611 v05635 v06763;v16028 v16452 v1645\
      2 v17759 v16927 v18493 v22253 v22828 v16927 v22253 v18493 v22828 v19006 v26136 v26136 v3\
      0647;v04060 v04629 v05656 v06790;v16026 v16457 v16458 v17762 v16918 v18498 v22258 v2283\
      3 v16925 v22266 v18503 v22840 v19010 v26142 v26147 v30654;v04148 v04662 v05731 v06907;v1\
      6049 v16488 v16583 v17827 v16975 v18563 v22287 v22858 v17140 v22402 v18742 v23084 v1915\
      0 v26223 v26323 v30678;v04196 v04682 v05795 v06963;v16059 v16500 v16602 v17839 v17001 v1\
      8593 v22308 v22870 v17157 v22422 v18772 v23103 v19180 v26257 v26357 v30691;v04178 v0466\
      6 v05737 v06852;v16055 v16495 v16596 v17834 v16983 v18572 v22278 v22849 v17153 v22411 v1\
      8766 v23092 v19167 v26233 v26342 v30667;v04207 v04692 v05807 v06990;v16062 v16504 v1660\
      8 v17843 v17005 v18598 v22313 v22875 v17163 v22432 v18782 v23115 v19185 v26263 v26368 v3\
      0698;v16063 v16505 v16607 v17844 v17009 v18603 v22321 v22882 v17160 v22426 v18777 v2310\
      8 v19189 v26268 v26363 v30706;v00937;v04815 v05608 v07245 v07780"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16014/m723 v16175/m728 v16395/m731 v16669/m734 v16395/m\
    735 v16669/m736 v18370/m738 v18825/m740 v16856/m741 v21751/m742 v18369/m743 v22481/m744 v18369\
    /m745 v22481/m746 v25736/m747 v26425/m749;v00935/m42;v03990/m909 v04582/m917 v05530/m931 v0670\
    7/m935;v16023/m945 v16440/m955 v16440/m963 v17754/m969 v16914/m979 v18472/m984 v22232/m987 v22\
    816/m990 v16914/m997 v22232/m1004 v18472/m1008 v22816/m1011 v18991/m1016 v26112/m1019 v26112/m\
    1023 v30638/m1026;v00978/m120;v04041/m909 v04611/m919 v05635/m931 v06763/m936;v16028/m945 v164\
    52/m955 v16452/m963 v17759/m969 v16927/m979 v18493/m984 v22253/m987 v22828/m990 v16927/m997 v2\
    2253/m1004 v18493/m1008 v22828/m1011 v19006/m1016 v26136/m1019 v26136/m1023 v30647/m1026;v0406\
    0/m909 v04629/m917 v05656/m931 v06790/m935;v16026/m945 v16457/m955 v16458/m963 v17762/m969 v16\
    918/m979 v18498/m984 v22258/m987 v22833/m990 v16925/m997 v22266/m1004 v18503/m1008 v22840/m101\
    1 v19010/m1016 v26142/m1019 v26147/m1023 v30654/m1026;v04148/m711 v04662/m716 v05731/m717 v069\
    07/m718;v16049/m946 v16488/m957 v16583/m965 v17827/m972 v16975/m980 v18563/m985 v22287/m988 v2\
    2858/m992 v17140/m998 v22402/m1005 v18742/m1009 v23084/m1013 v19150/m1017 v26223/m1020 v26323/\
    m1024 v30678/m1028;v04196/m711 v04682/m922 v05795/m717 v06963/m937;v16059/m946 v16500/m957 v16\
    602/m965 v17839/m972 v17001/m980 v18593/m985 v22308/m988 v22870/m992 v17157/m998 v22422/m1005 \
    v18772/m1009 v23103/m1013 v19180/m1017 v26257/m1020 v26357/m1024 v30691/m1028;v04178/m911 v046\
    66/m925 v05737/m932 v06852/m937;v16055/m947 v16495/m958 v16596/m965 v17834/m972 v16983/m980 v1\
    8572/m985 v22278/m988 v22849/m992 v17153/m999 v22411/m1006 v18766/m1009 v23092/m1013 v19167/m1\
    017 v26233/m1020 v26342/m1024 v30667/m1028;v04207/m711 v04692/m716 v05807/m717 v06990/m718;v16\
    062/m946 v16504/m957 v16608/m965 v17843/m972 v17005/m980 v18598/m985 v22313/m988 v22875/m992 v\
    17163/m998 v22432/m1005 v18782/m1009 v23115/m1013 v19185/m1017 v26263/m1020 v26368/m1024 v3069\
    8/m1028;v16063/m946 v16505/m957 v16607/m965 v17844/m972 v17009/m980 v18603/m985 v22321/m988 v2\
    2882/m992 v17160/m998 v22426/m1005 v18777/m1009 v23108/m1013 v19189/m1017 v26268/m1020 v26363/\
    m1024 v30706/m1028;v00937/m119;v04815/m915 v05608/m929 v07245/m933 v07780/m938"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00026;v00176;v00764;v00051;v00199;v00801;v00214;v\
      00785;v00288;v01118;v00347;v01155;v00313;v01134;v00382;v01140;v01161;v00035;v00237"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00026/m0;v00176/m8;v00764/m122;v00051/m1;v00199/m8;v00\
    801/m122;v00214/m9;v00785/m122;v00288/m10;v01118/m124;v00347/m10;v01155/m124;v00313/m11;v01134\
    /m124;v00382/m10;v01140/m125;v01161/m125;v00035/m0;v00237/m12"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows032From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows040From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00764 v01842;v03799 v04756 v04756 v07134;v00199;v0080\
    1 v01858;v03810 v04775 v04775 v07154;v00785 v01878;v03805 v04763 v04769 v07141;v01118 v02042;v\
    03972 v05219 v06073 v08661;v01155 v02079;v03997 v05254 v06085 v08675;v01134 v02058;v03991 v052\
    47 v06079 v08668;v01140 v02100;v03978 v05226 v06098 v08689;v03985 v05240 v06092 v08696;v00178;\
    v01015 v02525"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00764/m122 v01842/m155;v03799/m777 v04756/m793 v04756\
    /m801 v07134/m808;v00199/m8;v00801/m122 v01858/m155;v03810/m777 v04775/m793 v04775/m801 v07154\
    /m808;v00785/m123 v01878/m156;v03805/m778 v04763/m794 v04769/m801 v07141/m808;v01118/m126 v020\
    42/m159;v03972/m780 v05219/m796 v06073/m803 v08661/m811;v01155/m126 v02079/m159;v03997/m780 v0\
    5254/m796 v06085/m803 v08675/m811;v01134/m126 v02058/m160;v03991/m780 v05247/m796 v06079/m803 \
    v08668/m811;v01140/m127 v02100/m159;v03978/m780 v05226/m796 v06098/m803 v08689/m811;v03985/m78\
    1 v05240/m796 v06092/m804 v08696/m811;v00178/m8;v01015/m130 v02525/m166"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15941 v16186 v16186 v16797 v16186 v16797 v24132 v245\
    25 v16186 v24132 v16797 v24525 v16797 v24525 v24525 v34692;v00801;v03810 v04775 v04775 v07154;\
    v15943 v16189 v16189 v16801 v16189 v16801 v24133 v24529 v16189 v24133 v16801 v24529 v16801 v24\
    529 v24529 v34694;v03805 v04763 v04763 v07108;v15942 v16187 v16188 v16798 v16187 v16792 v2413\
    4 v24518 v16188 v24134 v16799 v24526 v16798 v24518 v24526 v34687;v03972 v05219 v05219 v07502;v\
    15975 v16304 v16744 v18155 v16304 v17087 v24175 v24811 v16744 v24175 v19404 v26542 v18155 v248\
    11 v26542 v34878;v03997 v05254 v05254 v07527;v15979 v16309 v16749 v18161 v16309 v17092 v24177 \
    v24818 v16749 v24177 v19406 v26544 v18161 v24818 v26544 v34883;v03991 v05247 v05247 v07514;v15\
    978 v16308 v16748 v18160 v16308 v17090 v24176 v24815 v16748 v24176 v19405 v26543 v18160 v2481\
    5 v26543 v34880;v03978 v05226 v05226 v07484;v15976 v16305 v16746 v18157 v16305 v17081 v24178 v\
    24802 v16746 v24178 v19409 v26547 v18157 v24802 v26547 v34865;v15977 v16307 v16745 v18158 v163\
    07 v17089 v24179 v24813 v16745 v24179 v19407 v26545 v18158 v24813 v26545 v34872;v00758;v03900 \
    v05412 v05412 v07566"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15941/m1045 v16186/m1051 v16186/m1055 v16797/m1059 v\
    16186/m1061 v16797/m1065 v24132/m1067 v24525/m1072 v16186/m1074 v24132/m1079 v16797/m1083 v245\
    25/m1085 v16797/m1088 v24525/m1090 v24525/m1092 v34692/m1095;v00801/m122;v03810/m777 v04775/m8\
    01 v04775/m1037 v07154/m1041;v15943/m1045 v16189/m1051 v16189/m1055 v16801/m1059 v16189/m1061 \
    v16801/m1065 v24133/m1067 v24529/m1072 v16189/m1074 v24133/m1079 v16801/m1083 v24529/m1085 v16\
    801/m1088 v24529/m1090 v24529/m1092 v34694/m1095;v03805/m1030 v04763/m1033 v04763/m1038 v07108\
    /m1041;v15942/m1047 v16187/m1052 v16188/m1056 v16798/m1059 v16187/m1062 v16792/m1065 v24134/m1\
    069 v24518/m1072 v16188/m1075 v24134/m1080 v16799/m1083 v24526/m1086 v16798/m1088 v24518/m109\
    0 v24526/m1093 v34687/m1096;v03972/m1031 v05219/m1034 v05219/m1039 v07502/m1042;v15975/m1048 v\
    16304/m1053 v16744/m1057 v18155/m1060 v16304/m1063 v17087/m1066 v24175/m1070 v24811/m1073 v167\
    44/m1076 v24175/m1081 v19404/m1084 v26542/m1087 v18155/m1089 v24811/m1091 v26542/m1094 v34878/\
    m1097;v03997/m1031 v05254/m1034 v05254/m1039 v07527/m1042;v15979/m1048 v16309/m1053 v16749/m10\
    57 v18161/m1060 v16309/m1063 v17092/m1066 v24177/m1070 v24818/m1073 v16749/m1076 v24177/m1081 \
    v19406/m1084 v26544/m1087 v18161/m1089 v24818/m1091 v26544/m1094 v34883/m1097;v03991/m1031 v05\
    247/m1034 v05247/m1039 v07514/m1043;v15978/m1048 v16308/m1053 v16748/m1057 v18160/m1060 v16308\
    /m1063 v17090/m1066 v24176/m1070 v24815/m1073 v16748/m1076 v24176/m1081 v19405/m1084 v26543/m1\
    087 v18160/m1089 v24815/m1091 v26543/m1094 v34880/m1097;v03978/m1031 v05226/m1034 v05226/m103\
    9 v07484/m1042;v15976/m1048 v16305/m1053 v16746/m1057 v18157/m1060 v16305/m1063 v17081/m1066 v\
    24178/m1070 v24802/m1073 v16746/m1076 v24178/m1081 v19409/m1084 v26547/m1087 v18157/m1089 v248\
    02/m1091 v26547/m1094 v34865/m1097;v15977/m1050 v16307/m1054 v16745/m1058 v18158/m1060 v16307/\
    m1064 v17089/m1066 v24179/m1071 v24813/m1073 v16745/m1077 v24179/m1082 v19407/m1084 v26545/m10\
    87 v18158/m1089 v24813/m1091 v26545/m1094 v34872/m1097;v00758/m122;v03900/m1032 v05412/m1035 v\
    05412/m1040 v07566/m1044"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows040From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows040From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00016;v00234;v00875;v00265;v00859;v00347;v01155;v00\
    407;v01252;v00337;v01197;v00431;v01237;v01270;v00061;v00202"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00016/m1;v00234/m8;v00875/m122;v00265/m8;v00859/m12\
    2;v00347/m10;v01155/m124;v00407/m11;v01252/m124;v00337/m11;v01197/m124;v00431/m11;v01237/m125;\
    v01270/m124;v00061/m1;v00202/m12"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00875 v01911;v03833 v04839 v04839 v07214;v00859 v0\
    1931;v03828 v04808 v04827 v07188;v01155 v02079;v03997 v05254 v06085 v08675;v01252 v02158;v0406\
    7 v05394 v06141 v08766;v01197 v02074;v04061 v05380 v06116 v08724;v01237 v02174;v04022 v05296 v\
    06154 v08780;v04049 v05359 v06148 v08787;v00207;v01049 v02536"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00875/m122 v01911/m155;v03833/m777 v04839/m79\
      3 v04839/m801 v07214/m808;v00859/m123 v01931/m156;v03828/m778 v04808/m794 v04827/m801 v0\
      7188/m808;v01155/m126 v02079/m159;v03997/m780 v05254/m796 v06085/m803 v08675/m811;v01252\
      /m126 v02158/m160;v04067/m780 v05394/m796 v06141/m803 v08766/m811;v01197/m126 v02074/m16\
      0;v04061/m780 v05380/m796 v06116/m803 v08724/m811;v01237/m127 v02174/m160;v04022/m780 v0\
      5296/m796 v06154/m803 v08780/m811;v04049/m781 v05359/m796 v06148/m804 v08787/m811;v00207\
      /m8;v01049/m131 v02536/m167"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows040From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows040From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15947 v16200 v16200 v16814 v16200 v16814 v24136 v\
    24542 v16200 v24136 v16814 v24542 v16814 v24542 v24542 v34699;v03828 v04808 v04808 v07128;v159\
    46 v16194 v16198 v16807 v16194 v16796 v24137 v24524 v16198 v24137 v16810 v24535 v16807 v24524 \
    v24535 v34691;v03997 v05254 v05254 v07527;v15979 v16309 v16749 v18161 v16309 v17092 v24177 v24\
    818 v16749 v24177 v19406 v26544 v18161 v24818 v26544 v34883;v04067 v05394 v05394 v07563;v1599\
    0 v16330 v16770 v18194 v16330 v17110 v24190 v24853 v16770 v24190 v19417 v26561 v18194 v24853 v\
    26561 v34904;v04061 v05380 v05380 v07526;v15989 v16328 v16768 v18191 v16328 v17106 v24184 v248\
    44 v16768 v24184 v19412 v26553 v18191 v24844 v26553 v34895;v04022 v05296 v05296 v07496;v15983 \
    v16315 v16761 v18176 v16315 v17086 v24191 v24809 v16761 v24191 v19420 v26564 v18176 v24809 v26\
    564 v34870;v15987 v16325 v16756 v18182 v16325 v17103 v24192 v24833 v16756 v24192 v19418 v2656\
    2 v18182 v24833 v26562 v34877;v00795;v03913 v05445 v05445 v07590"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15947/m1045 v16200/m1051 v16200/m1055 v16814/m105\
    9 v16200/m1061 v16814/m1065 v24136/m1067 v24542/m1072 v16200/m1074 v24136/m1079 v16814/m1083 v\
    24542/m1085 v16814/m1088 v24542/m1090 v24542/m1092 v34699/m1095;v03828/m1030 v04808/m1033 v048\
    08/m1038 v07128/m1041;v15946/m1047 v16194/m1052 v16198/m1056 v16807/m1059 v16194/m1062 v16796/\
    m1065 v24137/m1069 v24524/m1072 v16198/m1075 v24137/m1080 v16810/m1083 v24535/m1086 v16807/m10\
    88 v24524/m1090 v24535/m1093 v34691/m1096;v03997/m1031 v05254/m1034 v05254/m1039 v07527/m1042;\
    v15979/m1048 v16309/m1053 v16749/m1057 v18161/m1060 v16309/m1063 v17092/m1066 v24177/m1070 v24\
    818/m1073 v16749/m1076 v24177/m1081 v19406/m1084 v26544/m1087 v18161/m1089 v24818/m1091 v26544\
    /m1094 v34883/m1097;v04067/m1031 v05394/m1034 v05394/m1039 v07563/m1043;v15990/m1048 v16330/m1\
    053 v16770/m1057 v18194/m1060 v16330/m1063 v17110/m1066 v24190/m1070 v24853/m1073 v16770/m107\
    6 v24190/m1081 v19417/m1084 v26561/m1087 v18194/m1089 v24853/m1091 v26561/m1094 v34904/m1097;v\
    04061/m1031 v05380/m1034 v05380/m1039 v07526/m1043;v15989/m1048 v16328/m1053 v16768/m1057 v181\
    91/m1060 v16328/m1063 v17106/m1066 v24184/m1070 v24844/m1073 v16768/m1076 v24184/m1081 v19412/\
    m1084 v26553/m1087 v18191/m1089 v24844/m1091 v26553/m1094 v34895/m1097;v04022/m1031 v05296/m10\
    34 v05296/m1039 v07496/m1043;v15983/m1048 v16315/m1053 v16761/m1057 v18176/m1060 v16315/m1063 \
    v17086/m1066 v24191/m1070 v24809/m1073 v16761/m1076 v24191/m1081 v19420/m1084 v26564/m1087 v18\
    176/m1089 v24809/m1091 v26564/m1094 v34870/m1097;v15987/m1050 v16325/m1054 v16756/m1058 v18182\
    /m1060 v16325/m1064 v17103/m1066 v24192/m1071 v24833/m1073 v16756/m1077 v24192/m1082 v19418/m1\
    084 v26562/m1087 v18182/m1089 v24833/m1091 v26562/m1094 v34877/m1097;v00795/m122;v03913/m1032 \
    v05445/m1035 v05445/m1040 v07590/m1044"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00838 v01985;v03822 v04794 v04801 v07115;v0\
      1161 v02121;v03985 v05233 v06092 v08682;v01270 v02195;v04049 v05331 v06148 v08773;v0123\
      1 v02137;v04042 v05324 v06123 v08731;v01203 v02232;v04010 v05275 v06180 v08815;v04035 v0\
      5317 v06173 v08822;v00208;v01036 v02536"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00838/m122 v01985/m155;v03822/m777 v04794/m\
      793 v04801/m801 v07115/m808;v01161/m127 v02121/m159;v03985/m780 v05233/m796 v06092/m803 \
      v08682/m811;v01270/m126 v02195/m159;v04049/m780 v05331/m796 v06148/m803 v08773/m811;v012\
      31/m126 v02137/m160;v04042/m780 v05324/m796 v06123/m803 v08731/m811;v01203/m127 v02232/m\
      159;v04010/m780 v05275/m796 v06180/m803 v08815/m811;v04035/m780 v05317/m796 v06173/m803 \
      v08822/m811;v00208/m9;v01036/m130 v02536/m171"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows040From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows040From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15945 v16192 v16193 v16793 v16193 v16793 v2414\
    0 v24517 v16197 v24141 v16804 v24520 v16804 v24520 v24531 v34688;v03985 v05233 v05240 v07509;v\
    15977 v16306 v16745 v18156 v16307 v17088 v24179 v24812 v16747 v24180 v19408 v26546 v18159 v248\
    14 v26548 v34879;v04049 v05331 v05359 v07558;v15987 v16320 v16756 v18169 v16325 v17099 v24192 \
    v24826 v16765 v24193 v19419 v26563 v18187 v24839 v26565 v34891;v04042 v05324 v05352 v07520;v15\
    986 v16319 v16755 v18168 v16324 v17096 v24186 v24823 v16764 v24187 v19414 v26555 v18186 v2483\
    6 v26557 v34886;v04010 v05275 v05282 v07491;v15981 v16312 v16753 v18165 v16313 v17082 v24197 v\
    24803 v16759 v24198 v19428 v26577 v18174 v24805 v26583 v34866;v15985 v16318 v16752 v18166 v163\
    23 v17095 v24202 v24821 v16754 v24203 v19423 v26570 v18180 v24829 v26572 v34873;v00778;v03907 \
    v05418 v05424 v07573"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15945/m1046 v16192/m1051 v16193/m1056 v167\
      93/m1059 v16193/m1062 v16793/m1065 v24140/m1068 v24517/m1072 v16197/m1074 v24141/m1078 v\
      16804/m1083 v24520/m1085 v16804/m1088 v24520/m1090 v24531/m1092 v34688/m1095;v03985/m103\
      1 v05233/m1034 v05240/m1039 v07509/m1042;v15977/m1048 v16306/m1053 v16745/m1057 v18156/m\
      1060 v16307/m1063 v17088/m1066 v24179/m1070 v24812/m1073 v16747/m1076 v24180/m1081 v1940\
      8/m1084 v26546/m1087 v18159/m1089 v24814/m1091 v26548/m1094 v34879/m1097;v04049/m1031 v0\
      5331/m1034 v05359/m1039 v07558/m1042;v15987/m1048 v16320/m1053 v16756/m1057 v18169/m106\
      0 v16325/m1063 v17099/m1066 v24192/m1070 v24826/m1073 v16765/m1076 v24193/m1081 v19419/m\
      1084 v26563/m1087 v18187/m1089 v24839/m1091 v26565/m1094 v34891/m1097;v04042/m1031 v0532\
      4/m1034 v05352/m1039 v07520/m1043;v15986/m1048 v16319/m1053 v16755/m1057 v18168/m1060 v1\
      6324/m1063 v17096/m1066 v24186/m1070 v24823/m1073 v16764/m1076 v24187/m1081 v19414/m108\
      4 v26555/m1087 v18186/m1089 v24836/m1091 v26557/m1094 v34886/m1097;v04010/m1031 v05275/m\
      1034 v05282/m1039 v07491/m1042;v15981/m1048 v16312/m1053 v16753/m1057 v18165/m1060 v1631\
      3/m1063 v17082/m1066 v24197/m1070 v24803/m1073 v16759/m1076 v24198/m1081 v19428/m1084 v2\
      6577/m1087 v18174/m1089 v24805/m1091 v26583/m1094 v34866/m1097;v15985/m1049 v16318/m105\
      4 v16752/m1057 v18166/m1060 v16323/m1063 v17095/m1066 v24202/m1070 v24821/m1073 v16754/m\
      1077 v24203/m1082 v19423/m1084 v26570/m1087 v18180/m1089 v24829/m1091 v26572/m1094 v3487\
      3/m1097;v00778/m122;v03907/m1032 v05418/m1036 v05424/m1040 v07573/m1044"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01456 v02286;v04258 v05887 v06408 v08913;v0149\
    3 v02318;v04270 v05899 v06429 v08933;v01476 v02301;v04264 v05893 v06422 v08926;v01513 v02338;v\
    04265 v05894 v06450 v08947;v04271 v05900 v06443 v08954;v00296;v01967 v02733"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01456/m128 v02286/m161;v04258/m782 v05887/m79\
    7 v06408/m805 v08913/m812;v01493/m128 v02318/m161;v04270/m782 v05899/m797 v06429/m805 v08933/m\
    812;v01476/m129 v02301/m164;v04264/m783 v05893/m798 v06422/m805 v08926/m812;v01513/m129 v02338\
    /m162;v04265/m785 v05894/m800 v06450/m805 v08947/m812;v04271/m784 v05900/m799 v06443/m805 v089\
    54/m812;v00296/m10;v01967/m132 v02733/m173"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows040From000

end
