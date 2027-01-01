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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P008
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P010
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P018

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock023.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows032From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00021;v00170;v01003;v00049;v00193;v01024;v00201;v01043;v0\
    1058;v00282;v01168;v00341;v01189;v00314;v01126;v00376;v01208;v01223;v01278;v01315;v01296;v0133\
    6"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00021/m0;v00170/m8;v01003/m3771;v00049/m1;v00193/m8;\
      v01024/m3771;v00201/m9;v01043/m3771;v01058/m3771;v00282/m10;v01168/m3773;v00341/m10;v011\
      89/m3773;v00314/m10;v01126/m3773;v00376/m10;v01208/m3773;v01223/m3773;v01278/m151;v01315\
      /m151;v01296/m152;v01336/m151"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00752 v01838;v04695 v05174 v07012 v08542;v00193;v00789 v\
    01854;v04714 v05181 v07032 v08548;v00769 v01872;v04702 v05090 v07018 v08560;v04721 v05153 v070\
    25 v08567;v01112 v02036;v04905 v05370 v08229 v08716;v01149 v02073;v04916 v05377 v08241 v08723;\
    v01128 v02057;v04911 v05244 v08236 v08667;v01127 v02094;v04910 v05286 v08248 v08737;v04922 v05\
    349 v08262 v08744;v04991 v06210 v07408 v09092;v05003 v06224 v07433 v09103;v04996 v06217 v0742\
    1 v09097;v04995 v06231 v07414 v09115"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00752/m122 v01838/m155;v04695/m3805 v05174/m3817 v07012/\
    m3829 v08542/m3842;v00193/m8;v00789/m122 v01854/m155;v04714/m3805 v05181/m3817 v07032/m3829 v0\
    8548/m3842;v00769/m123 v01872/m156;v04702/m3805 v05090/m3817 v07018/m3829 v08560/m3842;v04721/\
    m3805 v05153/m3817 v07025/m3829 v08567/m3842;v01112/m127 v02036/m159;v04905/m3810 v05370/m382\
    1 v08229/m3832 v08716/m3844;v01149/m126 v02073/m159;v04916/m3808 v05377/m3821 v08241/m3832 v08\
    723/m3844;v01128/m126 v02057/m159;v04911/m3808 v05244/m3821 v08236/m3832 v08667/m3844;v01127/m\
    127 v02094/m159;v04910/m3810 v05286/m3821 v08248/m3832 v08737/m3844;v04922/m3810 v05349/m3821 \
    v08262/m3832 v08744/m3844;v04991/m3815 v06210/m3825 v07408/m3837 v09092/m3848;v05003/m3814 v06\
    224/m3825 v07433/m3837 v09103/m3848;v04996/m3814 v06217/m3825 v07421/m3837 v09097/m3848;v04995\
    /m3815 v06231/m3825 v07414/m3837 v09115/m3848"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows032From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17918 v17939 v18073 v18145 v18073 v18145 v20010 v2\
      0030 v24462 v25958 v24696 v26497 v24696 v26497 v30397 v30865;v01024;v04714 v05181 v0703\
      2 v08548;v17919 v17940 v18074 v18146 v18074 v18146 v20011 v20031 v24466 v25959 v24699 v2\
      6498 v24699 v26498 v30398 v30866;v04707 v05188 v07019 v08561;v17920 v17933 v18075 v1814\
      7 v18058 v18130 v20002 v20022 v24463 v25962 v24698 v26505 v24697 v26501 v30400 v30869;v1\
      7921 v17937 v18076 v18148 v18069 v18141 v20008 v20028 v24465 v25961 v24691 v26503 v2470\
      0 v26502 v30399 v30868;v05069 v05824 v08230 v08717;v17929 v17957 v18457 v18547 v18109 v1\
      8190 v20061 v20100 v25620 v25991 v25838 v26728 v25747 v26552 v30425 v30900;v05083 v0583\
      7 v08242 v08724;v17930 v17958 v18458 v18548 v18110 v18191 v20062 v20101 v25622 v25992 v2\
      5840 v26729 v25748 v26553 v30426 v30901;v05076 v05831 v08237 v08668;v17925 v17946 v1845\
      3 v18543 v18087 v18160 v20038 v20077 v25621 v25983 v25839 v26719 v25739 v26543 v30418 v3\
      0892;v05104 v05860 v08249 v08738;v17931 v17952 v18459 v18549 v18094 v18175 v20044 v2008\
      3 v25625 v25995 v25846 v26736 v25752 v26556 v30428 v30904;v17932 v17955 v18460 v18550 v1\
      8105 v18186 v20051 v20090 v25627 v25994 v25842 v26734 v25753 v26557 v30427 v30903;v1805\
      5 v18431 v18829 v18877 v19017 v19505 v20806 v20931 v24627 v26070 v24786 v26607 v26061 v2\
      6983 v30492 v30983;v18057 v18433 v18831 v18879 v19019 v19507 v20808 v20933 v24633 v2607\
      1 v24789 v26608 v26063 v26985 v30493 v30984;v18056 v18432 v18830 v18878 v19018 v19506 v2\
      0807 v20932 v24630 v26062 v24760 v26598 v26062 v26984 v30486 v30976;v18060 v18437 v1883\
      5 v18880 v19020 v19509 v20809 v20935 v24629 v26076 v24788 v26615 v26067 v26988 v30496 v3\
      0988"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17918/m3988 v17939/m3996 v18073/m4004 v18145/m401\
      1 v18073/m4019 v18145/m4028 v20010/m4036 v20030/m4048 v24462/m4061 v25958/m4070 v24696/m\
      4077 v26497/m4086 v24696/m4093 v26497/m4101 v30397/m4110 v30865/m4124;v01024/m3771;v0471\
      4/m3960 v05181/m3965 v07032/m3971 v08548/m3978;v17919/m3988 v17940/m3996 v18074/m4004 v1\
      8146/m4011 v18074/m4019 v18146/m4028 v20011/m4036 v20031/m4048 v24466/m4061 v25959/m407\
      0 v24699/m4077 v26498/m4086 v24699/m4093 v26498/m4101 v30398/m4110 v30866/m4124;v04707/m\
      3960 v05188/m3965 v07019/m3972 v08561/m3979;v17920/m3989 v17933/m3997 v18075/m4004 v1814\
      7/m4011 v18058/m4019 v18130/m4028 v20002/m4037 v20022/m4049 v24463/m4061 v25962/m4071 v2\
      4698/m4077 v26505/m4086 v24697/m4093 v26501/m4101 v30400/m4111 v30869/m4125;v17921/m398\
      9 v17937/m3997 v18076/m4004 v18148/m4011 v18069/m4019 v18141/m4028 v20008/m4038 v20028/m\
      4050 v24465/m4060 v25961/m4071 v24691/m4077 v26503/m4086 v24700/m4093 v26502/m4101 v3039\
      9/m4112 v30868/m4126;v05069/m3961 v05824/m3966 v08230/m3973 v08717/m3980;v17929/m3990 v1\
      7957/m3998 v18457/m4005 v18547/m4012 v18109/m4020 v18190/m4029 v20061/m4039 v20100/m405\
      1 v25620/m4062 v25991/m4072 v25838/m4078 v26728/m4087 v25747/m4094 v26552/m4102 v30425/m\
      4113 v30900/m4127;v05083/m3961 v05837/m3966 v08242/m3973 v08724/m3980;v17930/m3990 v1795\
      8/m3998 v18458/m4005 v18548/m4012 v18110/m4020 v18191/m4029 v20062/m4039 v20101/m4051 v2\
      5622/m4062 v25992/m4072 v25840/m4078 v26729/m4087 v25748/m4094 v26553/m4102 v30426/m411\
      3 v30901/m4127;v05076/m3961 v05831/m3966 v08237/m3973 v08668/m3980;v17925/m3990 v17946/m\
      3998 v18453/m4005 v18543/m4012 v18087/m4020 v18160/m4029 v20038/m4039 v20077/m4051 v2562\
      1/m4062 v25983/m4072 v25839/m4079 v26719/m4087 v25739/m4094 v26543/m4102 v30418/m4113 v3\
      0892/m4127;v05104/m3961 v05860/m3966 v08249/m3973 v08738/m3980;v17931/m3990 v17952/m399\
      8 v18459/m4005 v18549/m4012 v18094/m4020 v18175/m4029 v20044/m4039 v20083/m4051 v25625/m\
      4062 v25995/m4072 v25846/m4078 v26736/m4087 v25752/m4094 v26556/m4102 v30428/m4113 v3090\
      4/m4127;v17932/m3990 v17955/m3998 v18460/m4005 v18550/m4012 v18105/m4020 v18186/m4029 v2\
      0051/m4040 v20090/m4052 v25627/m4062 v25994/m4072 v25842/m4078 v26734/m4087 v25753/m409\
      4 v26557/m4102 v30427/m4114 v30903/m4128;v18055/m3991 v18431/m3999 v18829/m4006 v18877/m\
      4013 v19017/m4021 v19505/m4030 v20806/m4041 v20931/m4053 v24627/m4063 v26070/m4073 v2478\
      6/m4080 v26607/m4088 v26061/m4095 v26983/m4103 v30492/m4115 v30983/m4129;v18057/m3991 v1\
      8433/m3999 v18831/m4006 v18879/m4013 v19019/m4021 v19507/m4030 v20808/m4041 v20933/m405\
      3 v24633/m4063 v26071/m4073 v24789/m4080 v26608/m4088 v26063/m4095 v26985/m4103 v30493/m\
      4115 v30984/m4129;v18056/m3991 v18432/m3999 v18830/m4006 v18878/m4013 v19018/m4021 v1950\
      6/m4030 v20807/m4041 v20932/m4053 v24630/m4063 v26062/m4073 v24760/m4080 v26598/m4088 v2\
      6062/m4095 v26984/m4104 v30486/m4115 v30976/m4129;v18060/m3991 v18437/m3999 v18835/m400\
      6 v18880/m4013 v19020/m4021 v19509/m4030 v20809/m4042 v20935/m4054 v24629/m4063 v26076/m\
      4073 v24788/m4080 v26615/m4088 v26067/m4095 v26988/m4103 v30496/m4116 v30988/m4130"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00014;v00228;v01079;v00259;v01058;v01098;v00341;v\
      01189;v00408;v01244;v00341;v01147;v00432;v01223;v01263;v01315;v01375;v01312;v01394"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00014/m1;v00228/m8;v01079/m3771;v00259/m8;v01058/\
      m3772;v01098/m3771;v00341/m10;v01189/m3773;v00408/m10;v01244/m3773;v00341/m11;v01147/m37\
      73;v00432/m10;v01223/m3774;v01263/m3773;v01315/m151;v01375/m152;v01312/m152;v01394/m151"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows040From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00863 v01907;v04740 v05195 v07092 v08574;v00843 v0192\
    5;v04721 v05097 v07065 v08586;v04747 v05160 v07085 v08593;v01149 v02073;v04916 v05377 v08241 v\
    08723;v01246 v02157;v04928 v05391 v08276 v08765;v01191 v02077;v04917 v05251 v08243 v08674;v012\
    24 v02173;v04922 v05293 v08281 v08779;v04933 v05356 v08288 v08786;v05003 v06224 v07433 v09103;\
    v05046 v06301 v07470 v09128;v05021 v06266 v07433 v09103;v05031 v06308 v07463 v09139"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00863/m122 v01907/m155;v04740/m3805 v05195/m3817 v070\
    92/m3829 v08574/m3842;v00843/m123 v01925/m156;v04721/m3806 v05097/m3817 v07065/m3829 v08586/m3\
    842;v04747/m3805 v05160/m3817 v07085/m3829 v08593/m3842;v01149/m126 v02073/m159;v04916/m3808 v\
    05377/m3821 v08241/m3832 v08723/m3844;v01246/m126 v02157/m159;v04928/m3808 v05391/m3821 v08276\
    /m3832 v08765/m3844;v01191/m126 v02077/m160;v04917/m3809 v05251/m3821 v08243/m3833 v08674/m384\
    4;v01224/m127 v02173/m159;v04922/m3811 v05293/m3821 v08281/m3832 v08779/m3844;v04933/m3809 v05\
    356/m3821 v08288/m3833 v08786/m3844;v05003/m3814 v06224/m3825 v07433/m3837 v09103/m3848;v05046\
    /m3814 v06301/m3825 v07470/m3837 v09128/m3848;v05021/m3814 v06266/m3825 v07433/m4138 v09103/m4\
    139;v05031/m3815 v06308/m3825 v07463/m3837 v09139/m3848"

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
    32 v24479 v25964 v24708 v26506 v24708 v26506 v30402 v30871;v04733 v05202 v07066 v08587;v17921 \
    v17934 v18078 v18150 v18059 v18131 v20003 v20023 v24472 v25967 v24706 v26513 v24703 v26509 v30\
    404 v30874;v17923 v17938 v18079 v18151 v18070 v18142 v20009 v20029 v24478 v25966 v24694 v2651\
    1 v24709 v26510 v30403 v30873;v05083 v05837 v08242 v08724;v17930 v17958 v18458 v18548 v18110 v\
    18191 v20062 v20101 v25622 v25992 v25840 v26729 v25748 v26553 v30426 v30901;v05146 v05867 v082\
    77 v08766;v17935 v17961 v18461 v18551 v18113 v18194 v20063 v20102 v25628 v25999 v25847 v26737 \
    v25755 v26561 v30432 v30908;v05118 v05838 v08244 v08675;v17926 v17947 v18454 v18544 v18088 v18\
    161 v20039 v20078 v25622 v25984 v25840 v26720 v25740 v26544 v30419 v30893;v05167 v05877 v0828\
    2 v08780;v17932 v17953 v18462 v18552 v18095 v18176 v20045 v20084 v25630 v26002 v25851 v26744 v\
    25759 v26564 v30434 v30911;v17936 v17956 v18463 v18553 v18106 v18187 v20052 v20091 v25631 v260\
    01 v25849 v26742 v25760 v26565 v30433 v30910;v18057 v18433 v18831 v18879 v19019 v19507 v20808 \
    v20933 v24633 v26071 v24789 v26608 v26063 v26985 v30493 v30984;v18068 v18446 v18837 v18882 v19\
    032 v19522 v20812 v20938 v24645 v26078 v24798 v26616 v26078 v26993 v30498 v30990;v18063 v1844\
    0 v18831 v18879 v19026 v19515 v20808 v20933 v24633 v26063 v24763 v26599 v26071 v26985 v30487 v\
    30977;v18071 v18450 v18839 v18883 v19033 v19524 v20813 v20940 v24643 v26083 v24796 v26623 v260\
    82 v26995 v30501 v30994"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17922/m3988 v17941/m3996 v18077/m4004 v18149/m4011 v\
    18077/m4019 v18149/m4028 v20012/m4036 v20032/m4048 v24479/m4061 v25964/m4070 v24708/m4077 v265\
    06/m4086 v24708/m4093 v26506/m4101 v30402/m4110 v30871/m4124;v04733/m3960 v05202/m3965 v07066/\
    m3972 v08587/m3979;v17921/m4142 v17934/m3997 v18078/m4004 v18150/m4011 v18059/m4019 v18131/m40\
    28 v20003/m4037 v20023/m4049 v24472/m4061 v25967/m4071 v24706/m4077 v26513/m4086 v24703/m4093 \
    v26509/m4101 v30404/m4111 v30874/m4125;v17923/m3989 v17938/m3997 v18079/m4004 v18151/m4011 v18\
    070/m4019 v18142/m4028 v20009/m4038 v20029/m4050 v24478/m4060 v25966/m4071 v24694/m4077 v26511\
    /m4086 v24709/m4093 v26510/m4101 v30403/m4112 v30873/m4126;v05083/m3961 v05837/m3966 v08242/m3\
    973 v08724/m3980;v17930/m3990 v17958/m3998 v18458/m4005 v18548/m4012 v18110/m4020 v18191/m402\
    9 v20062/m4039 v20101/m4051 v25622/m4062 v25992/m4072 v25840/m4078 v26729/m4087 v25748/m4094 v\
    26553/m4102 v30426/m4113 v30901/m4127;v05146/m3961 v05867/m3966 v08277/m3973 v08766/m3980;v179\
    35/m3990 v17961/m3998 v18461/m4005 v18551/m4012 v18113/m4020 v18194/m4029 v20063/m4039 v20102/\
    m4051 v25628/m4062 v25999/m4072 v25847/m4079 v26737/m4087 v25755/m4094 v26561/m4102 v30432/m41\
    13 v30908/m4127;v05118/m3961 v05838/m4132 v08244/m4135 v08675/m3980;v17926/m3990 v17947/m3998 \
    v18454/m4005 v18544/m4012 v18088/m4020 v18161/m4029 v20039/m4039 v20078/m4051 v25622/m4176 v25\
    984/m4072 v25840/m4079 v26720/m4087 v25740/m4094 v26544/m4102 v30419/m4113 v30893/m4127;v05167\
    /m3961 v05877/m3966 v08282/m3973 v08780/m3980;v17932/m4145 v17953/m3998 v18462/m4005 v18552/m4\
    012 v18095/m4020 v18176/m4029 v20045/m4039 v20084/m4051 v25630/m4062 v26002/m4072 v25851/m407\
    9 v26744/m4087 v25759/m4094 v26564/m4102 v30434/m4113 v30911/m4127;v17936/m3990 v17956/m3998 v\
    18463/m4005 v18553/m4012 v18106/m4020 v18187/m4029 v20052/m4040 v20091/m4052 v25631/m4176 v260\
    01/m4072 v25849/m4078 v26742/m4087 v25760/m4094 v26565/m4102 v30433/m4114 v30910/m4128;v18057/\
    m3991 v18433/m3999 v18831/m4006 v18879/m4013 v19019/m4021 v19507/m4030 v20808/m4041 v20933/m40\
    53 v24633/m4063 v26071/m4073 v24789/m4080 v26608/m4088 v26063/m4095 v26985/m4103 v30493/m4115 \
    v30984/m4129;v18068/m3991 v18446/m3999 v18837/m4006 v18882/m4013 v19032/m4021 v19522/m4030 v20\
    812/m4041 v20938/m4053 v24645/m4063 v26078/m4073 v24798/m4080 v26616/m4088 v26078/m4095 v26993\
    /m4104 v30498/m4115 v30990/m4129;v18063/m3991 v18440/m3999 v18831/m4154 v18879/m4158 v19026/m4\
    021 v19515/m4030 v20808/m4168 v20933/m4174 v24633/m4179 v26063/m4073 v24763/m4080 v26599/m408\
    8 v26071/m4095 v26985/m4104 v30487/m4115 v30977/m4129;v18071/m3991 v18450/m3999 v18839/m4006 v\
    18883/m4013 v19033/m4021 v19524/m4030 v20813/m4042 v20940/m4054 v24643/m4063 v26083/m4073 v247\
    96/m4080 v26623/m4088 v26082/m4095 v26995/m4103 v30501/m4116 v30994/m4130"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows040From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00826 v01981;v04707 v05104 v07045 v08634;v04733 v05\
    167 v07059 v08641;v01148 v02115;v04915 v05384 v08255 v08751;v01264 v02189;v04932 v05398 v0828\
    6 v08793;v01225 v02140;v04923 v05258 v08264 v08702;v01190 v02226;v04915 v05300 v08303 v08856;v\
    04932 v05363 v08322 v08877;v05002 v06252 v07415 v09116;v05052 v06329 v07464 v09140;v05032 v062\
    94 v07427 v09123;v05020 v06357 v07446 v09171"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00826/m122 v01981/m155;v04707/m3806 v05104/m3817 v0\
    7045/m3829 v08634/m3842;v04733/m3806 v05167/m3817 v07059/m3828 v08641/m3841;v01148/m127 v02115\
    /m159;v04915/m3810 v05384/m3821 v08255/m3832 v08751/m3844;v01264/m127 v02189/m159;v04932/m381\
    0 v05398/m3821 v08286/m3832 v08793/m3844;v01225/m126 v02140/m160;v04923/m3809 v05258/m3821 v08\
    264/m3833 v08702/m3844;v01190/m127 v02226/m159;v04915/m3811 v05300/m3821 v08303/m3832 v08856/m\
    3844;v04932/m3811 v05363/m3821 v08322/m3832 v08877/m3844;v05002/m3815 v06252/m3825 v07415/m383\
    6 v09116/m3847;v05052/m3815 v06329/m3825 v07464/m3836 v09140/m3847;v05032/m3814 v06294/m3825 v\
    07427/m3838 v09123/m3849;v05020/m3815 v06357/m3825 v07446/m3837 v09171/m3848"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17920 v17931 v18060 v18132 v18060 v18132 v20000 v2\
    0020 v24468 v25979 v24702 v26531 v24702 v26531 v30414 v30888;v17921 v17932 v18061 v18133 v1807\
    1 v18143 v20001 v20021 v24470 v25976 v24692 v26529 v24707 v26535 v30411 v30885;v05090 v05843 v\
    08256 v08752;v17933 v17959 v18435 v18525 v18111 v18192 v20055 v20094 v25626 v25997 v25844 v267\
    32 v25754 v26560 v30430 v30906;v05153 v05853 v08287 v08794;v17937 v17960 v18436 v18526 v18114 \
    v18195 v20056 v20095 v25631 v26004 v25849 v26740 v25761 v26568 v30436 v30913;v05125 v05848 v08\
    265 v08703;v17927 v17948 v18434 v18524 v18089 v18162 v20036 v20075 v25627 v25989 v25842 v2672\
    3 v25746 v26551 v30423 v30898;v05188 v05860 v08304 v08857;v17933 v17952 v18437 v18527 v18096 v\
    18177 v20042 v20081 v25638 v26019 v25860 v26762 v25779 v26586 v30447 v30930;v17937 v17955 v184\
    38 v18528 v18107 v18188 v20048 v20087 v25640 v26015 v25858 v26760 v25781 v26590 v30443 v30926;\
    v18058 v18435 v18832 v18868 v19023 v19512 v20809 v20935 v24628 v26074 v24787 v26611 v26069 v26\
    992 v30496 v30988;v18069 v18448 v18834 v18870 v19036 v19527 v20813 v20940 v24639 v26081 v2479\
    3 v26619 v26084 v26997 v30501 v30994;v18064 v18442 v18833 v18869 v19030 v19520 v20810 v20936 v\
    24631 v26066 v24761 v26602 v26077 v26991 v30490 v30981;v18075 v18459 v18835 v18871 v19041 v195\
    38 v20818 v20948 v24636 v26098 v24792 v26641 v26102 v27009 v30516 v31014"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17920/m4144 v17931/m3996 v18060/m4004 v18132/m401\
    1 v18060/m4019 v18132/m4028 v20000/m4036 v20020/m4048 v24468/m4061 v25979/m4070 v24702/m4077 v\
    26531/m4086 v24702/m4093 v26531/m4101 v30414/m4110 v30888/m4124;v17921/m4143 v17932/m3996 v180\
    61/m4004 v18133/m4011 v18071/m4019 v18143/m4028 v20001/m4164 v20021/m4170 v24470/m4060 v25976/\
    m4071 v24692/m4077 v26529/m4086 v24707/m4093 v26535/m4101 v30411/m4112 v30885/m4126;v05090/m39\
    61 v05843/m3966 v08256/m3973 v08752/m3980;v17933/m3990 v17959/m3998 v18435/m4005 v18525/m4012 \
    v18111/m4020 v18192/m4029 v20055/m4039 v20094/m4051 v25626/m4062 v25997/m4072 v25844/m4078 v26\
    732/m4087 v25754/m4094 v26560/m4102 v30430/m4113 v30906/m4127;v05153/m3961 v05853/m4133 v08287\
    /m3973 v08794/m3980;v17937/m3990 v17960/m4149 v18436/m4005 v18526/m4012 v18114/m4020 v18195/m4\
    029 v20056/m4039 v20095/m4051 v25631/m4062 v26004/m4072 v25849/m4079 v26740/m4087 v25761/m409\
    4 v26568/m4102 v30436/m4113 v30913/m4127;v05125/m3961 v05848/m4133 v08265/m4135 v08703/m3980;v\
    17927/m3990 v17948/m3998 v18434/m4005 v18524/m4012 v18089/m4020 v18162/m4029 v20036/m4039 v200\
    75/m4051 v25627/m4176 v25989/m4072 v25842/m4079 v26723/m4087 v25746/m4094 v26551/m4102 v30423/\
    m4113 v30898/m4127;v05188/m3961 v05860/m4133 v08304/m3973 v08857/m3980;v17933/m4145 v17952/m41\
    49 v18437/m4005 v18527/m4012 v18096/m4020 v18177/m4029 v20042/m4039 v20081/m4051 v25638/m4062 \
    v26019/m4072 v25860/m4079 v26762/m4087 v25779/m4094 v26586/m4102 v30447/m4113 v30930/m4127;v17\
    937/m4145 v17955/m4149 v18438/m4005 v18528/m4012 v18107/m4020 v18188/m4029 v20048/m4040 v20087\
    /m4052 v25640/m4062 v26015/m4072 v25858/m4079 v26760/m4087 v25781/m4094 v26590/m4102 v30443/m4\
    114 v30926/m4128;v18058/m3991 v18435/m3999 v18832/m4006 v18868/m4013 v19023/m4021 v19512/m403\
    0 v20809/m4041 v20935/m4053 v24628/m4063 v26074/m4073 v24787/m4080 v26611/m4088 v26069/m4095 v\
    26992/m4103 v30496/m4115 v30988/m4129;v18069/m3991 v18448/m3999 v18834/m4155 v18870/m4013 v190\
    36/m4021 v19527/m4030 v20813/m4041 v20940/m4053 v24639/m4063 v26081/m4073 v24793/m4080 v26619/\
    m4088 v26084/m4095 v26997/m4104 v30501/m4115 v30994/m4129;v18064/m3991 v18442/m3999 v18833/m41\
    54 v18869/m4013 v19030/m4021 v19520/m4030 v20810/m4168 v20936/m4174 v24631/m4179 v26066/m4073 \
    v24761/m4080 v26602/m4088 v26077/m4095 v26991/m4104 v30490/m4115 v30981/m4129;v18075/m3991 v18\
    459/m3999 v18835/m4155 v18871/m4013 v19041/m4021 v19538/m4030 v20818/m4041 v20948/m4053 v24636\
    /m4063 v26098/m4073 v24792/m4080 v26641/m4088 v26102/m4095 v27009/m4103 v30516/m4115 v31014/m4\
    129"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows040From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17923 v17936 v18072 v18144 v18072 v18144 v20\
      007 v20027 v24477 v25975 v24695 v26533 v24695 v26533 v30410 v30884;v05097 v05853 v08270 \
      v08759;v17934 v17960 v18448 v18538 v18112 v18193 v20059 v20098 v25624 v25996 v25845 v267\
      33 v25750 v26558 v30429 v30905;v05160 v05872 v08294 v08801;v17938 v17962 v18449 v18539 v\
      18115 v18196 v20060 v20099 v25629 v26003 v25850 v26741 v25757 v26566 v30435 v30912;v0513\
      2 v05854 v08272 v08710;v17928 v17949 v18447 v18537 v18090 v18163 v20037 v20076 v25623 v2\
      5988 v25843 v26724 v25742 v26549 v30422 v30897;v05202 v05877 v08311 v08864;v17934 v1795\
      3 v18450 v18540 v18097 v18178 v20043 v20082 v25634 v26018 v25863 v26766 v25770 v26584 v3\
      0446 v30929;v17938 v17956 v18451 v18541 v18108 v18189 v20050 v20089 v25635 v26014 v2585\
      9 v26764 v25771 v26588 v30442 v30925;v18059 v18436 v18834 v18874 v19024 v19513 v20811 v2\
      0937 v24634 v26073 v24790 v26612 v26065 v26990 v30495 v30987;v18070 v18449 v18838 v1887\
      5 v19037 v19528 v20814 v20941 v24646 v26080 v24799 v26620 v26080 v26996 v30500 v30993;v1\
      8065 v18443 v18834 v18874 v19031 v19521 v20811 v20937 v24634 v26065 v24764 v26603 v2607\
      3 v26990 v30489 v30980;v18078 v18462 v18839 v18876 v19042 v19539 v20820 v20950 v24644 v2\
      6094 v24797 v26645 v26093 v27007 v30513 v31011"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17923/m4144 v17936/m3996 v18072/m4004 v18144/m401\
    1 v18072/m4019 v18144/m4028 v20007/m4036 v20027/m4048 v24477/m4061 v25975/m4070 v24695/m4077 v\
    26533/m4086 v24695/m4093 v26533/m4101 v30410/m4110 v30884/m4124;v05097/m3961 v05853/m3966 v082\
    70/m3973 v08759/m3980;v17934/m3990 v17960/m3998 v18448/m4005 v18538/m4012 v18112/m4020 v18193/\
    m4029 v20059/m4039 v20098/m4051 v25624/m4062 v25996/m4072 v25845/m4078 v26733/m4087 v25750/m40\
    94 v26558/m4102 v30429/m4113 v30905/m4127;v05160/m3961 v05872/m3966 v08294/m3973 v08801/m3980;\
    v17938/m3990 v17962/m3998 v18449/m4005 v18539/m4012 v18115/m4020 v18196/m4029 v20060/m4039 v20\
    099/m4051 v25629/m4176 v26003/m4072 v25850/m4079 v26741/m4087 v25757/m4094 v26566/m4102 v30435\
    /m4113 v30912/m4127;v05132/m3961 v05854/m4132 v08272/m4135 v08710/m3980;v17928/m3990 v17949/m3\
    998 v18447/m4005 v18537/m4012 v18090/m4020 v18163/m4029 v20037/m4039 v20076/m4051 v25623/m417\
    6 v25988/m4072 v25843/m4079 v26724/m4087 v25742/m4094 v26549/m4102 v30422/m4113 v30897/m4127;v\
    05202/m3961 v05877/m4133 v08311/m3973 v08864/m3980;v17934/m4145 v17953/m4149 v18450/m4005 v185\
    40/m4012 v18097/m4020 v18178/m4029 v20043/m4039 v20082/m4051 v25634/m4176 v26018/m4072 v25863/\
    m4079 v26766/m4087 v25770/m4094 v26584/m4102 v30446/m4113 v30929/m4127;v17938/m4145 v17956/m41\
    49 v18451/m4005 v18541/m4012 v18108/m4020 v18189/m4029 v20050/m4040 v20089/m4052 v25635/m4176 \
    v26014/m4072 v25859/m4078 v26764/m4087 v25771/m4094 v26588/m4102 v30442/m4114 v30925/m4128;v18\
    059/m3991 v18436/m3999 v18834/m4006 v18874/m4013 v19024/m4021 v19513/m4030 v20811/m4041 v20937\
    /m4053 v24634/m4063 v26073/m4073 v24790/m4080 v26612/m4088 v26065/m4095 v26990/m4103 v30495/m4\
    115 v30987/m4129;v18070/m3991 v18449/m3999 v18838/m4006 v18875/m4013 v19037/m4021 v19528/m403\
    0 v20814/m4041 v20941/m4053 v24646/m4063 v26080/m4073 v24799/m4080 v26620/m4088 v26080/m4095 v\
    26996/m4104 v30500/m4115 v30993/m4129;v18065/m3991 v18443/m3999 v18834/m4154 v18874/m4158 v190\
    31/m4021 v19521/m4030 v20811/m4168 v20937/m4174 v24634/m4179 v26065/m4073 v24764/m4080 v26603/\
    m4088 v26073/m4095 v26990/m4104 v30489/m4115 v30980/m4129;v18078/m3991 v18462/m3999 v18839/m41\
    55 v18876/m4013 v19042/m4021 v19539/m4030 v20820/m4042 v20950/m4054 v24644/m4063 v26094/m4073 \
    v24797/m4080 v26645/m4088 v26093/m4095 v27007/m4103 v30513/m4115 v31011/m4129"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01452 v02282;v05265 v05908 v08396 v08974;v01489 \
    v02314;v05279 v05921 v08402 v08980;v01470 v02300;v05223 v05891 v08354 v08925;v01507 v02332;v05\
    286 v05927 v08408 v08992;v05293 v05937 v08415 v08999;v05492 v06658 v08340 v09222;v05513 v0667\
    8 v08360 v09235;v05499 v06671 v08347 v09228;v05520 v06685 v08374 v09263"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01452/m128 v02282/m161;v05265/m3813 v05908/m382\
    2 v08396/m3835 v08974/m3846;v01489/m128 v02314/m161;v05279/m3813 v05921/m3822 v08402/m3835 v08\
    980/m3846;v01470/m129 v02300/m162;v05223/m3813 v05891/m3822 v08354/m3835 v08925/m3846;v01507/m\
    129 v02332/m162;v05286/m3813 v05927/m3822 v08408/m3835 v08992/m3846;v05293/m3813 v05937/m3822 \
    v08415/m3835 v08999/m3846;v05492/m3816 v06658/m3826 v08340/m3839 v09222/m3850;v05513/m3816 v06\
    678/m3826 v08360/m3839 v09235/m3850;v05499/m3816 v06671/m3826 v08347/m3839 v09228/m3850;v05520\
    /m3816 v06685/m3826 v08374/m3839 v09263/m3850"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows040From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17950 v18380 v18502 v18602 v18502 v18602 v2038\
    2 v20411 v25677 v26037 v25884 v26794 v25884 v26794 v30465 v30949;v05279 v05921 v08402 v08980;v\
    17951 v18381 v18503 v18603 v18503 v18603 v20383 v20412 v25678 v26038 v25885 v26795 v25885 v267\
    95 v30466 v30950;v05272 v05915 v08355 v08926;v17944 v18376 v18498 v18598 v18472 v18563 v20368 \
    v20397 v25670 v26029 v25876 v26785 v25867 v26775 v30458 v30941;v05300 v05944 v08409 v08993;v17\
    952 v18382 v18504 v18604 v18480 v18580 v20374 v20403 v25679 v26041 v25891 v26802 v25887 v2679\
    8 v30468 v30953;v17953 v18383 v18505 v18605 v18493 v18593 v20380 v20409 v25680 v26040 v25889 v\
    26800 v25888 v26799 v30467 v30952;v18091 v18476 v18846 v18911 v19107 v19615 v20830 v20961 v256\
    47 v26125 v25802 v26673 v26282 v27073 v30540 v31040;v18093 v18478 v18848 v18913 v19109 v19617 \
    v20832 v20963 v25649 v26126 v25803 v26674 v26285 v27074 v30541 v31041;v18092 v18477 v18847 v18\
    912 v19108 v19616 v20831 v20962 v25642 v26117 v25785 v26664 v26284 v27064 v30531 v31030;v1809\
    6 v18482 v18852 v18914 v19110 v19619 v20836 v20968 v25653 v26131 v25809 v26681 v26289 v27078 v\
    30547 v31048"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17950/m4146 v18380/m4150 v18502/m4153 v186\
      02/m4157 v18502/m4160 v18602/m4162 v20382/m4165 v20411/m4171 v25677/m4177 v26037/m4181 v\
      25884/m4184 v26794/m4186 v25884/m4188 v26794/m4190 v30465/m4192 v30949/m4196;v05279/m413\
      1 v05921/m4134 v08402/m4136 v08980/m4140;v17951/m4146 v18381/m4150 v18503/m4153 v18603/m\
      4157 v18503/m4160 v18603/m4162 v20383/m4165 v20412/m4171 v25678/m4177 v26038/m4181 v2588\
      5/m4184 v26795/m4186 v25885/m4188 v26795/m4190 v30466/m4192 v30950/m4196;v05272/m4131 v0\
      5915/m4134 v08355/m4137 v08926/m4141;v17944/m4147 v18376/m4151 v18498/m4153 v18598/m415\
      7 v18472/m4160 v18563/m4162 v20368/m4166 v20397/m4172 v25670/m4178 v26029/m4182 v25876/m\
      4184 v26785/m4186 v25867/m4188 v26775/m4190 v30458/m4193 v30941/m4197;v05300/m4131 v0594\
      4/m4134 v08409/m4137 v08993/m4141;v17952/m4147 v18382/m4151 v18504/m4153 v18604/m4157 v1\
      8480/m4160 v18580/m4162 v20374/m4166 v20403/m4172 v25679/m4178 v26041/m4182 v25891/m418\
      4 v26802/m4186 v25887/m4188 v26798/m4190 v30468/m4193 v30953/m4197;v17953/m4147 v18383/m\
      4151 v18505/m4153 v18605/m4157 v18493/m4160 v18593/m4162 v20380/m4167 v20409/m4173 v2568\
      0/m4178 v26040/m4182 v25889/m4184 v26800/m4186 v25888/m4188 v26799/m4190 v30467/m4194 v3\
      0952/m4198;v18091/m4148 v18476/m4152 v18846/m4156 v18911/m4159 v19107/m4161 v19615/m416\
      3 v20830/m4169 v20961/m4175 v25647/m4180 v26125/m4183 v25802/m4185 v26673/m4187 v26282/m\
      4189 v27073/m4191 v30540/m4195 v31040/m4199;v18093/m4148 v18478/m4152 v18848/m4156 v1891\
      3/m4159 v19109/m4161 v19617/m4163 v20832/m4169 v20963/m4175 v25649/m4180 v26126/m4183 v2\
      5803/m4185 v26674/m4187 v26285/m4189 v27074/m4191 v30541/m4195 v31041/m4199;v18092/m414\
      8 v18477/m4152 v18847/m4156 v18912/m4159 v19108/m4161 v19616/m4163 v20831/m4169 v20962/m\
      4175 v25642/m4180 v26117/m4183 v25785/m4185 v26664/m4187 v26284/m4189 v27064/m4191 v3053\
      1/m4195 v31030/m4199;v18096/m4148 v18482/m4152 v18852/m4156 v18914/m4159 v19110/m4161 v1\
      9619/m4163 v20836/m4169 v20968/m4175 v25653/m4180 v26131/m4183 v25809/m4185 v26681/m418\
      7 v26289/m4189 v27078/m4191 v30547/m4195 v31048/m4199"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01626 v02367;v05342 v05951 v08422 v09006;v0156\
    5 v02317;v05237 v05898 v08361 v08932;v01644 v02380;v05349 v05937 v08428 v09018;v05356 v05956 v\
    08435 v09025;v05513 v06678 v08360 v09235;v05618 v06744 v08421 v09276;v05555 v06719 v08360 v092\
    35;v05625 v06750 v08434 v09296"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01626/m128 v02367/m161;v05342/m3813 v05951/m38\
    22 v08422/m3835 v09006/m3846;v01565/m129 v02317/m164;v05237/m3813 v05898/m3822 v08361/m3835 v0\
    8932/m3846;v01644/m129 v02380/m162;v05349/m3813 v05937/m3824 v08428/m3835 v09018/m3846;v05356/\
    m3813 v05956/m3822 v08435/m3835 v09025/m3846;v05513/m3816 v06678/m3826 v08360/m3839 v09235/m38\
    50;v05618/m3816 v06744/m3826 v08421/m3839 v09276/m3850;v05555/m3816 v06719/m3826 v08360/m3840 \
    v09235/m3851;v05625/m3816 v06750/m3826 v08434/m3839 v09296/m3850"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock023.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows048From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17954 v18384 v18506 v18606 v18506 v18606 v203\
    84 v20413 v25682 v26043 v25892 v26803 v25892 v26803 v30470 v30955;v05314 v05922 v08362 v08933;\
    v17945 v18377 v18499 v18599 v18473 v18564 v20369 v20398 v25671 v26030 v25877 v26786 v25868 v26\
    776 v30459 v30942;v05363 v05961 v08429 v09019;v17955 v18383 v18507 v18607 v18481 v18581 v2037\
    5 v20404 v25683 v26046 v25898 v26810 v25894 v26806 v30472 v30958;v17956 v18385 v18508 v18608 v\
    18494 v18594 v20381 v20410 v25684 v26045 v25896 v26808 v25895 v26807 v30471 v30957;v18093 v184\
    78 v18848 v18913 v19109 v19617 v20832 v20963 v25649 v26126 v25803 v26674 v26285 v27074 v30541 \
    v31041;v18104 v18491 v18854 v18916 v19122 v19632 v20839 v20971 v25655 v26133 v25810 v26682 v26\
    298 v27082 v30549 v31050;v18099 v18485 v18848 v18913 v19116 v19625 v20832 v20963 v25643 v2611\
    8 v25786 v26665 v26293 v27065 v30532 v31031;v18107 v18495 v18856 v18917 v19123 v19634 v20842 v\
    20975 v25658 v26138 v25816 v26689 v26300 v27086 v30555 v31057"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17954/m4146 v18384/m4150 v18506/m4153 v18606/\
    m4157 v18506/m4160 v18606/m4162 v20384/m4165 v20413/m4171 v25682/m4177 v26043/m4181 v25892/m41\
    84 v26803/m4186 v25892/m4188 v26803/m4190 v30470/m4192 v30955/m4196;v05314/m4131 v05922/m4200 \
    v08362/m4137 v08933/m4141;v17945/m4147 v18377/m4151 v18499/m4153 v18599/m4157 v18473/m4160 v18\
    564/m4162 v20369/m4166 v20398/m4172 v25671/m4178 v26030/m4182 v25877/m4184 v26786/m4186 v25868\
    /m4188 v26776/m4190 v30459/m4193 v30942/m4197;v05363/m4131 v05961/m4134 v08429/m4137 v09019/m4\
    141;v17955/m4147 v18383/m4203 v18507/m4153 v18607/m4157 v18481/m4160 v18581/m4162 v20375/m416\
    6 v20404/m4172 v25683/m4178 v26046/m4182 v25898/m4184 v26810/m4186 v25894/m4188 v26806/m4190 v\
    30472/m4193 v30958/m4197;v17956/m4147 v18385/m4151 v18508/m4153 v18608/m4157 v18494/m4160 v185\
    94/m4162 v20381/m4167 v20410/m4173 v25684/m4178 v26045/m4182 v25896/m4184 v26808/m4186 v25895/\
    m4188 v26807/m4190 v30471/m4194 v30957/m4198;v18093/m4148 v18478/m4152 v18848/m4156 v18913/m41\
    59 v19109/m4161 v19617/m4163 v20832/m4169 v20963/m4175 v25649/m4180 v26126/m4183 v25803/m4185 \
    v26674/m4187 v26285/m4189 v27074/m4191 v30541/m4195 v31041/m4199;v18104/m4148 v18491/m4152 v18\
    854/m4156 v18916/m4159 v19122/m4161 v19632/m4163 v20839/m4169 v20971/m4175 v25655/m4229 v26133\
    /m4183 v25810/m4185 v26682/m4187 v26298/m4236 v27082/m4191 v30549/m4195 v31050/m4199;v18099/m4\
    148 v18485/m4152 v18848/m4208 v18913/m4212 v19116/m4161 v19625/m4163 v20832/m4218 v20963/m422\
    4 v25643/m4229 v26118/m4183 v25786/m4185 v26665/m4187 v26293/m4236 v27065/m4191 v30532/m4195 v\
    31031/m4199;v18107/m4148 v18495/m4152 v18856/m4156 v18917/m4159 v19123/m4161 v19634/m4163 v208\
    42/m4169 v20975/m4175 v25658/m4180 v26138/m4183 v25816/m4185 v26689/m4187 v26300/m4236 v27086/\
    m4191 v30555/m4195 v31057/m4199"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01547 v02302;v05230 v05892 v08348 v0891\
      9;v01607 v02354;v05321 v05932 v08383 v08961;v05328 v05938 v08390 v08968;v05506 v06665 v0\
      8353 v09189;v05590 v06679 v08401 v09195;v05548 v06672 v08353 v09189;v05597 v06693 v0841\
      4 v09215"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01547/m128 v02302/m165;v05230/m3813 v05892/m\
    3823 v08348/m3835 v08919/m3846;v01607/m128 v02354/m163;v05321/m3813 v05932/m3824 v08383/m3834 \
    v08961/m3845;v05328/m3813 v05938/m3823 v08390/m3834 v08968/m3845;v05506/m3816 v06665/m3826 v08\
    353/m3839 v09189/m3850;v05590/m3816 v06679/m3827 v08401/m3839 v09195/m3850;v05548/m3816 v06672\
    /m3827 v08353/m3840 v09189/m3851;v05597/m3816 v06693/m3827 v08414/m3839 v09215/m3850"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows048From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17943 v18375 v18471 v18562 v18471 v18562 v2\
    0365 v20394 v25669 v26028 v25866 v26774 v25866 v26774 v30457 v30940;v05258 v05903 v08382 v0896\
    0;v17948 v18378 v18474 v18565 v18479 v18579 v20366 v20395 v25676 v26035 v25874 v26783 v25879 v\
    26789 v30463 v30947;v17949 v18379 v18475 v18566 v18492 v18592 v20367 v20396 v25674 v26034 v258\
    72 v26781 v25880 v26790 v30462 v30946;v18084 v18468 v18843 v18890 v19099 v19606 v20824 v20954 \
    v25648 v26108 v25794 v26654 v26283 v27054 v30521 v31019;v18086 v18470 v18844 v18891 v19101 v19\
    608 v20825 v20955 v25649 v26109 v25795 v26655 v26285 v27055 v30522 v31020;v18085 v18469 v1884\
    3 v18890 v19100 v19607 v20824 v20954 v25642 v26107 v25784 v26653 v26284 v27053 v30520 v31018;v\
    18089 v18474 v18845 v18892 v19102 v19610 v20828 v20959 v25654 v26114 v25801 v26662 v26287 v270\
    59 v30528 v31027"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17943/m4146 v18375/m4150 v18471/m4153 v1856\
    2/m4157 v18471/m4160 v18562/m4162 v20365/m4165 v20394/m4171 v25669/m4177 v26028/m4181 v25866/m\
    4184 v26774/m4186 v25866/m4188 v26774/m4190 v30457/m4192 v30940/m4196;v05258/m4131 v05903/m413\
    4 v08382/m4136 v08960/m4140;v17948/m4146 v18378/m4150 v18474/m4153 v18565/m4157 v18479/m4160 v\
    18579/m4162 v20366/m4165 v20395/m4171 v25676/m4177 v26035/m4181 v25874/m4184 v26783/m4186 v258\
    79/m4188 v26789/m4190 v30463/m4192 v30947/m4196;v17949/m4146 v18379/m4150 v18475/m4153 v18566/\
    m4157 v18492/m4160 v18592/m4162 v20367/m4217 v20396/m4223 v25674/m4177 v26034/m4181 v25872/m41\
    84 v26781/m4186 v25880/m4188 v26790/m4190 v30462/m4239 v30946/m4243;v18084/m4148 v18468/m4152 \
    v18843/m4156 v18890/m4159 v19099/m4161 v19606/m4163 v20824/m4169 v20954/m4175 v25648/m4229 v26\
    108/m4183 v25794/m4185 v26654/m4187 v26283/m4236 v27054/m4191 v30521/m4195 v31019/m4199;v18086\
    /m4148 v18470/m4152 v18844/m4156 v18891/m4159 v19101/m4161 v19608/m4163 v20825/m4169 v20955/m4\
    175 v25649/m4229 v26109/m4183 v25795/m4185 v26655/m4187 v26285/m4236 v27055/m4191 v30522/m419\
    5 v31020/m4199;v18085/m4148 v18469/m4152 v18843/m4208 v18890/m4212 v19100/m4161 v19607/m4163 v\
    20824/m4218 v20954/m4224 v25642/m4229 v26107/m4183 v25784/m4185 v26653/m4187 v26284/m4236 v270\
    53/m4191 v30520/m4195 v31018/m4199;v18089/m4148 v18474/m4152 v18845/m4156 v18892/m4159 v19102/\
    m4161 v19610/m4163 v20828/m4169 v20959/m4175 v25654/m4229 v26114/m4183 v25801/m4185 v26662/m41\
    87 v26287/m4236 v27059/m4191 v30528/m4195 v31027/m4199"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01684 v02410;v05384 v05944 v08456 v09066;v\
    05398 v05961 v08463 v09073;v05527 v06706 v08367 v09249;v05632 v06763 v08427 v09289;v05569 v067\
    38 v08381 v09256;v05653 v06789 v08448 v09336"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01684/m128 v02410/m161;v05384/m3813 v\
      05944/m3824 v08456/m3835 v09066/m3846;v05398/m3813 v05961/m3824 v08463/m3834 v09073/m384\
      5;v05527/m3816 v06706/m3826 v08367/m3839 v09249/m3850;v05632/m3816 v06763/m3826 v08427/m\
      3839 v09289/m3850;v05569/m3816 v06738/m3826 v08381/m3840 v09256/m3851;v05653/m3816 v0678\
      9/m3826 v08448/m3839 v09336/m3850"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows048From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17959 v18382 v18482 v18582 v18482 v18582 \
    v20372 v20401 v25690 v26058 v25909 v26828 v25909 v26828 v30482 v30972;v17960 v18383 v18483 v18\
    583 v18495 v18595 v20373 v20402 v25688 v26055 v25907 v26826 v25913 v26832 v30479 v30969;v1809\
    4 v18480 v18849 v18902 v19113 v19622 v20833 v20965 v25652 v26129 v25807 v26677 v26291 v27080 v\
    30544 v31045;v18105 v18493 v18851 v18904 v19126 v19637 v20840 v20973 v25657 v26136 v25814 v266\
    85 v26302 v27088 v30552 v31054;v18100 v18487 v18850 v18903 v19120 v19630 v20834 v20966 v25645 \
    v26121 v25790 v26668 v26297 v27071 v30535 v31035;v18111 v18504 v18852 v18905 v19131 v19648 v20\
    847 v20985 v25665 v26153 v25834 v26707 v26311 v27110 v30573 v31083"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17959/m4146 v18382/m4205 v18482/m4153 v18\
    582/m4157 v18482/m4160 v18582/m4162 v20372/m4165 v20401/m4171 v25690/m4177 v26058/m4181 v25909\
    /m4184 v26828/m4186 v25909/m4188 v26828/m4190 v30482/m4192 v30972/m4196;v17960/m4146 v18383/m4\
    204 v18483/m4153 v18583/m4157 v18495/m4160 v18595/m4162 v20373/m4217 v20402/m4223 v25688/m417\
    7 v26055/m4182 v25907/m4184 v26826/m4186 v25913/m4188 v26832/m4190 v30479/m4194 v30969/m4198;v\
    18094/m4148 v18480/m4152 v18849/m4156 v18902/m4159 v19113/m4161 v19622/m4163 v20833/m4169 v209\
    65/m4175 v25652/m4180 v26129/m4183 v25807/m4185 v26677/m4187 v26291/m4189 v27080/m4191 v30544/\
    m4195 v31045/m4199;v18105/m4148 v18493/m4152 v18851/m4209 v18904/m4159 v19126/m4161 v19637/m41\
    63 v20840/m4169 v20973/m4175 v25657/m4229 v26136/m4183 v25814/m4185 v26685/m4187 v26302/m4236 \
    v27088/m4191 v30552/m4195 v31054/m4199;v18100/m4148 v18487/m4152 v18850/m4208 v18903/m4159 v19\
    120/m4161 v19630/m4163 v20834/m4218 v20966/m4224 v25645/m4229 v26121/m4183 v25790/m4185 v26668\
    /m4187 v26297/m4236 v27071/m4191 v30535/m4195 v31035/m4199;v18111/m4148 v18504/m4152 v18852/m4\
    209 v18905/m4159 v19131/m4161 v19648/m4163 v20847/m4169 v20985/m4175 v25665/m4180 v26153/m418\
    3 v25834/m4185 v26707/m4187 v26311/m4236 v27110/m4191 v30573/m4195 v31083/m4199"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17962 v18385 v18496 v18596 v18496 v1859\
    6 v20379 v20408 v25692 v26054 v25911 v26830 v25911 v26830 v30478 v30968;v18095 v18481 v18851 v\
    18908 v19114 v19623 v20835 v20967 v25654 v26128 v25808 v26678 v26287 v27079 v30543 v31044;v181\
    06 v18494 v18855 v18909 v19127 v19638 v20841 v20974 v25658 v26135 v25815 v26686 v26300 v27087 \
    v30551 v31053;v18101 v18488 v18851 v18908 v19121 v19631 v20835 v20967 v25646 v26120 v25791 v26\
    669 v26295 v27070 v30534 v31034;v18114 v18507 v18856 v18910 v19132 v19649 v20851 v20989 v2566\
    7 v26149 v25836 v26711 v26309 v27109 v30568 v31078"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17962/m4146 v18385/m4205 v18496/m4153 v1\
    8596/m4157 v18496/m4160 v18596/m4162 v20379/m4165 v20408/m4171 v25692/m4177 v26054/m4181 v2591\
    1/m4184 v26830/m4186 v25911/m4188 v26830/m4190 v30478/m4192 v30968/m4196;v18095/m4148 v18481/m\
    4152 v18851/m4156 v18908/m4159 v19114/m4161 v19623/m4163 v20835/m4169 v20967/m4175 v25654/m418\
    0 v26128/m4183 v25808/m4185 v26678/m4187 v26287/m4189 v27079/m4191 v30543/m4195 v31044/m4199;v\
    18106/m4148 v18494/m4152 v18855/m4156 v18909/m4159 v19127/m4161 v19638/m4163 v20841/m4169 v209\
    74/m4175 v25658/m4229 v26135/m4183 v25815/m4185 v26686/m4187 v26300/m4189 v27087/m4191 v30551/\
    m4195 v31053/m4199;v18101/m4148 v18488/m4152 v18851/m4208 v18908/m4212 v19121/m4161 v19631/m41\
    63 v20835/m4218 v20967/m4224 v25646/m4229 v26120/m4183 v25791/m4185 v26669/m4187 v26295/m4189 \
    v27070/m4191 v30534/m4195 v31034/m4199;v18114/m4148 v18507/m4152 v18856/m4209 v18910/m4159 v19\
    132/m4161 v19649/m4163 v20851/m4169 v20989/m4175 v25667/m4229 v26149/m4183 v25836/m4185 v26711\
    /m4187 v26309/m4236 v27109/m4191 v30568/m4195 v31078/m4199"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows048From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18277 v18709 v19198 v19726 v19198 v1972\
    6 v20882 v21026 v25641 v26292 v26116 v27063 v26116 v27063 v30639 v31159;v18279 v18711 v19201 v\
    19729 v19201 v19729 v20884 v21028 v25643 v26293 v26118 v27065 v26118 v27065 v30640 v31160;v182\
    78 v18710 v19199 v19727 v19200 v19728 v20883 v21027 v25642 v26284 v26107 v27053 v26117 v27064 \
    v30633 v31152;v18280 v18713 v19205 v19734 v19202 v19731 v20885 v21030 v25644 v26296 v26124 v27\
    072 v26122 v27068 v30642 v31163"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18277/m4201 v18709/m4206 v19198/m4210 v\
    19726/m4213 v19198/m4215 v19726/m4216 v20882/m4219 v21026/m4225 v25641/m4231 v26292/m4232 v261\
    16/m4234 v27063/m4235 v26116/m4237 v27063/m4238 v30639/m4240 v31159/m4244;v18279/m4201 v18711/\
    m4206 v19201/m4210 v19729/m4213 v19201/m4215 v19729/m4216 v20884/m4219 v21028/m4225 v25643/m42\
    31 v26293/m4232 v26118/m4234 v27065/m4235 v26118/m4237 v27065/m4238 v30640/m4240 v31160/m4244;\
    v18278/m4201 v18710/m4206 v19199/m4210 v19727/m4213 v19200/m4215 v19728/m4216 v20883/m4220 v21\
    027/m4226 v25642/m4230 v26284/m4232 v26107/m4234 v27053/m4235 v26117/m4237 v27064/m4238 v30633\
    /m4241 v31152/m4245;v18280/m4202 v18713/m4207 v19205/m4210 v19734/m4213 v19202/m4215 v19731/m4\
    216 v20885/m4221 v21030/m4227 v25644/m4231 v26296/m4233 v26124/m4234 v27072/m4235 v26122/m423\
    7 v27068/m4238 v30642/m4242 v31163/m4246"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18289 v18723 v19212 v19742 v19212 v197\
    42 v20887 v21032 v25655 v26298 v26133 v27082 v26133 v27082 v30644 v31165;v18284 v18717 v19201 \
    v19729 v19208 v19737 v20884 v21028 v25649 v26285 v26109 v27055 v26126 v27074 v30634 v31153;v18\
    290 v18725 v19215 v19746 v19213 v19744 v20888 v21034 v25656 v26301 v26139 v27089 v26137 v2708\
    5 v30646 v31168"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18289/m4201 v18723/m4206 v19212/m\
      4210 v19742/m4213 v19212/m4215 v19742/m4216 v20887/m4219 v21032/m4225 v25655/m4231 v2629\
      8/m4232 v26133/m4234 v27082/m4235 v26133/m4237 v27082/m4238 v30644/m4240 v31165/m4244;v1\
      8284/m4201 v18717/m4206 v19201/m4211 v19729/m4214 v19208/m4215 v19737/m4216 v20884/m422\
      2 v21028/m4228 v25649/m4230 v26285/m4232 v26109/m4234 v27055/m4235 v26126/m4237 v27074/m\
      4238 v30634/m4241 v31153/m4245;v18290/m4202 v18725/m4207 v19215/m4210 v19746/m4213 v1921\
      3/m4215 v19744/m4216 v20888/m4221 v21034/m4227 v25656/m4231 v26301/m4233 v26139/m4234 v2\
      7089/m4235 v26137/m4237 v27085/m4238 v30646/m4242 v31168/m4246"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block023.Rows056From000

open EN.Certificate.ReplayGluingRows.Block023



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18283 v18716 v19200 v19728 v19200 v19\
    728 v20883 v21027 v25648 v26283 v26108 v27054 v26108 v27054 v30632 v31151;v18285 v18719 v1921\
    1 v19741 v19203 v19732 v20886 v21031 v25650 v26288 v26132 v27081 v26113 v27058 v30637 v31157"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18283/m4201 v18716/m4206 v19200/m421\
    1 v19728/m4214 v19200/m4247 v19728/m4248 v20883/m4250 v21027/m4252 v25648/m4231 v26283/m4232 v\
    26108/m4234 v27054/m4235 v26108/m4237 v27054/m4238 v30632/m4240 v31151/m4244;v18285/m4202 v187\
    19/m4207 v19211/m4210 v19741/m4213 v19203/m4247 v19732/m4248 v20886/m4249 v21031/m4251 v25650/\
    m4231 v26288/m4233 v26132/m4234 v27081/m4235 v26113/m4237 v27058/m4238 v30637/m4242 v31157/m42\
    46"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18294 v18732 v19219 v19754 v19219 v1\
    9754 v20891 v21039 v25660 v26313 v26157 v27107 v26157 v27107 v30656 v31182"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18294/m4201 v18732/m4206 v19219/m421\
    0 v19754/m4213 v19219/m4215 v19754/m4216 v20891/m4219 v21039/m4225 v25660/m4231 v26313/m4232 v\
    26157/m4234 v27107/m4235 v26157/m4237 v27107/m4238 v30656/m4240 v31182/m4244"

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

end EN.Certificate.ReplayGluingRows.Block023.Rows056From000
end
end
end
