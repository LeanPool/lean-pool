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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P016
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P018
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P020
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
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
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock032.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows032From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03286;v01759 v03286;v03286 v03665;v0\
    3286 v03665;v03323 v03686;v03274 v03641;v03286 v03653;v03286 v03653;v00550;v01500 v02885;v0711\
    6 v08831 v09834 v12621;v00530;v01447 v02788;v07097 v08803 v09799 v12586;v01484 v02822;v07103 v\
    08677 v09813 v12600;v07123 v08768 v09848 v12639;v09806 v13505 v11082 v14727;v09827 v13552 v111\
    08 v14819;v09841 v13585 v11095 v14805;v09799 v13599 v11076 v14780;v09813 v13498 v11089 v14787;\
    v09848 v13578 v11102 v14812;v00550;v01500 v02885;v07116 v08831 v09834 v12621;v00560;v01463 v02\
    843;v07109 v08817 v09820 v12607;v00530;v01447 v02788;v07097 v08803 v09799 v12586"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751/m6822 v03274/m6855;v01759/m6826 v03286/m6856;v\
      01759/m6827 v03286/m6858;v03286/m6831 v03665/m6859;v03286/m6832 v03665/m6861;v03323/m683\
      1 v03686/m6859;v03274/m6831 v03641/m6859;v03286/m6833 v03653/m6859;v03286/m6834 v03653/m\
      6861;v00550/m6486;v01500/m6816 v02885/m6847;v07116/m7753 v08831/m7760 v09834/m7768 v1262\
      1/m7775;v00530/m6486;v01447/m6816 v02788/m6847;v07097/m7753 v08803/m7760 v09799/m7768 v1\
      2586/m7775;v01484/m6816 v02822/m6847;v07103/m7753 v08677/m7760 v09813/m7768 v12600/m7775\
      \x3bv07123/m7753 v08768/m7760 v09848/m7768 v12639/m7775;v09806/m8125 v13505/m8133 v11082\
      /m8139 v14727/m8147;v09827/m8125 v13552/m8133 v11108/m8139 v14819/m8147;v09841/m8125 v13\
      585/m8133 v11095/m8139 v14805/m8147;v09799/m8125 v13599/m8134 v11076/m8139 v14780/m8147;\
      v09813/m8125 v13498/m8134 v11089/m8139 v14787/m8147;v09848/m8125 v13578/m8134 v11102/m81\
      39 v14812/m8147;v00550/m6485;v01500/m7184 v02885/m7190;v07116/m8128 v08831/m8136 v09834/\
      m8142 v12621/m8151;v00560/m6486;v01463/m7184 v02843/m7190;v07109/m8128 v08817/m8136 v098\
      20/m8142 v12607/m8151;v00530/m6485;v01447/m7184 v02788/m7190;v07097/m8128 v08803/m8136 v\
      09799/m8142 v12586/m8151"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 69) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 33, Row036From000Claim (indexAfter (n := 69) 36 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row036From000Test (indexAfter (n := 69) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 69, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 69) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v01819 v03409;v03372 v03718;v03422 v03746;v\
    03492 v03746;v03307 v03665;v03372 v03665;v03422 v03686;v00664;v01600 v02904;v07175 v08859 v098\
    83 v12664;v00560;v01463 v02807;v07109 v08810 v09806 v12593;v01558 v02841;v07135 v08684 v09862 \
    v12650;v07182 v08775 v09897 v12664;v09869 v13498 v11122 v14688;v09953 v13545 v11163 v14713;v09\
    967 v13578 v11142 v14709;v09820 v13606 v11082 v14695;v09911 v13505 v11128 v14702;v09974 v1358\
    5 v11149 v14713;v00616;v01679 v03037;v07196 v08894 v09988 v12703;v00664;v01600 v02959;v07175 v\
    08873 v09953 v12696;v00550;v01500 v02864;v07116 v08824 v09827 v12614"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6829 v03356/m6855;v01819/m6828 v03409/m6855;v0337\
    2/m6831 v03718/m6859;v03422/m6832 v03746/m6864;v03492/m6831 v03746/m6865;v03307/m6831 v03665/m\
    6864;v03372/m6833 v03665/m6865;v03422/m6834 v03686/m6868;v00664/m6486;v01600/m6817 v02904/m684\
    6;v07175/m8124 v08859/m7760 v09883/m7768 v12664/m7775;v00560/m6487;v01463/m6817 v02807/m6846;v\
    07109/m8124 v08810/m7760 v09806/m7768 v12593/m7775;v01558/m6817 v02841/m6846;v07135/m8124 v086\
    84/m7760 v09862/m7768 v12650/m7775;v07182/m8124 v08775/m7760 v09897/m7768 v12664/m7774;v09869/\
    m8125 v13498/m8133 v11122/m8139 v14688/m8147;v09953/m8125 v13545/m8133 v11163/m8140 v14713/m81\
    46;v09967/m8125 v13578/m8133 v11142/m8140 v14709/m8147;v09820/m8125 v13606/m8134 v11082/m8140 \
    v14695/m8147;v09911/m8125 v13505/m8134 v11128/m8140 v14702/m8147;v09974/m8125 v13585/m8134 v11\
    149/m8140 v14713/m8147;v00616/m6485;v01679/m7184 v03037/m7190;v07196/m8128 v08894/m8136 v09988\
    /m8142 v12703/m8150;v00664/m6487;v01600/m7184 v02959/m7189;v07175/m8128 v08873/m8136 v09953/m8\
    142 v12696/m8150;v00550/m6487;v01500/m7185 v02864/m7190;v07116/m8129 v08824/m8136 v09827/m814\
    2 v12614/m8151"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 69) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 32, Row037From000Claim (indexAfter (n := 69) 37 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row037From000Test (indexAfter (n := 69) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 69, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 69) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows032From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v03422 v03746;v03372 v03718;v03492 v03746;\
    v03307 v03665;v03422 v03686;v03372 v03665;v00616;v01679 v03037;v07196 v08894 v09988 v12703;v00\
    550;v01500 v02864;v07116 v08824 v09827 v12614;v01637 v02961;v07142 v08698 v09918 v12685;v0720\
    2 v08789 v10002 v12689;v09883 v13512 v11163 v14745;v09988 v13559 v11250 v14844;v10016 v13592 v\
    11223 v14837;v09834 v13611 v11108 v14794;v09925 v13512 v11189 v14833;v10023 v13592 v11236 v148\
    51;v00664;v01600 v02904;v07175 v08859 v09883 v12664;v00623;v01542 v02820;v07162 v08845 v09869 \
    v12657;v00560;v01463 v02807;v07109 v08810 v09806 v12593"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6830 v03356/m6857;v03422/m6831 v03746/m6859;v033\
    72/m6832 v03718/m6861;v03492/m6832 v03746/m6863;v03307/m6832 v03665/m6866;v03422/m6833 v03686/\
    m6865;v03372/m6834 v03665/m6867;v00616/m6486;v01679/m6816 v03037/m6847;v07196/m7753 v08894/m77\
    60 v09988/m7768 v12703/m7774;v00550/m6488;v01500/m6817 v02864/m6847;v07116/m8124 v08824/m7760 \
    v09827/m7768 v12614/m7775;v01637/m6817 v02961/m6847;v07142/m8124 v08698/m7760 v09918/m7768 v12\
    685/m7775;v07202/m8124 v08789/m7760 v10002/m7768 v12689/m7774;v09883/m8125 v13512/m8133 v11163\
    /m8139 v14745/m8147;v09988/m8125 v13559/m8133 v11250/m8139 v14844/m8146;v10016/m8125 v13592/m8\
    133 v11223/m8139 v14837/m8146;v09834/m8125 v13611/m8134 v11108/m8140 v14794/m8147;v09925/m812\
    5 v13512/m8134 v11189/m8140 v14833/m8147;v10023/m8125 v13592/m8134 v11236/m8140 v14851/m8146;v\
    00664/m6485;v01600/m7185 v02904/m7189;v07175/m8129 v08859/m8136 v09883/m8142 v12664/m8151;v006\
    23/m6486;v01542/m7184 v02820/m7189;v07162/m8128 v08845/m8136 v09869/m8142 v12657/m8151;v00560/\
    m6488;v01463/m7185 v02807/m7189;v07109/m8129 v08810/m8136 v09806/m8142 v12593/m8151"

/-- The block column at an offset from column 000 in row 038. -/
noncomputable def Row038From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 038 from column 000. -/
def Row038From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 38) (Row038From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row038From000Witnesses[j.val]?.getD []) (Row038From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 038 from column 000. -/
abbrev Row038From000Claim (j : Fin 69) : Prop := Row038From000Test j = true

theorem Row038From000Tail : ∀ j : Fin 31, Row038From000Claim (indexAfter (n := 69) 38 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row038From000Test (indexAfter (n := 69) 38 j))
    (by checked_rfl)

theorem Row038From000Check : ∀ j : Fin 69, 38 ≤ j.val + 0 → Row038From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 38) Row038From000Tail j hupper


theorem Row038From000OK (j : Fin 69) (hupper : 38 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 38).val] = some F ∧
      decodeFlag root block.flags[(Row038From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row038From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row038From000Check j hupper)



/-- The pattern keys and flag relabelings for row 039 starting at column 000. -/
noncomputable def Row039From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03653 v03767;v03665 v03767;v03653 v\
      03767;v03665 v03767;v03686 v03779;v00697;v02325 v03444;v11994 v12125 v13098 v13376;v0070\
      6;v02293 v03357;v11988 v12108 v13062 v13370;v02309 v03373;v11953 v12042 v13068 v13331;v1\
      1970 v12072 v13082 v13350;v13030 v13826 v13826 v15045;v13034 v13839 v13881 v15057;v1304\
      1 v13846 v13853 v15050;v13034 v13881 v13839 v15057;v13041 v13853 v13846 v15050;v13047 v1\
      3867 v13867 v15064;v00678;v02389 v03509;v12007 v12132 v13135 v13383;v00697;v02325 v03444\
      \x3bv11994 v12125 v13098 v13376;v00697;v02325 v03444;v11994 v12125 v13098 v13376"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6835 v03759/m6869;v03653/m6835 v03767/m686\
      9;v03665/m6836 v03767/m6871;v03653/m6837 v03767/m6872;v03665/m6838 v03767/m6873;v03686/m\
      6836 v03779/m6870;v00697/m6491;v02325/m6818 v03444/m6848;v11994/m7754 v12125/m7761 v1309\
      8/m7769 v13376/m7776;v00706/m6494;v02293/m6818 v03357/m6848;v11988/m7754 v12108/m7761 v1\
      3062/m7769 v13370/m7776;v02309/m6818 v03373/m6848;v11953/m7754 v12042/m7761 v13068/m776\
      9 v13331/m7776;v11970/m7754 v12072/m7761 v13082/m7769 v13350/m7776;v13030/m8126 v13826/m\
      8135 v13826/m8141 v15045/m8149;v13034/m8126 v13839/m8135 v13881/m8141 v15057/m8148;v1304\
      1/m8126 v13846/m8135 v13853/m8141 v15050/m8148;v13034/m8127 v13881/m8135 v13839/m8141 v1\
      5057/m8149;v13041/m8127 v13853/m8135 v13846/m8141 v15050/m8149;v13047/m8126 v13867/m813\
      5 v13867/m8141 v15064/m8149;v00678/m6490;v02389/m7186 v03509/m7191;v12007/m8130 v12132/m\
      8137 v13135/m8144 v13383/m8152;v00697/m6489;v02325/m7186 v03444/m7191;v11994/m8130 v1212\
      5/m8137 v13098/m8143 v13376/m8152;v00697/m6494;v02325/m7187 v03444/m7192;v11994/m8131 v1\
      2125/m8138 v13098/m8145 v13376/m8153"

/-- The block column at an offset from column 000 in row 039. -/
noncomputable def Row039From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 039 from column 000. -/
def Row039From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 39) (Row039From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row039From000Witnesses[j.val]?.getD []) (Row039From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 039 from column 000. -/
abbrev Row039From000Claim (j : Fin 69) : Prop := Row039From000Test j = true

theorem Row039From000Tail : ∀ j : Fin 30, Row039From000Claim (indexAfter (n := 69) 39 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row039From000Test (indexAfter (n := 69) 39 j))
    (by checked_rfl)

theorem Row039From000Check : ∀ j : Fin 69, 39 ≤ j.val + 0 → Row039From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 39) Row039From000Tail j hupper


theorem Row039From000OK (j : Fin 69) (hupper : 39 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 39).val] = some F ∧
      decodeFlag root block.flags[(Row039From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row039From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row039From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows040From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03653 v03767;v03686 \
      v03779;v03665 v03767;v00678;v02389 v03509;v12007 v12132 v13135 v13383;v00697;v02325 v034\
      44;v11994 v12125 v13098 v13376;v02373 v03493;v11959 v12056 v13121 v13338;v11976 v12079 v\
      13131 v13357;v13034 v13839 v13881 v15057;v13055 v13895 v14038 v15102;v13068 v13901 v1399\
      2 v15076;v13089 v13926 v13926 v15109;v13075 v13907 v13958 v15088;v13082 v13914 v14018 v1\
      5114;v00697;v02325 v03444;v11994 v12125 v13098 v13376;v00683;v02277 v03336;v11982 v1210\
      1 v13055 v13363;v00706;v02293 v03357;v11988 v12108 v13062 v13370"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6908 v03759/m6919;v03665/m6909 v03767/m6923;v0\
    3653/m6910 v03767/m6926;v03686/m6909 v03779/m6920;v03665/m6911 v03767/m6927;v00678/m6574;v0238\
    9/m6818 v03509/m6848;v12007/m7754 v12132/m7761 v13135/m7802 v13383/m7776;v00697/m6496;v02325/m\
    6819 v03444/m6849;v11994/m8160 v12125/m8173 v13098/m8179 v13376/m7809;v02373/m6818 v03493/m684\
    8;v11959/m7754 v12056/m7761 v13121/m7769 v13338/m7776;v11976/m7754 v12079/m7761 v13131/m7802 v\
    13357/m7776;v13034/m8126 v13839/m8135 v13881/m8141 v15057/m8148;v13055/m8126 v13895/m8135 v140\
    38/m8141 v15102/m8148;v13068/m8126 v13901/m8135 v13992/m8141 v15076/m8148;v13089/m8126 v13926/\
    m8135 v13926/m8141 v15109/m8149;v13075/m8126 v13907/m8135 v13958/m8141 v15088/m8149;v13082/m81\
    26 v13914/m8135 v14018/m8141 v15114/m8148;v00697/m6489;v02325/m7186 v03444/m7191;v11994/m8130 \
    v12125/m8137 v13098/m8143 v13376/m8152;v00683/m6491;v02277/m7186 v03336/m7191;v11982/m8130 v12\
    101/m8137 v13055/m8143 v13363/m8152;v00706/m6496;v02293/m7186 v03357/m7191;v11988/m8130 v12108\
    /m8137 v13062/m8143 v13370/m8152"

/-- The block column at an offset from column 000 in row 040. -/
noncomputable def Row040From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 040 from column 000. -/
def Row040From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 40) (Row040From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row040From000Witnesses[j.val]?.getD []) (Row040From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 040 from column 000. -/
abbrev Row040From000Claim (j : Fin 69) : Prop := Row040From000Test j = true

theorem Row040From000Tail : ∀ j : Fin 29, Row040From000Claim (indexAfter (n := 69) 40 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row040From000Test (indexAfter (n := 69) 40 j))
    (by checked_rfl)

theorem Row040From000Check : ∀ j : Fin 69, 40 ≤ j.val + 0 → Row040From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 40) Row040From000Tail j hupper


theorem Row040From000OK (j : Fin 69) (hupper : 40 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 40).val] = some F ∧
      decodeFlag root block.flags[(Row040From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row040From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row040From000Check j hupper)



/-- The pattern keys and flag relabelings for row 041 starting at column 000. -/
noncomputable def Row041From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v03686 v03779;v03746 v03779;v0374\
      6 v03779;v00694;v02405 v03444;v12013 v12125 v13098 v13281;v00718;v02346 v03410;v12001 v1\
      2120 v13094 v13274;v02373 v03423;v11959 v12049 v13075 v13253;v11976 v12072 v13082 v13260\
      \x3bv13034 v13833 v13874 v14913;v13062 v13839 v14031 v14927;v13068 v13846 v13985 v14920;\
      v13094 v13888 v13920 v14941;v13075 v13860 v13952 v14934;v13082 v13867 v14012 v14948;v006\
      94;v02405 v03444;v12013 v12125 v13098 v13281;v00697;v02325 v03394;v11994 v12114 v13089 v\
      13267;v00718;v02346 v03410;v12001 v12120 v13094 v13274"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6835 v03767/m6924;v03686/m6913 v03779/m6921;v\
    03746/m6835 v03779/m6922;v03746/m6908 v03779/m6925;v00694/m6493;v02405/m6818 v03444/m6917;v120\
    13/m7754 v12125/m8172 v13098/m7802 v13281/m7776;v00718/m6493;v02346/m6819 v03410/m6849;v12001/\
    m8160 v12120/m8173 v13094/m7802 v13274/m7776;v02373/m6904 v03423/m6917;v11959/m7790 v12049/m77\
    61 v13075/m7802 v13253/m7776;v11976/m7790 v12072/m8172 v13082/m7802 v13260/m7776;v13034/m8164 \
    v13833/m8135 v13874/m8141 v14913/m8148;v13062/m8126 v13839/m8175 v14031/m8141 v14927/m8148;v13\
    068/m8164 v13846/m8175 v13985/m8141 v14920/m8148;v13094/m8164 v13888/m8175 v13920/m8141 v14941\
    /m8148;v13075/m8164 v13860/m8175 v13952/m8141 v14934/m8148;v13082/m8164 v13867/m8175 v14012/m8\
    141 v14948/m8148;v00694/m6490;v02405/m7186 v03444/m7221;v12013/m8130 v12125/m8176 v13098/m814\
    4 v13281/m8152;v00697/m6493;v02325/m7217 v03394/m7191;v11994/m8166 v12114/m8137 v13089/m8144 v\
    13267/m8152;v00718/m6492;v02346/m7187 v03410/m7192;v12001/m8131 v12120/m8138 v13094/m8144 v132\
    74/m8152"

/-- The block column at an offset from column 000 in row 041. -/
noncomputable def Row041From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 041 from column 000. -/
def Row041From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 41) (Row041From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row041From000Witnesses[j.val]?.getD []) (Row041From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 041 from column 000. -/
abbrev Row041From000Claim (j : Fin 69) : Prop := Row041From000Test j = true

theorem Row041From000Tail : ∀ j : Fin 28, Row041From000Claim (indexAfter (n := 69) 41 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row041From000Test (indexAfter (n := 69) 41 j))
    (by checked_rfl)

theorem Row041From000Check : ∀ j : Fin 69, 41 ≤ j.val + 0 → Row041From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 41) Row041From000Tail j hupper


theorem Row041From000OK (j : Fin 69) (hupper : 41 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 41).val] = some F ∧
      decodeFlag root block.flags[(Row041From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row041From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row041From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows040From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03665 v03767;v00697;v02\
    325 v03444;v11994 v12125 v13098 v13376;v00683;v02277 v03336;v11982 v12101 v13055 v13363;v0230\
    9 v03373;v11953 v12042 v13068 v13331;v11970 v12072 v13082 v13350;v13034 v13881 v13839 v15057;v\
    13089 v13926 v13926 v15109;v13075 v13958 v13907 v15088;v13055 v14038 v13895 v15102;v13068 v139\
    92 v13901 v15076;v13082 v14018 v13914 v15114;v00697;v02325 v03444;v11994 v12125 v13098 v13376;\
    v00706;v02293 v03357;v11988 v12108 v13062 v13370;v00683;v02277 v03336;v11982 v12101 v13055 v13\
    363"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6913 v03759/m6928;v03665/m6912 v03767/m6929;\
    v03665/m6914 v03767/m6931;v00697/m6496;v02325/m6819 v03444/m6849;v11994/m8160 v12125/m8173 v13\
    098/m8179 v13376/m7809;v00683/m6500;v02277/m6819 v03336/m6849;v11982/m8160 v12101/m8173 v13055\
    /m8179 v13363/m7809;v02309/m6819 v03373/m6849;v11953/m8160 v12042/m8173 v13068/m8179 v13331/m7\
    809;v11970/m8160 v12072/m8173 v13082/m8179 v13350/m7809;v13034/m8127 v13881/m8135 v13839/m814\
    1 v15057/m8149;v13089/m8126 v13926/m8135 v13926/m8141 v15109/m8149;v13075/m8127 v13958/m8135 v\
    13907/m8141 v15088/m8148;v13055/m8127 v14038/m8135 v13895/m8141 v15102/m8149;v13068/m8127 v139\
    92/m8135 v13901/m8141 v15076/m8149;v13082/m8127 v14018/m8135 v13914/m8141 v15114/m8149;v00697/\
    m6494;v02325/m7187 v03444/m7192;v11994/m8131 v12125/m8138 v13098/m8145 v13376/m8153;v00706/m64\
    96;v02293/m7186 v03357/m7191;v11988/m8130 v12108/m8137 v13062/m8143 v13370/m8152;v00683/m6498;\
    v02277/m7187 v03336/m7192;v11982/m8131 v12101/m8138 v13055/m8145 v13363/m8153"

/-- The block column at an offset from column 000 in row 042. -/
noncomputable def Row042From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 042 from column 000. -/
def Row042From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 42) (Row042From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row042From000Witnesses[j.val]?.getD []) (Row042From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 042 from column 000. -/
abbrev Row042From000Claim (j : Fin 69) : Prop := Row042From000Test j = true

theorem Row042From000Tail : ∀ j : Fin 27, Row042From000Claim (indexAfter (n := 69) 42 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row042From000Test (indexAfter (n := 69) 42 j))
    (by checked_rfl)

theorem Row042From000Check : ∀ j : Fin 69, 42 ≤ j.val + 0 → Row042From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 42) Row042From000Tail j hupper


theorem Row042From000OK (j : Fin 69) (hupper : 42 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 42).val] = some F ∧
      decodeFlag root block.flags[(Row042From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row042From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row042From000Check j hupper)



/-- The pattern keys and flag relabelings for row 043 starting at column 000. -/
noncomputable def Row043From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v03746 v03779;v00718;v02346 v03324;v1\
    2001 v12096 v13051 v13227;v00706;v02293 v03287;v11988 v12089 v13034 v13220;v02309 v03308;v1195\
    3 v12036 v13041 v13208;v11970 v12067 v13047 v13214;v13034 v13874 v13833 v14913;v13094 v13920 v\
    13888 v14941;v13075 v13952 v13860 v14934;v13062 v14031 v13839 v14927;v13068 v13985 v13846 v149\
    20;v13082 v14012 v13867 v14948;v00694;v02405 v03444;v12013 v12125 v13098 v13281;v00718;v02346 \
    v03410;v12001 v12120 v13094 v13274;v00697;v02325 v03394;v11994 v12114 v13089 v13267"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6837 v03767/m6930;v03746/m6914 v03779/\
      m6933;v00718/m6574;v02346/m6905 v03324/m6848;v12001/m8161 v12096/m7761 v13051/m7802 v132\
      27/m7776;v00706/m6502;v02293/m6907 v03287/m6849;v11988/m8163 v12089/m8173 v13034/m8179 v\
      13220/m7809;v02309/m6905 v03308/m6848;v11953/m8161 v12036/m7761 v13041/m7769 v13208/m777\
      6;v11970/m8161 v12067/m7761 v13047/m7802 v13214/m7776;v13034/m8165 v13874/m8135 v13833/m\
      8141 v14913/m8149;v13094/m8126 v13920/m8135 v13888/m8180 v14941/m8149;v13075/m8165 v1395\
      2/m8135 v13860/m8180 v14934/m8149;v13062/m8127 v14031/m8135 v13839/m8180 v14927/m8149;v1\
      3068/m8165 v13985/m8135 v13846/m8180 v14920/m8149;v13082/m8165 v14012/m8135 v13867/m818\
      0 v14948/m8149;v00694/m6495;v02405/m7187 v03444/m7222;v12013/m8131 v12125/m8177 v13098/m\
      8181 v13281/m8153;v00718/m6748;v02346/m7186 v03410/m7191;v12001/m8130 v12120/m8137 v1309\
      4/m8181 v13274/m8153;v00697/m6502;v02325/m7219 v03394/m7192;v11994/m8168 v12114/m8138 v1\
      3089/m8181 v13267/m8153"

/-- The block column at an offset from column 000 in row 043. -/
noncomputable def Row043From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 043 from column 000. -/
def Row043From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 43) (Row043From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row043From000Witnesses[j.val]?.getD []) (Row043From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 043 from column 000. -/
abbrev Row043From000Claim (j : Fin 69) : Prop := Row043From000Test j = true

theorem Row043From000Tail : ∀ j : Fin 26, Row043From000Claim (indexAfter (n := 69) 43 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row043From000Test (indexAfter (n := 69) 43 j))
    (by checked_rfl)

theorem Row043From000Check : ∀ j : Fin 69, 43 ≤ j.val + 0 → Row043From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 43) Row043From000Tail j hupper


theorem Row043From000OK (j : Fin 69) (hupper : 43 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 43).val] = some F ∧
      decodeFlag root block.flags[(Row043From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row043From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row043From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows040From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v00694;v02405 v03444;v12013 v12125 v\
    13098 v13281;v00697;v02325 v03394;v11994 v12114 v13089 v13267;v02373 v03423;v11959 v12049 v130\
    75 v13253;v11976 v12072 v13082 v13260;v13051 v13888 v13888 v15021;v13098 v13926 v14045 v15033;\
    v13121 v13958 v13999 v15026;v13098 v14045 v13926 v15033;v13121 v13999 v13958 v15026;v13131 v14\
    018 v14018 v15040;v00718;v02346 v03324;v12001 v12096 v13051 v13227;v00706;v02293 v03287;v1198\
    8 v12089 v13034 v13220;v00706;v02293 v03287;v11988 v12089 v13034 v13220"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6910 v03767/m6932;v00694/m6497;v02405/m681\
    9 v03444/m6918;v12013/m8160 v12125/m8174 v13098/m7803 v13281/m7809;v00697/m6575;v02325/m6906 v\
    03394/m6849;v11994/m8162 v12114/m8173 v13089/m7803 v13267/m7809;v02373/m6907 v03423/m6918;v119\
    59/m8163 v12049/m8173 v13075/m7803 v13253/m7809;v11976/m8163 v12072/m8174 v13082/m7803 v13260/\
    m7809;v13051/m8126 v13888/m8135 v13888/m8141 v15021/m8149;v13098/m8126 v13926/m8175 v14045/m81\
    41 v15033/m8148;v13121/m8126 v13958/m8175 v13999/m8141 v15026/m8148;v13098/m8127 v14045/m8135 \
    v13926/m8180 v15033/m8149;v13121/m8127 v13999/m8135 v13958/m8180 v15026/m8149;v13131/m8126 v14\
    018/m8175 v14018/m8180 v15040/m8149;v00718/m6490;v02346/m7218 v03324/m7191;v12001/m8167 v12096\
    /m8137 v13051/m8144 v13227/m8152;v00706/m6497;v02293/m7217 v03287/m7191;v11988/m8166 v12089/m8\
    137 v13034/m8143 v13220/m8152;v00706/m6503;v02293/m7220 v03287/m7192;v11988/m8169 v12089/m813\
    8 v13034/m8145 v13220/m8153"

/-- The block column at an offset from column 000 in row 044. -/
noncomputable def Row044From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 044 from column 000. -/
def Row044From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 44) (Row044From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row044From000Witnesses[j.val]?.getD []) (Row044From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 044 from column 000. -/
abbrev Row044From000Claim (j : Fin 69) : Prop := Row044From000Test j = true

theorem Row044From000Tail : ∀ j : Fin 25, Row044From000Claim (indexAfter (n := 69) 44 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row044From000Test (indexAfter (n := 69) 44 j))
    (by checked_rfl)

theorem Row044From000Check : ∀ j : Fin 69, 44 ≤ j.val + 0 → Row044From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 44) Row044From000Tail j hupper


theorem Row044From000OK (j : Fin 69) (hupper : 44 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 44).val] = some F ∧
      decodeFlag root block.flags[(Row044From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row044From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row044From000Check j hupper)



/-- The pattern keys and flag relabelings for row 045 starting at column 000. -/
noncomputable def Row045From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00071;v00460;v02019;v00093;v00384;v02001;v00436;\
    v01892;v01945;v02596;v02727;v02651;v02745;v02690;v02761;v00096;v00368;v01994;v00075;v00274;v01\
    957;v00101;v00309;v01978"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00071/m6466;v00460/m6473;v02019/m7627;v00093/m64\
    68;v00384/m6474;v02001/m7648;v00436/m6473;v01892/m7627;v01945/m7627;v02596/m6595;v02727/m6595;\
    v02651/m6595;v02745/m6595;v02690/m6596;v02761/m6595;v00096/m6465;v00368/m6479;v01994/m8031;v00\
    075/m6466;v00274/m6479;v01957/m8031;v00101/m6468;v00309/m6479;v01978/m8031"

/-- The block column at an offset from column 000 in row 045. -/
noncomputable def Row045From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 045 from column 000. -/
def Row045From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 45) (Row045From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row045From000Witnesses[j.val]?.getD []) (Row045From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 045 from column 000. -/
abbrev Row045From000Claim (j : Fin 69) : Prop := Row045From000Test j = true

theorem Row045From000Tail : ∀ j : Fin 24, Row045From000Claim (indexAfter (n := 69) 45 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row045From000Test (indexAfter (n := 69) 45 j))
    (by checked_rfl)

theorem Row045From000Check : ∀ j : Fin 69, 45 ≤ j.val + 0 → Row045From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 45) Row045From000Tail j hupper


theorem Row045From000OK (j : Fin 69) (hupper : 45 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 45).val] = some F ∧
      decodeFlag root block.flags[(Row045From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row045From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row045From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows040From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00988 v02499;v04847 v06203 v07293 v12410;v\
      00384;v00928 v02467;v04810 v06184 v07241 v12356;v00973 v02485;v04777 v06102 v07270 v1238\
      6;v04841 v06158 v07287 v12420;v05526 v09647 v07744 v12857;v05666 v09734 v07862 v12987;v0\
      5652 v09715 v07836 v12968;v05603 v09700 v07776 v12943;v05568 v09660 v07816 v12903;v0567\
      3 v09726 v07855 v12993;v00368;v01207 v02744;v05137 v06377 v09583 v12576;v00451;v01166 v0\
      2725;v05207 v06398 v09577 v12570;v00374;v01124 v02594;v05102 v06356 v09523 v12532"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00988/m6576 v02499/m6597;v04847/m7654 v06203/m7\
    656 v07293/m8012 v12410/m8013;v00384/m6474;v00928/m6578 v02467/m6600;v04810/m8047 v06184/m804\
    9 v07241/m8054 v12356/m8059;v00973/m6577 v02485/m6599;v04777/m7654 v06102/m7656 v07270/m8012 v\
    12386/m8013;v04841/m7654 v06158/m7656 v07287/m8012 v12420/m8013;v05526/m7320 v09647/m8050 v077\
    44/m8055 v12857/m8061;v05666/m7320 v09734/m8050 v07862/m8055 v12987/m8061;v05652/m7320 v09715/\
    m8050 v07836/m8055 v12968/m8061;v05603/m7320 v09700/m8051 v07776/m8055 v12943/m8061;v05568/m73\
    20 v09660/m8051 v07816/m8055 v12903/m8061;v05673/m7320 v09726/m8051 v07855/m8055 v12993/m8061;\
    v00368/m6473;v01207/m6582 v02744/m6604;v05137/m8048 v06377/m8052 v09583/m8056 v12576/m8062;v00\
    451/m6473;v01166/m6583 v02725/m6605;v05207/m8048 v06398/m8052 v09577/m8057 v12570/m8063;v00374\
    /m6474;v01124/m6583 v02594/m6605;v05102/m8048 v06356/m8052 v09523/m8057 v12532/m8063"

/-- The block column at an offset from column 000 in row 046. -/
noncomputable def Row046From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 046 from column 000. -/
def Row046From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 46) (Row046From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row046From000Witnesses[j.val]?.getD []) (Row046From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 046 from column 000. -/
abbrev Row046From000Claim (j : Fin 69) : Prop := Row046From000Test j = true

theorem Row046From000Tail : ∀ j : Fin 23, Row046From000Claim (indexAfter (n := 69) 46 j) := by
  exact RowCheck000325.sound (fun j : Fin 23 => Row046From000Test (indexAfter (n := 69) 46 j))
    (by checked_rfl)

theorem Row046From000Check : ∀ j : Fin 69, 46 ≤ j.val + 0 → Row046From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 46) Row046From000Tail j hupper


theorem Row046From000OK (j : Fin 69) (hupper : 46 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 46).val] = some F ∧
      decodeFlag root block.flags[(Row046From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row046From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row046From000Check j hupper)



/-- The pattern keys and flag relabelings for row 047 starting at column 000. -/
noncomputable def Row047From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21765 v21784 v22107 v22144 v22107 v22144 v2362\
    6 v23647 v24561 v32081 v25189 v32127 v25189 v32127 v34798 v43763;v02001;v04810 v06184 v07241 v\
    12356;v21764 v21783 v22106 v22143 v22106 v22143 v23625 v23646 v24548 v32080 v25162 v32124 v251\
    62 v32124 v34783 v43752;v04829 v06197 v07271 v12387;v21757 v21776 v22100 v22137 v22085 v22122 \
    v23616 v23637 v24554 v32064 v25175 v32126 v25169 v32098 v34789 v43758;v21761 v21780 v22103 v22\
    140 v22096 v22133 v23622 v23643 v24560 v32074 v25187 v32116 v25190 v32111 v34797 v43765;v2448\
    5 v25764 v24772 v25903 v27470 v28347 v33110 v33152 v24893 v32635 v25370 v32701 v28541 v38292 v\
    35257 v43925;v24510 v25773 v24800 v25917 v27500 v28352 v33113 v33155 v24928 v32641 v25390 v327\
    07 v28585 v38332 v35291 v43954;v24507 v25769 v24794 v25915 v27496 v28353 v33114 v33156 v24919 \
    v32596 v25379 v32662 v28583 v38326 v35282 v43949;v24503 v25775 v24779 v25912 v27491 v28356 v33\
    115 v33157 v24908 v32638 v25384 v32704 v28558 v38319 v35264 v43943;v24498 v25774 v24785 v2590\
    8 v27478 v28326 v33092 v33134 v24914 v32640 v25388 v32706 v28550 v38302 v35273 v43934;v24511 v\
    25776 v24797 v25918 v27503 v28341 v33100 v33142 v24926 v32605 v25389 v32671 v28586 v38334 v352\
    87 v43955;v01994;v05137 v06377 v09583 v12576;v21800 v21821 v22179 v22224 v22179 v22224 v23665 \
    v23688 v27411 v32154 v28270 v32206 v28270 v32206 v38246 v43849;v02015;v05109 v06363 v09576 v12\
    569;v21799 v21820 v22178 v22223 v22180 v22225 v23664 v23687 v27410 v32153 v28265 v32204 v2827\
    9 v32209 v38245 v43848;v01997;v05074 v06342 v09522 v12531;v21798 v21819 v22176 v22221 v22177 v\
    22222 v23663 v23686 v27400 v32152 v28257 v32201 v28263 v32203 v38235 v43836"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21765/m8014 v21784/m8015 v22107/m8016 v22144/m\
    8017 v22107/m8018 v22144/m8019 v23626/m8020 v23647/m8021 v24561/m8022 v32081/m8023 v25189/m802\
    4 v32127/m8025 v25189/m8026 v32127/m8027 v34798/m8029 v43763/m8030;v02001/m7648;v04810/m8155 v\
    06184/m8158 v07241/m8171 v12356/m8183;v21764/m8186 v21783/m8190 v22106/m8193 v22143/m8196 v221\
    06/m8199 v22143/m8202 v23625/m8207 v23646/m8214 v24548/m8219 v32080/m8222 v25162/m8226 v32124/\
    m8230 v25162/m8233 v32124/m8236 v34783/m8241 v43752/m8248;v04829/m8154 v06197/m8157 v07271/m81\
    70 v12387/m8182;v21757/m8185 v21776/m8189 v22100/m8016 v22137/m8017 v22085/m8018 v22122/m8019 \
    v23616/m8205 v23637/m8212 v24554/m8022 v32064/m8023 v25175/m8024 v32126/m8025 v25169/m8026 v32\
    098/m8027 v34789/m8239 v43758/m8246;v21761/m8185 v21780/m8189 v22103/m8016 v22140/m8017 v22096\
    /m8018 v22133/m8019 v23622/m8206 v23643/m8213 v24560/m8218 v32074/m8023 v25187/m8024 v32116/m8\
    025 v25190/m8026 v32111/m8027 v34797/m8240 v43765/m8247;v24485/m8187 v25764/m8191 v24772/m819\
    4 v25903/m8197 v27470/m8200 v28347/m8203 v33110/m8208 v33152/m8215 v24893/m8220 v32635/m8223 v\
    25370/m8227 v32701/m8231 v28541/m8234 v38292/m8237 v35257/m8242 v43925/m8249;v24510/m8187 v257\
    73/m8191 v24800/m8194 v25917/m8197 v27500/m8200 v28352/m8203 v33113/m8208 v33155/m8215 v24928/\
    m8220 v32641/m8223 v25390/m8227 v32707/m8231 v28585/m8234 v38332/m8237 v35291/m8242 v43954/m82\
    49;v24507/m8187 v25769/m8191 v24794/m8194 v25915/m8197 v27496/m8200 v28353/m8203 v33114/m8208 \
    v33156/m8215 v24919/m8220 v32596/m8223 v25379/m8228 v32662/m8231 v28583/m8234 v38326/m8237 v35\
    282/m8242 v43949/m8249;v24503/m8187 v25775/m8191 v24779/m8194 v25912/m8197 v27491/m8200 v28356\
    /m8203 v33115/m8208 v33157/m8215 v24908/m8220 v32638/m8223 v25384/m8227 v32704/m8231 v28558/m8\
    234 v38319/m8237 v35264/m8242 v43943/m8249;v24498/m8187 v25774/m8191 v24785/m8194 v25908/m819\
    7 v27478/m8200 v28326/m8203 v33092/m8209 v33134/m8216 v24914/m8220 v32640/m8223 v25388/m8227 v\
    32706/m8231 v28550/m8234 v38302/m8237 v35273/m8243 v43934/m8250;v24511/m8187 v25776/m8191 v247\
    97/m8194 v25918/m8197 v27503/m8200 v28341/m8203 v33100/m8209 v33142/m8216 v24926/m8220 v32605/\
    m8223 v25389/m8228 v32671/m8231 v28586/m8234 v38334/m8237 v35287/m8243 v43955/m8250;v01994/m76\
    27;v05137/m8156 v06377/m8159 v09583/m8178 v12576/m8184;v21800/m8188 v21821/m8192 v22179/m8195 \
    v22224/m8198 v22179/m8201 v22224/m8204 v23665/m8210 v23688/m8217 v27411/m8221 v32154/m8224 v28\
    270/m8229 v32206/m8232 v28270/m8235 v32206/m8238 v38246/m8244 v43849/m8251;v02015/m7627;v05109\
    /m8156 v06363/m8159 v09576/m8178 v12569/m8184;v21799/m8188 v21820/m8192 v22178/m8195 v22223/m8\
    198 v22180/m8201 v22225/m8204 v23664/m8211 v23687/m8217 v27410/m8221 v32153/m8225 v28265/m822\
    9 v32204/m8232 v28279/m8235 v32209/m8238 v38245/m8245 v43848/m8251;v01997/m7648;v05074/m8156 v\
    06342/m8159 v09522/m8178 v12531/m8184;v21798/m8188 v21819/m8192 v22176/m8195 v22221/m8198 v221\
    77/m8201 v22222/m8204 v23663/m8211 v23686/m8217 v27400/m8221 v32152/m8225 v28257/m8229 v32201/\
    m8232 v28263/m8235 v32203/m8238 v38235/m8245 v43836/m8251"

/-- The block column at an offset from column 000 in row 047. -/
noncomputable def Row047From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 047 from column 000. -/
def Row047From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 47) (Row047From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row047From000Witnesses[j.val]?.getD []) (Row047From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 047 from column 000. -/
abbrev Row047From000Claim (j : Fin 69) : Prop := Row047From000Test j = true

theorem Row047From000Tail : ∀ j : Fin 22, Row047From000Claim (indexAfter (n := 69) 47 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row047From000Test (indexAfter (n := 69) 47 j))
    (by checked_rfl)

theorem Row047From000Check : ∀ j : Fin 69, 47 ≤ j.val + 0 → Row047From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 47) Row047From000Tail j hupper


theorem Row047From000OK (j : Fin 69) (hupper : 47 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 47).val] = some F ∧
      decodeFlag root block.flags[(Row047From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row047From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row047From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock032.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows048From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078;v00290;v01964;v00349;v01874;v01927;v026\
    01;v02745;v02685;v02732;v02656;v02766;v00101;v00374;v01997;v00101;v00309;v01978;v00084;v00280;\
    v01960"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078/m6470;v00290/m6474;v01964/m7648;v00349/\
    m6474;v01874/m7648;v01927/m7648;v02601/m6596;v02745/m6595;v02685/m6595;v02732/m6596;v02656/m65\
    96;v02766/m6596;v00101/m6467;v00374/m6480;v01997/m8032;v00101/m6468;v00309/m6479;v01978/m8031;\
    v00084/m6470;v00280/m6480;v01960/m8032"

/-- The block column at an offset from column 000 in row 048. -/
noncomputable def Row048From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 048 from column 000. -/
def Row048From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 48) (Row048From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row048From000Witnesses[j.val]?.getD []) (Row048From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 048 from column 000. -/
abbrev Row048From000Claim (j : Fin 69) : Prop := Row048From000Test j = true

theorem Row048From000Tail : ∀ j : Fin 21, Row048From000Claim (indexAfter (n := 69) 48 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row048From000Test (indexAfter (n := 69) 48 j))
    (by checked_rfl)

theorem Row048From000Check : ∀ j : Fin 69, 48 ≤ j.val + 0 → Row048From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 48) Row048From000Tail j hupper


theorem Row048From000OK (j : Fin 69) (hupper : 48 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 48).val] = some F ∧
      decodeFlag root block.flags[(Row048From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row048From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row048From000Check j hupper)



/-- The pattern keys and flag relabelings for row 049 starting at column 000. -/
noncomputable def Row049From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879 v02426;v04783 v06164 v07216 v1233\
      8;v00908 v02442;v04758 v06089 v07227 v12344;v04803 v06145 v07234 v12368;v05505 v09633 v0\
      7718 v12845;v05603 v09700 v07776 v12943;v05596 v09693 v07763 v12937;v05582 v09667 v0775\
      0 v12931;v05547 v09625 v07756 v12889;v05610 v09679 v07769 v12949;v00309;v01124 v02594;v0\
      5074 v06342 v09522 v12531;v00374;v01124 v02594;v05102 v06356 v09523 v12532;v00280;v0111\
      0 v02558;v05067 v06335 v09510 v12519"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879/m6578 v02426/m6600;v04783/m8047 v06164\
    /m8049 v07216/m8054 v12338/m8059;v00908/m6579 v02442/m6601;v04758/m8047 v06089/m8049 v07227/m8\
    054 v12344/m8059;v04803/m8047 v06145/m8049 v07234/m8054 v12368/m8059;v05505/m7320 v09633/m805\
    0 v07718/m8055 v12845/m8061;v05603/m7320 v09700/m8051 v07776/m8055 v12943/m8061;v05596/m7320 v\
    09693/m8051 v07763/m8055 v12937/m8061;v05582/m7320 v09667/m8051 v07750/m8055 v12931/m8061;v055\
    47/m7320 v09625/m8051 v07756/m8055 v12889/m8061;v05610/m7320 v09679/m8051 v07769/m8055 v12949/\
    m8061;v00309/m6473;v01124/m6582 v02594/m6604;v05074/m8048 v06342/m8052 v09522/m8056 v12531/m80\
    62;v00374/m6474;v01124/m6583 v02594/m6605;v05102/m8048 v06356/m8052 v09523/m8057 v12532/m8063;\
    v00280/m6474;v01110/m6582 v02558/m6604;v05067/m8048 v06335/m8052 v09510/m8056 v12519/m8062"

/-- The block column at an offset from column 000 in row 049. -/
noncomputable def Row049From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 049 from column 000. -/
def Row049From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 49) (Row049From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row049From000Witnesses[j.val]?.getD []) (Row049From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 049 from column 000. -/
abbrev Row049From000Claim (j : Fin 69) : Prop := Row049From000Test j = true

theorem Row049From000Tail : ∀ j : Fin 20, Row049From000Claim (indexAfter (n := 69) 49 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row049From000Test (indexAfter (n := 69) 49 j))
    (by checked_rfl)

theorem Row049From000Check : ∀ j : Fin 69, 49 ≤ j.val + 0 → Row049From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 49) Row049From000Tail j hupper


theorem Row049From000OK (j : Fin 69) (hupper : 49 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 49).val] = some F ∧
      decodeFlag root block.flags[(Row049From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row049From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row049From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows048From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762 v21781 v22104 v22141 v22104 v22141 v2\
    3623 v23644 v24543 v32078 v25155 v32121 v25155 v32121 v34778 v43749;v04796 v06177 v07228 v1234\
    5;v21756 v21775 v22099 v22136 v22084 v22121 v23615 v23636 v24545 v32062 v25158 v32123 v25156 v\
    32096 v34780 v43750;v21760 v21779 v22102 v22139 v22095 v22132 v23621 v23642 v24547 v32073 v251\
    61 v32114 v25163 v32109 v34782 v43754;v24483 v25766 v24766 v25901 v27468 v28351 v33112 v33154 \
    v24888 v32633 v25364 v32699 v28535 v38290 v35251 v43923;v24503 v25775 v24779 v25912 v27491 v28\
    356 v33115 v33157 v24908 v32638 v25384 v32704 v28558 v38319 v35264 v43943;v24502 v25771 v2477\
    6 v25911 v27490 v28360 v33117 v33159 v24905 v32594 v25376 v32660 v28557 v38318 v35261 v43942;v\
    24501 v25780 v24773 v25910 v27489 v28366 v33118 v33160 v24903 v32636 v25380 v32702 v28552 v383\
    17 v35258 v43941;v24496 v25778 v24774 v25906 v27476 v28330 v33094 v33136 v24904 v32637 v25381 \
    v32703 v28544 v38300 v35259 v43932;v24504 v25781 v24777 v25913 v27494 v28345 v33102 v33144 v24\
    907 v32603 v25383 v32669 v28559 v38321 v35262 v43944;v01978;v05102 v06356 v09523 v12532;v2179\
    8 v21819 v22177 v22222 v22176 v22221 v23663 v23686 v27400 v32152 v28263 v32203 v28257 v32201 v\
    38235 v43836;v01997;v05074 v06342 v09522 v12531;v21798 v21819 v22176 v22221 v22177 v22222 v236\
    63 v23686 v27400 v32152 v28257 v32201 v28263 v32203 v38235 v43836;v01960;v05067 v06335 v09510 \
    v12519;v21797 v21818 v22175 v22220 v22175 v22220 v23662 v23685 v27398 v32151 v28256 v32200 v28\
    256 v32200 v38233 v43834"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762/m8186 v21781/m8190 v22104/m8193 \
      v22141/m8196 v22104/m8199 v22141/m8202 v23623/m8207 v23644/m8214 v24543/m8219 v32078/m82\
      22 v25155/m8226 v32121/m8230 v25155/m8233 v32121/m8236 v34778/m8241 v43749/m8248;v04796/\
      m8155 v06177/m8158 v07228/m8256 v12345/m8260;v21756/m8267 v21775/m8275 v22099/m8193 v221\
      36/m8196 v22084/m8199 v22121/m8202 v23615/m8292 v23636/m8303 v24545/m8219 v32062/m8222 v\
      25158/m8226 v32123/m8230 v25156/m8233 v32096/m8236 v34780/m8340 v43750/m8349;v21760/m826\
      7 v21779/m8275 v22102/m8193 v22139/m8196 v22095/m8199 v22132/m8202 v23621/m8293 v23642/m\
      8304 v24547/m8312 v32073/m8222 v25161/m8226 v32114/m8230 v25163/m8233 v32109/m8236 v3478\
      2/m8341 v43754/m8350;v24483/m8187 v25766/m8191 v24766/m8194 v25901/m8197 v27468/m8200 v2\
      8351/m8203 v33112/m8208 v33154/m8215 v24888/m8220 v32633/m8223 v25364/m8227 v32699/m823\
      1 v28535/m8234 v38290/m8237 v35251/m8242 v43923/m8249;v24503/m8187 v25775/m8191 v24779/m\
      8194 v25912/m8197 v27491/m8200 v28356/m8203 v33115/m8208 v33157/m8215 v24908/m8220 v3263\
      8/m8223 v25384/m8227 v32704/m8231 v28558/m8234 v38319/m8237 v35264/m8242 v43943/m8249;v2\
      4502/m8187 v25771/m8191 v24776/m8194 v25911/m8197 v27490/m8200 v28360/m8203 v33117/m820\
      8 v33159/m8215 v24905/m8220 v32594/m8223 v25376/m8228 v32660/m8231 v28557/m8234 v38318/m\
      8237 v35261/m8242 v43942/m8249;v24501/m8187 v25780/m8191 v24773/m8194 v25910/m8197 v2748\
      9/m8200 v28366/m8203 v33118/m8208 v33160/m8215 v24903/m8220 v32636/m8223 v25380/m8227 v3\
      2702/m8231 v28552/m8234 v38317/m8237 v35258/m8242 v43941/m8249;v24496/m8187 v25778/m819\
      1 v24774/m8194 v25906/m8197 v27476/m8200 v28330/m8203 v33094/m8209 v33136/m8216 v24904/m\
      8220 v32637/m8223 v25381/m8227 v32703/m8231 v28544/m8234 v38300/m8237 v35259/m8243 v4393\
      2/m8250;v24504/m8187 v25781/m8191 v24777/m8194 v25913/m8197 v27494/m8200 v28345/m8203 v3\
      3102/m8209 v33144/m8216 v24907/m8220 v32603/m8223 v25383/m8227 v32669/m8231 v28559/m823\
      4 v38321/m8237 v35262/m8243 v43944/m8250;v01978/m7627;v05102/m8156 v06356/m8159 v09523/m\
      8257 v12532/m8261;v21798/m8272 v21819/m8278 v22177/m8195 v22222/m8198 v22176/m8201 v2222\
      1/m8204 v23663/m8210 v23686/m8309 v27400/m8315 v32152/m8224 v28263/m8229 v32203/m8232 v2\
      8257/m8235 v32201/m8238 v38235/m8244 v43836/m8356;v01997/m7648;v05074/m8156 v06342/m815\
      9 v09522/m8178 v12531/m8184;v21798/m8188 v21819/m8192 v22176/m8195 v22221/m8198 v22177/m\
      8201 v22222/m8204 v23663/m8211 v23686/m8217 v27400/m8221 v32152/m8225 v28257/m8229 v3220\
      1/m8232 v28263/m8235 v32203/m8238 v38235/m8245 v43836/m8251;v01960/m7648;v05067/m8156 v0\
      6335/m8159 v09510/m8178 v12519/m8184;v21797/m8188 v21818/m8192 v22175/m8195 v22220/m819\
      8 v22175/m8201 v22220/m8204 v23662/m8210 v23685/m8217 v27398/m8221 v32151/m8224 v28256/m\
      8229 v32200/m8232 v28256/m8235 v32200/m8238 v38233/m8244 v43834/m8251"

/-- The block column at an offset from column 000 in row 050. -/
noncomputable def Row050From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 050 from column 000. -/
def Row050From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 50) (Row050From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row050From000Witnesses[j.val]?.getD []) (Row050From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 050 from column 000. -/
abbrev Row050From000Claim (j : Fin 69) : Prop := Row050From000Test j = true

theorem Row050From000Tail : ∀ j : Fin 19, Row050From000Claim (indexAfter (n := 69) 50 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row050From000Test (indexAfter (n := 69) 50 j))
    (by checked_rfl)

theorem Row050From000Check : ∀ j : Fin 69, 50 ≤ j.val + 0 → Row050From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 50) Row050From000Tail j hupper


theorem Row050From000OK (j : Fin 69) (hupper : 50 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 50).val] = some F ∧
      decodeFlag root block.flags[(Row050From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row050From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row050From000Check j hupper)



/-- The pattern keys and flag relabelings for row 051 starting at column 000. -/
noncomputable def Row051From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00960 v02456;v04765 v06096 v07253 v12381;v\
    04823 v06152 v07265 v12405;v05512 v09626 v07725 v12839;v05631 v09687 v07817 v12904;v05624 v096\
    80 v07796 v12897;v05589 v09674 v07757 v12890;v05554 v09632 v07789 v12883;v05638 v09694 v07810 \
    v12918;v00333;v01187 v02649;v05116 v06370 v09543 v12552;v00427;v01221 v02683;v05165 v06391 v09\
    555 v12562;v00339;v01145 v02573;v05081 v06349 v09515 v12524"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00960/m6576 v02456/m6666;v04765/m7654 v060\
    96/m7656 v07253/m8012 v12381/m8013;v04823/m7654 v06152/m7656 v07265/m7660 v12405/m7664;v05512/\
    m7320 v09626/m8050 v07725/m7326 v12839/m8060;v05631/m7320 v09687/m8050 v07817/m7326 v12904/m80\
    60;v05624/m7320 v09680/m8050 v07796/m7326 v12897/m8060;v05589/m7320 v09674/m8051 v07757/m7326 \
    v12890/m8060;v05554/m7320 v09632/m8051 v07789/m8055 v12883/m8061;v05638/m7320 v09694/m8050 v07\
    810/m7326 v12918/m8060;v00333/m6473;v01187/m6582 v02649/m6604;v05116/m8048 v06370/m8052 v09543\
    /m8056 v12552/m8062;v00427/m6473;v01221/m6583 v02683/m6604;v05165/m8048 v06391/m8052 v09555/m8\
    056 v12562/m8062;v00339/m6474;v01145/m6582 v02573/m6604;v05081/m8048 v06349/m8052 v09515/m805\
    6 v12524/m8062"

/-- The block column at an offset from column 000 in row 051. -/
noncomputable def Row051From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 051 from column 000. -/
def Row051From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 51) (Row051From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row051From000Witnesses[j.val]?.getD []) (Row051From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 051 from column 000. -/
abbrev Row051From000Claim (j : Fin 69) : Prop := Row051From000Test j = true

theorem Row051From000Tail : ∀ j : Fin 18, Row051From000Claim (indexAfter (n := 69) 51 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row051From000Test (indexAfter (n := 69) 51 j))
    (by checked_rfl)

theorem Row051From000Check : ∀ j : Fin 69, 51 ≤ j.val + 0 → Row051From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 51) Row051From000Tail j hupper


theorem Row051From000OK (j : Fin 69) (hupper : 51 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 51).val] = some F ∧
      decodeFlag root block.flags[(Row051From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row051From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row051From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows048From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21754 v21773 v22082 v22119 v22082 v22119 \
    v23613 v23634 v24550 v32063 v25165 v32097 v25165 v32097 v34785 v43757;v21755 v21774 v22083 v22\
    120 v22093 v22130 v23614 v23635 v24552 v32060 v25168 v32094 v25176 v32110 v34788 v43761;v2448\
    1 v25741 v24757 v25869 v27467 v28349 v33091 v33133 v24887 v32617 v25363 v32683 v28536 v38289 v\
    35252 v43922;v24492 v25743 v24764 v25873 v27485 v28354 v33092 v33134 v24901 v32620 v25378 v326\
    86 v28565 v38311 v35273 v43934;v24491 v25742 v24761 v25872 v27484 v28358 v33093 v33135 v24898 \
    v32590 v25375 v32656 v28564 v38310 v35268 v43933;v24490 v25745 v24758 v25871 v27483 v28363 v33\
    094 v33136 v24896 v32618 v25373 v32684 v28553 v38309 v35259 v43932;v24489 v25744 v24759 v2587\
    0 v27475 v28328 v33088 v33130 v24897 v32619 v25374 v32685 v28545 v38299 v35266 v43931;v24493 v\
    25746 v24762 v25874 v27488 v28343 v33089 v33131 v24900 v32599 v25377 v32665 v28566 v38313 v352\
    70 v43936;v01867;v05186 v06251 v09544 v12553;v21791 v21812 v22152 v22197 v22169 v22214 v23654 \
    v23677 v27404 v32136 v28278 v32173 v28266 v32205 v38239 v43841;v01888;v05123 v06237 v09556 v12\
    563;v21790 v21811 v22151 v22196 v22170 v22215 v23653 v23676 v27406 v32134 v28269 v32171 v2827\
    5 v32208 v38241 v43843;v01870;v05088 v06230 v09516 v12525;v21789 v21810 v22150 v22195 v22168 v\
    22213 v23652 v23675 v27399 v32133 v28262 v32170 v28258 v32202 v38234 v43835"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21754/m8014 v21773/m8015 v22082/m8016 v22\
    119/m8017 v22082/m8018 v22119/m8019 v23613/m8020 v23634/m8021 v24550/m8022 v32063/m8023 v25165\
    /m8024 v32097/m8025 v25165/m8026 v32097/m8027 v34785/m8029 v43757/m8030;v21755/m8014 v21774/m8\
    015 v22083/m8016 v22120/m8017 v22093/m8018 v22130/m8019 v23614/m8291 v23635/m8302 v24552/m821\
    8 v32060/m8317 v25168/m8024 v32094/m8025 v25176/m8026 v32110/m8027 v34788/m8339 v43761/m8348;v\
    24481/m8187 v25741/m8191 v24757/m8194 v25869/m8197 v27467/m8200 v28349/m8203 v33091/m8208 v331\
    33/m8215 v24887/m8220 v32617/m8223 v25363/m8227 v32683/m8231 v28536/m8234 v38289/m8237 v35252/\
    m8242 v43922/m8249;v24492/m8187 v25743/m8191 v24764/m8194 v25873/m8197 v27485/m8200 v28354/m82\
    03 v33092/m8208 v33134/m8215 v24901/m8220 v32620/m8223 v25378/m8227 v32686/m8231 v28565/m8234 \
    v38311/m8237 v35273/m8242 v43934/m8249;v24491/m8187 v25742/m8191 v24761/m8194 v25872/m8197 v27\
    484/m8200 v28358/m8203 v33093/m8208 v33135/m8215 v24898/m8220 v32590/m8223 v25375/m8227 v32656\
    /m8231 v28564/m8234 v38310/m8237 v35268/m8242 v43933/m8249;v24490/m8187 v25745/m8191 v24758/m8\
    194 v25871/m8197 v27483/m8200 v28363/m8203 v33094/m8208 v33136/m8215 v24896/m8220 v32618/m822\
    3 v25373/m8227 v32684/m8231 v28553/m8234 v38309/m8237 v35259/m8242 v43932/m8249;v24489/m8187 v\
    25744/m8191 v24759/m8194 v25870/m8197 v27475/m8200 v28328/m8203 v33088/m8208 v33130/m8215 v248\
    97/m8220 v32619/m8223 v25374/m8227 v32685/m8231 v28545/m8234 v38299/m8237 v35266/m8242 v43931/\
    m8249;v24493/m8187 v25746/m8191 v24762/m8194 v25874/m8197 v27488/m8200 v28343/m8203 v33089/m82\
    08 v33131/m8215 v24900/m8220 v32599/m8223 v25377/m8227 v32665/m8231 v28566/m8234 v38313/m8237 \
    v35270/m8242 v43936/m8249;v01867/m7627;v05186/m8156 v06251/m8159 v09544/m8257 v12553/m8261;v21\
    791/m8188 v21812/m8192 v22152/m8195 v22197/m8198 v22169/m8201 v22214/m8204 v23654/m8211 v23677\
    /m8217 v27404/m8315 v32136/m8225 v28278/m8229 v32173/m8232 v28266/m8235 v32205/m8238 v38239/m8\
    244 v43841/m8356;v01888/m7627;v05123/m8156 v06237/m8159 v09556/m8257 v12563/m8261;v21790/m818\
    8 v21811/m8192 v22151/m8195 v22196/m8198 v22170/m8201 v22215/m8204 v23653/m8211 v23676/m8217 v\
    27406/m8315 v32134/m8225 v28269/m8229 v32171/m8232 v28275/m8235 v32208/m8238 v38241/m8244 v438\
    43/m8356;v01870/m7648;v05088/m8156 v06230/m8159 v09516/m8257 v12525/m8261;v21789/m8188 v21810/\
    m8192 v22150/m8195 v22195/m8198 v22168/m8201 v22213/m8204 v23652/m8211 v23675/m8217 v27399/m83\
    15 v32133/m8225 v28262/m8229 v32170/m8232 v28258/m8235 v32202/m8238 v38234/m8244 v43835/m8356"

/-- The block column at an offset from column 000 in row 052. -/
noncomputable def Row052From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 052 from column 000. -/
def Row052From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 52) (Row052From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row052From000Witnesses[j.val]?.getD []) (Row052From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 052 from column 000. -/
abbrev Row052From000Claim (j : Fin 69) : Prop := Row052From000Test j = true

theorem Row052From000Tail : ∀ j : Fin 17, Row052From000Claim (indexAfter (n := 69) 52 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row052From000Test (indexAfter (n := 69) 52 j))
    (by checked_rfl)

theorem Row052From000Check : ∀ j : Fin 69, 52 ≤ j.val + 0 → Row052From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 52) Row052From000Tail j hupper


theorem Row052From000OK (j : Fin 69) (hupper : 52 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 52).val] = some F ∧
      decodeFlag root block.flags[(Row052From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row052From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row052From000Check j hupper)



/-- The pattern keys and flag relabelings for row 053 starting at column 000. -/
noncomputable def Row053From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21759 v21778 v22094 v22131 v22094 v2213\
    1 v23620 v23641 v24559 v32071 v25188 v32107 v25188 v32107 v34796 v43773;v24487 v25756 v24771 v\
    25893 v27472 v28350 v33105 v33147 v24894 v32628 v25371 v32694 v28539 v38297 v35256 v43929;v245\
    12 v25758 v24799 v25897 v27502 v28355 v33106 v33148 v24929 v32631 v25391 v32697 v28580 v38337 \
    v35290 v43958;v24509 v25757 v24793 v25896 v27498 v28359 v33107 v33149 v24920 v32592 v25378 v32\
    658 v28579 v38331 v35281 v43953;v24505 v25760 v24778 v25895 v27493 v28365 v33108 v33150 v2490\
    9 v32629 v25385 v32695 v28556 v38324 v35263 v43947;v24500 v25759 v24784 v25894 v27480 v28329 v\
    33090 v33132 v24915 v32630 v25389 v32696 v28548 v38307 v35272 v43940;v24514 v25761 v24796 v258\
    98 v27508 v28344 v33098 v33140 v24927 v32601 v25388 v32667 v28581 v38346 v35286 v43964;v01920;\
    v05200 v06328 v09596 v12585;v21796 v21817 v22165 v22210 v22173 v22218 v23661 v23684 v27413 v32\
    147 v28280 v32188 v28268 v32192 v38249 v43852;v01941;v05130 v06314 v09588 v12580;v21795 v2181\
    6 v22164 v22209 v22174 v22219 v23660 v23683 v27414 v32146 v28271 v32186 v28276 v32194 v38248 v\
    43851;v01923;v05095 v06307 v09529 v12541;v21794 v21815 v22163 v22208 v22172 v22217 v23659 v236\
    82 v27402 v32145 v28264 v32185 v28261 v32191 v38237 v43838"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21759/m8014 v21778/m8015 v22094/m80\
      16 v22131/m8017 v22094/m8018 v22131/m8019 v23620/m8020 v23641/m8021 v24559/m8022 v32071/\
      m8023 v25188/m8024 v32107/m8025 v25188/m8026 v32107/m8027 v34796/m8029 v43773/m8030;v244\
      87/m8187 v25756/m8191 v24771/m8194 v25893/m8197 v27472/m8200 v28350/m8203 v33105/m8208 v\
      33147/m8215 v24894/m8220 v32628/m8223 v25371/m8227 v32694/m8231 v28539/m8234 v38297/m823\
      7 v35256/m8242 v43929/m8249;v24512/m8187 v25758/m8191 v24799/m8194 v25897/m8197 v27502/m\
      8200 v28355/m8203 v33106/m8208 v33148/m8215 v24929/m8220 v32631/m8223 v25391/m8227 v3269\
      7/m8231 v28580/m8234 v38337/m8237 v35290/m8242 v43958/m8249;v24509/m8187 v25757/m8191 v2\
      4793/m8194 v25896/m8197 v27498/m8200 v28359/m8203 v33107/m8208 v33149/m8215 v24920/m822\
      0 v32592/m8223 v25378/m8228 v32658/m8231 v28579/m8234 v38331/m8237 v35281/m8242 v43953/m\
      8249;v24505/m8187 v25760/m8191 v24778/m8194 v25895/m8197 v27493/m8200 v28365/m8203 v3310\
      8/m8208 v33150/m8215 v24909/m8220 v32629/m8223 v25385/m8227 v32695/m8231 v28556/m8234 v3\
      8324/m8237 v35263/m8242 v43947/m8249;v24500/m8187 v25759/m8191 v24784/m8194 v25894/m819\
      7 v27480/m8200 v28329/m8203 v33090/m8209 v33132/m8216 v24915/m8220 v32630/m8223 v25389/m\
      8227 v32696/m8231 v28548/m8234 v38307/m8237 v35272/m8243 v43940/m8250;v24514/m8187 v2576\
      1/m8191 v24796/m8194 v25898/m8197 v27508/m8200 v28344/m8203 v33098/m8209 v33140/m8216 v2\
      4927/m8220 v32601/m8223 v25388/m8228 v32667/m8231 v28581/m8234 v38346/m8237 v35286/m824\
      3 v43964/m8250;v01920/m7627;v05200/m8156 v06328/m8159 v09596/m8257 v12585/m8261;v21796/m\
      8188 v21817/m8192 v22165/m8195 v22210/m8198 v22173/m8201 v22218/m8204 v23661/m8211 v2368\
      4/m8217 v27413/m8315 v32147/m8225 v28280/m8229 v32188/m8232 v28268/m8235 v32192/m8238 v3\
      8249/m8244 v43852/m8356;v01941/m7627;v05130/m8156 v06314/m8159 v09588/m8178 v12580/m8184\
      \x3bv21795/m8188 v21816/m8192 v22164/m8195 v22209/m8198 v22174/m8201 v22219/m8204 v23660\
      /m8211 v23683/m8217 v27414/m8221 v32146/m8225 v28271/m8229 v32186/m8232 v28276/m8333 v32\
      194/m8238 v38248/m8245 v43851/m8251;v01923/m7648;v05095/m8156 v06307/m8159 v09529/m8178 \
      v12541/m8184;v21794/m8188 v21815/m8192 v22163/m8195 v22208/m8198 v22172/m8201 v22217/m82\
      04 v23659/m8211 v23682/m8217 v27402/m8315 v32145/m8225 v28264/m8229 v32185/m8232 v28261/\
      m8235 v32191/m8238 v38237/m8245 v43838/m8251"

/-- The block column at an offset from column 000 in row 053. -/
noncomputable def Row053From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 053 from column 000. -/
def Row053From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 53) (Row053From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row053From000Witnesses[j.val]?.getD []) (Row053From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 053 from column 000. -/
abbrev Row053From000Claim (j : Fin 69) : Prop := Row053From000Test j = true

theorem Row053From000Tail : ∀ j : Fin 16, Row053From000Claim (indexAfter (n := 69) 53 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row053From000Test (indexAfter (n := 69) 53 j))
    (by checked_rfl)

theorem Row053From000Check : ∀ j : Fin 69, 53 ≤ j.val + 0 → Row053From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 53) Row053From000Tail j hupper


theorem Row053From000OK (j : Fin 69) (hupper : 53 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 53).val] = some F ∧
      decodeFlag root block.flags[(Row053From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row053From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row053From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows048From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24869 v27302 v27782 v29203 v27782 v2920\
    3 v35757 v35998 v27302 v37225 v29203 v38911 v29203 v38911 v35998 v44314;v24871 v27304 v27785 v\
    29205 v27785 v29205 v35758 v35999 v27306 v37227 v29212 v38914 v29212 v38914 v36004 v44316;v248\
    70 v27303 v27783 v29204 v27784 v29206 v35759 v36000 v27305 v37226 v29207 v38912 v29211 v38913 \
    v36002 v44315;v24871 v27306 v27785 v29212 v27785 v29212 v35758 v36004 v27304 v37227 v29205 v38\
    914 v29205 v38914 v35999 v44316;v24870 v27305 v27784 v29211 v27783 v29207 v35759 v36002 v2730\
    3 v37226 v29206 v38913 v29204 v38912 v36000 v44315;v24872 v27308 v27787 v29213 v27787 v29210 v\
    35760 v36003 v27308 v37229 v29210 v38917 v29213 v38917 v36003 v44318;v02553;v08297 v10375 v103\
    75 v14653;v25969 v26085 v28463 v28573 v26085 v26303 v33329 v33367 v28463 v33329 v37220 v40986 \
    v28573 v33367 v40986 v45126;v02587;v08247 v10361 v10388 v14657;v25971 v26087 v28458 v28568 v26\
    089 v26305 v33330 v33368 v28467 v33332 v37214 v40978 v28577 v33370 v40987 v45127;v02587;v0824\
    7 v10388 v10361 v14657;v25971 v26089 v28467 v28577 v26087 v26305 v33332 v33370 v28458 v33330 v\
    37214 v40987 v28568 v33368 v40978 v45127"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24869/m8271 v27302/m8276 v27782/m8281 v\
    29203/m8283 v27782/m8286 v29203/m8288 v35757/m8294 v35998/m8305 v27302/m8314 v37225/m8321 v292\
    03/m8324 v38911/m8329 v29203/m8332 v38911/m8336 v35998/m8342 v44314/m8353;v24871/m8269 v27304/\
    m8276 v27785/m8280 v29205/m8283 v27785/m8285 v29205/m8288 v35758/m8294 v35999/m8305 v27306/m83\
    14 v37227/m8319 v29212/m8324 v38914/m8328 v29212/m8332 v38914/m8335 v36004/m8342 v44316/m8351;\
    v24870/m8268 v27303/m8276 v27783/m8280 v29204/m8283 v27784/m8285 v29206/m8288 v35759/m8295 v36\
    000/m8306 v27305/m8313 v37226/m8318 v29207/m8324 v38912/m8328 v29211/m8332 v38913/m8335 v36002\
    /m8343 v44315/m8352;v24871/m8271 v27306/m8276 v27785/m8281 v29212/m8283 v27785/m8286 v29212/m8\
    288 v35758/m8298 v36004/m8305 v27304/m8314 v37227/m8321 v29205/m8324 v38914/m8329 v29205/m833\
    2 v38914/m8336 v35999/m8342 v44316/m8353;v24870/m8271 v27305/m8277 v27784/m8281 v29211/m8283 v\
    27783/m8286 v29207/m8288 v35759/m8299 v36002/m8307 v27303/m8314 v37226/m8321 v29206/m8324 v389\
    13/m8329 v29204/m8332 v38912/m8336 v36000/m8344 v44315/m8354;v24872/m8270 v27308/m8277 v27787/\
    m8281 v29213/m8283 v27787/m8285 v29210/m8288 v35760/m8297 v36003/m8308 v27308/m8313 v37229/m83\
    20 v29210/m8324 v38917/m8329 v29213/m8332 v38917/m8335 v36003/m8345 v44318/m8355;v02553/m6596;\
    v08297/m8253 v10375/m8254 v10375/m8258 v14653/m8263;v25969/m8274 v26085/m8279 v28463/m8282 v28\
    573/m8284 v26085/m8287 v26303/m8290 v33329/m8300 v33367/m8310 v28463/m8316 v33329/m8322 v37220\
    /m8326 v40986/m8330 v28573/m8334 v33367/m8337 v40986/m8346 v45126/m8358;v02587/m6595;v08247/m8\
    252 v10361/m8254 v10388/m8259 v14657/m8262;v25971/m8273 v26087/m8279 v28458/m8282 v28568/m828\
    4 v26089/m8287 v26305/m8289 v33330/m8300 v33368/m8311 v28467/m8316 v33332/m8322 v37214/m8325 v\
    40978/m8330 v28577/m8334 v33370/m8337 v40987/m8346 v45127/m8357;v02587/m6596;v08247/m8253 v103\
    88/m8255 v10361/m8258 v14657/m8265;v25971/m8274 v26089/m8279 v28467/m8282 v28577/m8284 v26087/\
    m8287 v26305/m8290 v33332/m8300 v33370/m8310 v28458/m8316 v33330/m8322 v37214/m8327 v40987/m83\
    30 v28568/m8334 v33368/m8338 v40978/m8346 v45127/m8360"

/-- The block column at an offset from column 000 in row 054. -/
noncomputable def Row054From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 054 from column 000. -/
def Row054From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 54) (Row054From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row054From000Witnesses[j.val]?.getD []) (Row054From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 054 from column 000. -/
abbrev Row054From000Claim (j : Fin 69) : Prop := Row054From000Test j = true

theorem Row054From000Tail : ∀ j : Fin 15, Row054From000Claim (indexAfter (n := 69) 54 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row054From000Test (indexAfter (n := 69) 54 j))
    (by checked_rfl)

theorem Row054From000Check : ∀ j : Fin 69, 54 ≤ j.val + 0 → Row054From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 54) Row054From000Tail j hupper


theorem Row054From000OK (j : Fin 69) (hupper : 54 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 54).val] = some F ∧
      decodeFlag root block.flags[(Row054From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row054From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row054From000Check j hupper)



/-- The pattern keys and flag relabelings for row 055 starting at column 000. -/
noncomputable def Row055From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881 v27318 v27804 v29224 v27804 v292\
    24 v35761 v36005 v27329 v37240 v29266 v38938 v29266 v38938 v36032 v44328;v24875 v27311 v27790 \
    v29215 v27798 v29225 v35762 v36006 v27325 v37232 v29246 v38920 v29264 v38930 v36026 v44321;v24\
    882 v27320 v27805 v29231 v27805 v29231 v35765 v36010 v27320 v37241 v29231 v38939 v29231 v3893\
    9 v36010 v44329;v24878 v27319 v27800 v29230 v27793 v29226 v35763 v36008 v27314 v37235 v29239 v\
    38932 v29222 v38923 v36017 v44323;v24883 v27322 v27808 v29232 v27807 v29229 v35764 v36009 v273\
    31 v37243 v29261 v38943 v29267 v38942 v36031 v44331;v02587;v08247 v10361 v10388 v14657;v25971 \
    v26087 v28458 v28568 v26089 v26305 v33330 v33368 v28467 v33332 v37214 v40978 v28577 v33370 v40\
    987 v45127;v02718;v08228 v10355 v10374 v14650;v25978 v26096 v28457 v28567 v26103 v26312 v3332\
    9 v33367 v28477 v33335 v37205 v40976 v28587 v33373 v40986 v45126;v02739;v08235 v10360 v10360 v\
    14655;v25979 v26098 v28462 v28572 v26098 v26313 v33332 v33370 v28462 v33332 v37206 v40978 v285\
    72 v33370 v40978 v45127"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881/m8269 v27318/m8276 v27804/m\
      8280 v29224/m8283 v27804/m8285 v29224/m8288 v35761/m8294 v36005/m8305 v27329/m8314 v3724\
      0/m8319 v29266/m8324 v38938/m8328 v29266/m8332 v38938/m8335 v36032/m8342 v44328/m8351;v2\
      4875/m8268 v27311/m8276 v27790/m8280 v29215/m8283 v27798/m8285 v29225/m8288 v35762/m829\
      5 v36006/m8306 v27325/m8313 v37232/m8318 v29246/m8324 v38920/m8328 v29264/m8332 v38930/m\
      8335 v36026/m8343 v44321/m8352;v24882/m8271 v27320/m8276 v27805/m8281 v29231/m8283 v2780\
      5/m8286 v29231/m8288 v35765/m8294 v36010/m8305 v27320/m8314 v37241/m8321 v29231/m8324 v3\
      8939/m8329 v29231/m8332 v38939/m8336 v36010/m8342 v44329/m8353;v24878/m8271 v27319/m827\
      7 v27800/m8281 v29230/m8283 v27793/m8286 v29226/m8288 v35763/m8296 v36008/m8307 v27314/m\
      8314 v37235/m8321 v29239/m8324 v38932/m8329 v29222/m8332 v38923/m8336 v36017/m8344 v4432\
      3/m8354;v24883/m8269 v27322/m8277 v27808/m8280 v29232/m8283 v27807/m8285 v29229/m8288 v3\
      5764/m8297 v36009/m8308 v27331/m8313 v37243/m8319 v29261/m8324 v38943/m8328 v29267/m833\
      2 v38942/m8335 v36031/m8345 v44331/m8352;v02587/m6595;v08247/m8252 v10361/m8254 v10388/m\
      8259 v14657/m8262;v25971/m8273 v26087/m8279 v28458/m8282 v28568/m8284 v26089/m8287 v2630\
      5/m8289 v33330/m8300 v33368/m8311 v28467/m8316 v33332/m8322 v37214/m8325 v40978/m8330 v2\
      8577/m8334 v33370/m8337 v40987/m8346 v45127/m8357;v02718/m6595;v08228/m8252 v10355/m825\
      5 v10374/m8259 v14650/m8264;v25978/m8273 v26096/m8279 v28457/m8282 v28567/m8284 v26103/m\
      8287 v26312/m8289 v33329/m8301 v33367/m8311 v28477/m8316 v33335/m8322 v37205/m8325 v4097\
      6/m8330 v28587/m8334 v33373/m8338 v40986/m8347 v45126/m8359;v02739/m6596;v08235/m8253 v1\
      0360/m8255 v10360/m8259 v14655/m8266;v25979/m8274 v26098/m8279 v28462/m8282 v28572/m828\
      4 v26098/m8287 v26313/m8290 v33332/m8301 v33370/m8311 v28462/m8316 v33332/m8323 v37206/m\
      8327 v40978/m8331 v28572/m8334 v33370/m8338 v40978/m8347 v45127/m8361"

/-- The block column at an offset from column 000 in row 055. -/
noncomputable def Row055From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 055 from column 000. -/
def Row055From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 55) (Row055From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row055From000Witnesses[j.val]?.getD []) (Row055From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 055 from column 000. -/
abbrev Row055From000Claim (j : Fin 69) : Prop := Row055From000Test j = true

theorem Row055From000Tail : ∀ j : Fin 14, Row055From000Claim (indexAfter (n := 69) 55 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row055From000Test (indexAfter (n := 69) 55 j))
    (by checked_rfl)

theorem Row055From000Check : ∀ j : Fin 69, 55 ≤ j.val + 0 → Row055From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 55) Row055From000Tail j hupper


theorem Row055From000OK (j : Fin 69) (hupper : 55 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 55).val] = some F ∧
      decodeFlag root block.flags[(Row055From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row055From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row055From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows056From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874 v27310 v27789 v29216 v2778\
      9 v29216 v35767 v36012 v27324 v37231 v29245 v38919 v29245 v38919 v36024 v44320;v24878 v2\
      7314 v27800 v29239 v27793 v29222 v35763 v36017 v27319 v37235 v29230 v38932 v29226 v3892\
      3 v36008 v44323;v24876 v27312 v27799 v29238 v27791 v29217 v35768 v36014 v27312 v37233 v2\
      9238 v38931 v29217 v38921 v36014 v44322;v24879 v27316 v27803 v29240 v27795 v29220 v3577\
      0 v36016 v27328 v37237 v29260 v38936 v29247 v38926 v36025 v44326;v02566;v08302 v10382 v1\
      0295 v14664;v25970 v26086 v28464 v28574 v26088 v26304 v33331 v33369 v28437 v33312 v3722\
      1 v40981 v28547 v33350 v40974 v45121;v02642;v08254 v10368 v10294 v14663;v25974 v26092 v2\
      8459 v28569 v26101 v26308 v33331 v33369 v28441 v33314 v37213 v40977 v28551 v33352 v4097\
      4 v45121;v02676;v08261 v10393 v10289 v14671;v25976 v26094 v28471 v28581 v26097 v26310 v3\
      3334 v33372 v28436 v33311 v37212 v40983 v28546 v33349 v40972 v45120"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874/m8269 v27310/m8276 v27789/m828\
    0 v29216/m8283 v27789/m8285 v29216/m8288 v35767/m8294 v36012/m8305 v27324/m8314 v37231/m8319 v\
    29245/m8324 v38919/m8328 v29245/m8332 v38919/m8335 v36024/m8342 v44320/m8351;v24878/m8269 v273\
    14/m8277 v27800/m8280 v29239/m8283 v27793/m8285 v29222/m8288 v35763/m8298 v36017/m8305 v27319/\
    m8314 v37235/m8319 v29230/m8324 v38932/m8328 v29226/m8332 v38923/m8335 v36008/m8342 v44323/m83\
    51;v24876/m8271 v27312/m8277 v27799/m8281 v29238/m8283 v27791/m8286 v29217/m8288 v35768/m8296 \
    v36014/m8307 v27312/m8314 v37233/m8321 v29238/m8324 v38931/m8329 v29217/m8332 v38921/m8336 v36\
    014/m8344 v44322/m8354;v24879/m8269 v27316/m8277 v27803/m8280 v29240/m8283 v27795/m8285 v29220\
    /m8288 v35770/m8296 v36016/m8307 v27328/m8314 v37237/m8319 v29260/m8324 v38936/m8328 v29247/m8\
    332 v38926/m8335 v36025/m8344 v44326/m8408;v02566/m6595;v08302/m8252 v10382/m8254 v10295/m825\
    8 v14664/m8372;v25970/m8273 v26086/m8279 v28464/m8282 v28574/m8284 v26088/m8287 v26304/m8289 v\
    33331/m8300 v33369/m8310 v28437/m8316 v33312/m8323 v37221/m8397 v40981/m8330 v28547/m8334 v333\
    50/m8338 v40974/m8346 v45121/m8360;v02642/m6595;v08254/m8252 v10368/m8254 v10294/m8259 v14663/\
    m8262;v25974/m8273 v26092/m8279 v28459/m8282 v28569/m8284 v26101/m8287 v26308/m8289 v33331/m83\
    01 v33369/m8311 v28441/m8316 v33314/m8323 v37213/m8325 v40977/m8330 v28551/m8334 v33352/m8338 \
    v40974/m8347 v45121/m8361;v02676/m6595;v08261/m8253 v10393/m8255 v10289/m8259 v14671/m8266;v25\
    976/m8273 v26094/m8279 v28471/m8282 v28581/m8284 v26097/m8287 v26310/m8289 v33334/m8300 v33372\
    /m8311 v28436/m8316 v33311/m8323 v37212/m8327 v40983/m8330 v28546/m8334 v33349/m8338 v40972/m8\
    346 v45120/m8361"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 056 from column 000. -/
def Row056From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 56) (Row056From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row056From000Witnesses[j.val]?.getD []) (Row056From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 056 from column 000. -/
abbrev Row056From000Claim (j : Fin 69) : Prop := Row056From000Test j = true

theorem Row056From000Tail : ∀ j : Fin 13, Row056From000Claim (indexAfter (n := 69) 56 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row056From000Test (indexAfter (n := 69) 56 j))
    (by checked_rfl)

theorem Row056From000Check : ∀ j : Fin 69, 56 ≤ j.val + 0 → Row056From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 56) Row056From000Tail j hupper


theorem Row056From000OK (j : Fin 69) (hupper : 56 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 56).val] = some F ∧
      decodeFlag root block.flags[(Row056From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row056From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881 v27329 v27804 v29266 v27804 v2\
    9266 v35761 v36032 v27318 v37240 v29224 v38938 v29224 v38938 v36005 v44328;v24875 v27325 v2779\
    8 v29264 v27790 v29246 v35762 v36026 v27311 v37232 v29225 v38930 v29215 v38920 v36006 v44321;v\
    24883 v27331 v27807 v29267 v27808 v29261 v35764 v36031 v27322 v37243 v29229 v38942 v29232 v389\
    43 v36009 v44331;v02587;v08247 v10388 v10361 v14657;v25971 v26089 v28467 v28577 v26087 v26305 \
    v33332 v33370 v28458 v33330 v37214 v40987 v28568 v33368 v40978 v45127;v02739;v08235 v10360 v10\
    360 v14655;v25979 v26098 v28462 v28572 v26098 v26313 v33332 v33370 v28462 v33332 v37206 v4097\
    8 v28572 v33370 v40978 v45127;v02718;v08228 v10374 v10355 v14650;v25978 v26103 v28477 v28587 v\
    26096 v26312 v33335 v33373 v28457 v33329 v37205 v40986 v28567 v33367 v40976 v45126"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24881/m8271 v27329/m8276 v27804/m828\
    1 v29266/m8283 v27804/m8286 v29266/m8288 v35761/m8298 v36032/m8305 v27318/m8314 v37240/m8321 v\
    29224/m8324 v38938/m8329 v29224/m8332 v38938/m8336 v36005/m8342 v44328/m8353;v24875/m8271 v273\
    25/m8277 v27798/m8281 v29264/m8283 v27790/m8286 v29246/m8288 v35762/m8299 v36026/m8307 v27311/\
    m8314 v37232/m8321 v29225/m8324 v38930/m8329 v29215/m8332 v38920/m8336 v36006/m8344 v44321/m83\
    54;v24883/m8270 v27331/m8277 v27807/m8281 v29267/m8283 v27808/m8286 v29261/m8288 v35764/m8299 \
    v36031/m8308 v27322/m8313 v37243/m8320 v29229/m8324 v38942/m8329 v29232/m8332 v38943/m8336 v36\
    009/m8345 v44331/m8355;v02587/m6596;v08247/m8253 v10388/m8255 v10361/m8258 v14657/m8265;v25971\
    /m8274 v26089/m8279 v28467/m8282 v28577/m8284 v26087/m8287 v26305/m8290 v33332/m8300 v33370/m8\
    310 v28458/m8316 v33330/m8322 v37214/m8327 v40987/m8330 v28568/m8334 v33368/m8338 v40978/m834\
    6 v45127/m8360;v02739/m6596;v08235/m8253 v10360/m8255 v10360/m8259 v14655/m8266;v25979/m8274 v\
    26098/m8279 v28462/m8282 v28572/m8284 v26098/m8287 v26313/m8290 v33332/m8301 v33370/m8311 v284\
    62/m8316 v33332/m8323 v37206/m8327 v40978/m8331 v28572/m8334 v33370/m8338 v40978/m8347 v45127/\
    m8361;v02718/m6596;v08228/m8253 v10374/m8255 v10355/m8259 v14650/m8266;v25978/m8274 v26103/m82\
    79 v28477/m8282 v28587/m8284 v26096/m8287 v26312/m8290 v33335/m8300 v33373/m8311 v28457/m8316 \
    v33329/m8323 v37205/m8327 v40986/m8331 v28567/m8334 v33367/m8338 v40976/m8346 v45126/m8361"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 057 from column 000. -/
def Row057From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 57) (Row057From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row057From000Witnesses[j.val]?.getD []) (Row057From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 057 from column 000. -/
abbrev Row057From000Claim (j : Fin 69) : Prop := Row057From000Test j = true

theorem Row057From000Tail : ∀ j : Fin 12, Row057From000Claim (indexAfter (n := 69) 57 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row057From000Test (indexAfter (n := 69) 57 j))
    (by checked_rfl)

theorem Row057From000Check : ∀ j : Fin 69, 57 ≤ j.val + 0 → Row057From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 57) Row057From000Tail j hupper


theorem Row057From000OK (j : Fin 69) (hupper : 57 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 57).val] = some F ∧
      decodeFlag root block.flags[(Row057From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row057From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows056From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 058 starting at column 000. -/
noncomputable def Row058From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874 v27324 v27789 v29245 v27789 v\
    29245 v35767 v36024 v27310 v37231 v29216 v38919 v29216 v38919 v36012 v44320;v24879 v27328 v277\
    95 v29247 v27803 v29260 v35770 v36025 v27316 v37237 v29220 v38926 v29240 v38936 v36016 v44326;\
    v02566;v08302 v10295 v10382 v14664;v25970 v26088 v28437 v28547 v26086 v26304 v33312 v33350 v28\
    464 v33331 v37221 v40974 v28574 v33369 v40981 v45121;v02676;v08261 v10289 v10393 v14671;v2597\
    6 v26097 v28436 v28546 v26094 v26310 v33311 v33349 v28471 v33334 v37212 v40972 v28581 v33372 v\
    40983 v45120;v02642;v08254 v10294 v10368 v14663;v25974 v26101 v28441 v28551 v26092 v26308 v333\
    14 v33352 v28459 v33331 v37213 v40974 v28569 v33369 v40977 v45121"

/-- The serialization and relabeling witnesses for row 058 from column 000. -/
noncomputable def Row058From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24874/m8271 v27324/m8276 v27789/m82\
    81 v29245/m8283 v27789/m8286 v29245/m8288 v35767/m8298 v36024/m8305 v27310/m8314 v37231/m8321 \
    v29216/m8324 v38919/m8329 v29216/m8332 v38919/m8336 v36012/m8342 v44320/m8353;v24879/m8270 v27\
    328/m8276 v27795/m8281 v29247/m8283 v27803/m8286 v29260/m8288 v35770/m8388 v36025/m8306 v27316\
    /m8313 v37237/m8320 v29220/m8324 v38926/m8329 v29240/m8332 v38936/m8336 v36016/m8343 v44326/m8\
    409;v02566/m6596;v08302/m8253 v10295/m8254 v10382/m8258 v14664/m8263;v25970/m8274 v26088/m827\
    9 v28437/m8282 v28547/m8284 v26086/m8287 v26304/m8290 v33312/m8301 v33350/m8311 v28464/m8316 v\
    33331/m8322 v37221/m8326 v40974/m8330 v28574/m8334 v33369/m8337 v40981/m8346 v45121/m8410;v026\
    76/m6596;v08261/m8252 v10289/m8255 v10393/m8259 v14671/m8264;v25976/m8274 v26097/m8279 v28436/\
    m8282 v28546/m8284 v26094/m8287 v26310/m8290 v33311/m8301 v33349/m8311 v28471/m8316 v33334/m83\
    22 v37212/m8325 v40972/m8330 v28581/m8334 v33372/m8338 v40983/m8346 v45120/m8359;v02642/m6596;\
    v08254/m8253 v10294/m8255 v10368/m8258 v14663/m8265;v25974/m8274 v26101/m8279 v28441/m8282 v28\
    551/m8284 v26092/m8287 v26308/m8290 v33314/m8301 v33352/m8311 v28459/m8316 v33331/m8323 v37213\
    /m8327 v40974/m8331 v28569/m8334 v33369/m8338 v40977/m8346 v45121/m8359"

/-- The block column at an offset from column 000 in row 058. -/
noncomputable def Row058From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 058 from column 000. -/
def Row058From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 58) (Row058From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row058From000Witnesses[j.val]?.getD []) (Row058From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 058 from column 000. -/
abbrev Row058From000Claim (j : Fin 69) : Prop := Row058From000Test j = true

theorem Row058From000Tail : ∀ j : Fin 11, Row058From000Claim (indexAfter (n := 69) 58 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row058From000Test (indexAfter (n := 69) 58 j))
    (by checked_rfl)

theorem Row058From000Check : ∀ j : Fin 69, 58 ≤ j.val + 0 → Row058From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 58) Row058From000Tail j hupper


theorem Row058From000OK (j : Fin 69) (hupper : 58 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 58).val] = some F ∧
      decodeFlag root block.flags[(Row058From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row058From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row058From000Check j hupper)



/-- The pattern keys and flag relabelings for row 059 starting at column 000. -/
noncomputable def Row059From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24885 v27335 v27812 v29262 v27812 \
    v29262 v35773 v36030 v27335 v37249 v29262 v38953 v29262 v38953 v36030 v44338;v02608;v08309 v10\
    341 v10341 v14677;v25972 v26090 v28452 v28562 v26090 v26306 v33320 v33358 v28452 v33320 v3722\
    2 v40968 v28562 v33358 v40968 v45115;v02752;v08268 v10320 v10327 v14667;v25980 v26099 v28451 v\
    28561 v26104 v26314 v33319 v33357 v28456 v33322 v37211 v40964 v28566 v33360 v40966 v45114;v027\
    52;v08268 v10327 v10320 v14667;v25980 v26104 v28456 v28566 v26099 v26314 v33322 v33360 v28451 \
    v33319 v37211 v40966 v28561 v33357 v40964 v45114"

/-- The serialization and relabeling witnesses for row 059 from column 000. -/
noncomputable def Row059From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24885/m8271 v27335/m8276 v27812/m8\
    281 v29262/m8283 v27812/m8286 v29262/m8288 v35773/m8294 v36030/m8305 v27335/m8314 v37249/m832\
    1 v29262/m8324 v38953/m8329 v29262/m8332 v38953/m8336 v36030/m8342 v44338/m8353;v02608/m6596;v\
    08309/m8253 v10341/m8255 v10341/m8259 v14677/m8373;v25972/m8274 v26090/m8279 v28452/m8282 v285\
    62/m8284 v26090/m8287 v26306/m8290 v33320/m8301 v33358/m8311 v28452/m8316 v33320/m8323 v37222/\
    m8327 v40968/m8331 v28562/m8334 v33358/m8338 v40968/m8347 v45115/m8361;v02752/m6595;v08268/m82\
    52 v10320/m8255 v10327/m8259 v14667/m8264;v25980/m8273 v26099/m8279 v28451/m8282 v28561/m8284 \
    v26104/m8287 v26314/m8289 v33319/m8301 v33357/m8311 v28456/m8316 v33322/m8323 v37211/m8325 v40\
    964/m8331 v28566/m8334 v33360/m8338 v40966/m8347 v45114/m8359;v02752/m6596;v08268/m8253 v10327\
    /m8255 v10320/m8259 v14667/m8266;v25980/m8274 v26104/m8279 v28456/m8282 v28566/m8284 v26099/m8\
    287 v26314/m8290 v33322/m8301 v33360/m8311 v28451/m8316 v33319/m8323 v37211/m8327 v40966/m833\
    1 v28561/m8334 v33357/m8338 v40964/m8347 v45114/m8361"

/-- The block column at an offset from column 000 in row 059. -/
noncomputable def Row059From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 059 from column 000. -/
def Row059From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 59) (Row059From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row059From000Witnesses[j.val]?.getD []) (Row059From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 059 from column 000. -/
abbrev Row059From000Claim (j : Fin 69) : Prop := Row059From000Test j = true

theorem Row059From000Tail : ∀ j : Fin 10, Row059From000Claim (indexAfter (n := 69) 59 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row059From000Test (indexAfter (n := 69) 59 j))
    (by checked_rfl)

theorem Row059From000Check : ∀ j : Fin 69, 59 ≤ j.val + 0 → Row059From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 59) Row059From000Tail j hupper


theorem Row059From000OK (j : Fin 69) (hupper : 59 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 59).val] = some F ∧
      decodeFlag root block.flags[(Row059From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row059From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row059From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows056From000
end
end
end

/- ENReplay.Batches.GluingBlock032.B0005 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows056From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 060 starting at column 000. -/
noncomputable def Row060From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00071;v00460;v02019;v00093;v\
      00384;v02001;v00093;v00384;v02001"

/-- The serialization and relabeling witnesses for row 060 from column 000. -/
noncomputable def Row060From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00071/m6465;v00460/m6479;v02019/m\
    8031;v00093/m6465;v00384/m6479;v02001/m8031;v00093/m6467;v00384/m6480;v02001/m8032"

/-- The block column at an offset from column 000 in row 060. -/
noncomputable def Row060From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 060 from column 000. -/
def Row060From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 60) (Row060From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row060From000Witnesses[j.val]?.getD []) (Row060From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 060 from column 000. -/
abbrev Row060From000Claim (j : Fin 69) : Prop := Row060From000Test j = true

theorem Row060From000Tail : ∀ j : Fin 9, Row060From000Claim (indexAfter (n := 69) 60 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row060From000Test (indexAfter (n := 69) 60 j))
    (by checked_rfl)

theorem Row060From000Check : ∀ j : Fin 69, 60 ≤ j.val + 0 → Row060From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 60) Row060From000Tail j hupper


theorem Row060From000OK (j : Fin 69) (hupper : 60 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 60).val] = some F ∧
      decodeFlag root block.flags[(Row060From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row060From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row060From000Check j hupper)



/-- The pattern keys and flag relabelings for row 061 starting at column 000. -/
noncomputable def Row061From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00988 v02499;v04847 v06203 v0729\
    3 v12410;v00384;v00928 v02467;v04810 v06184 v07241 v12356;v00384;v00928 v02467;v04810 v06184 v\
    07241 v12356"

/-- The serialization and relabeling witnesses for row 061 from column 000. -/
noncomputable def Row061From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00988/m6654 v02499/m6708;v04847/\
    m8072 v06203/m8081 v07293/m8368 v12410/m8370;v00384/m6479;v00928/m6654 v02467/m6708;v04810/m80\
    72 v06184/m8081 v07241/m8368 v12356/m8370;v00384/m6480;v00928/m6656 v02467/m6710;v04810/m8073 \
    v06184/m8082 v07241/m8369 v12356/m8371"

/-- The block column at an offset from column 000 in row 061. -/
noncomputable def Row061From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 061 from column 000. -/
def Row061From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 61) (Row061From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row061From000Witnesses[j.val]?.getD []) (Row061From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 061 from column 000. -/
abbrev Row061From000Claim (j : Fin 69) : Prop := Row061From000Test j = true

theorem Row061From000Tail : ∀ j : Fin 8, Row061From000Claim (indexAfter (n := 69) 61 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row061From000Test (indexAfter (n := 69) 61 j))
    (by checked_rfl)

theorem Row061From000Check : ∀ j : Fin 69, 61 ≤ j.val + 0 → Row061From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 61) Row061From000Tail j hupper


theorem Row061From000OK (j : Fin 69) (hupper : 61 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 61).val] = some F ∧
      decodeFlag root block.flags[(Row061From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row061From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row061From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows056From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 062 starting at column 000. -/
noncomputable def Row062From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21765 v21784 v22107 v22144 v221\
    07 v22144 v23626 v23647 v24561 v32081 v25189 v32127 v25189 v32127 v34798 v43763;v02001;v04810 \
    v06184 v07241 v12356;v21764 v21783 v22106 v22143 v22106 v22143 v23625 v23646 v24548 v32080 v25\
    162 v32124 v25162 v32124 v34783 v43752;v02001;v04810 v06184 v07241 v12356;v21764 v21783 v2210\
    6 v22143 v22106 v22143 v23625 v23646 v24548 v32080 v25162 v32124 v25162 v32124 v34783 v43752"

/-- The serialization and relabeling witnesses for row 062 from column 000. -/
noncomputable def Row062From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21765/m8376 v21784/m8378 v\
      22107/m8380 v22144/m8382 v22107/m8384 v22144/m8386 v23626/m8389 v23647/m8391 v24561/m839\
      3 v32081/m8395 v25189/m8398 v32127/m8400 v25189/m8402 v32127/m8404 v34798/m8406 v43763/m\
      8411;v02001/m8031;v04810/m8362 v06184/m8364 v07241/m8366 v12356/m8374;v21764/m8376 v2178\
      3/m8378 v22106/m8380 v22143/m8382 v22106/m8384 v22143/m8386 v23625/m8389 v23646/m8391 v2\
      4548/m8393 v32080/m8395 v25162/m8398 v32124/m8400 v25162/m8402 v32124/m8404 v34783/m840\
      6 v43752/m8411;v02001/m8032;v04810/m8363 v06184/m8365 v07241/m8367 v12356/m8375;v21764/m\
      8377 v21783/m8379 v22106/m8381 v22143/m8383 v22106/m8385 v22143/m8387 v23625/m8390 v2364\
      6/m8392 v24548/m8394 v32080/m8396 v25162/m8399 v32124/m8401 v25162/m8403 v32124/m8405 v3\
      4783/m8407 v43752/m8412"

/-- The block column at an offset from column 000 in row 062. -/
noncomputable def Row062From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 062 from column 000. -/
def Row062From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 62) (Row062From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row062From000Witnesses[j.val]?.getD []) (Row062From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 062 from column 000. -/
abbrev Row062From000Claim (j : Fin 69) : Prop := Row062From000Test j = true

theorem Row062From000Tail : ∀ j : Fin 7, Row062From000Claim (indexAfter (n := 69) 62 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row062From000Test (indexAfter (n := 69) 62 j))
    (by checked_rfl)

theorem Row062From000Check : ∀ j : Fin 69, 62 ≤ j.val + 0 → Row062From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 62) Row062From000Tail j hupper


theorem Row062From000OK (j : Fin 69) (hupper : 62 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 62).val] = some F ∧
      decodeFlag root block.flags[(Row062From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row062From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row062From000Check j hupper)



/-- The pattern keys and flag relabelings for row 063 starting at column 000. -/
noncomputable def Row063From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078;v00290;v01964;v00106;v00\
    318;v01982"

/-- The serialization and relabeling witnesses for row 063 from column 000. -/
noncomputable def Row063From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078/m6466;v00290/m6479;v0196\
    4/m8031;v00106/m6468;v00318/m6479;v01982/m8031"

/-- The block column at an offset from column 000 in row 063. -/
noncomputable def Row063From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 063 from column 000. -/
def Row063From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 63) (Row063From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row063From000Witnesses[j.val]?.getD []) (Row063From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 063 from column 000. -/
abbrev Row063From000Claim (j : Fin 69) : Prop := Row063From000Test j = true

theorem Row063From000Tail : ∀ j : Fin 6, Row063From000Claim (indexAfter (n := 69) 63 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row063From000Test (indexAfter (n := 69) 63 j))
    (by checked_rfl)

theorem Row063From000Check : ∀ j : Fin 69, 63 ≤ j.val + 0 → Row063From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 63) Row063From000Tail j hupper


theorem Row063From000OK (j : Fin 69) (hupper : 63 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 63).val] = some F ∧
      decodeFlag root block.flags[(Row063From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row063From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row063From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows064From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 064 starting at column 000. -/
noncomputable def Row064From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879 v02426;v04783 v06164 v0\
    7216 v12338;v00318;v00895 v02455;v04790 v06171 v07222 v12351"

/-- The serialization and relabeling witnesses for row 064 from column 000. -/
noncomputable def Row064From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879/12034/20134 v02426/1402\
    3/20341;v04783/230514/240153 v06164/231405/420135 v07216/230541/250143 v12338/150324/204351;v0\
    0318/1203/2013;v00895/12034/20134 v02455/14023/20341;v04790/230514/240153 v06171/231405/42013\
    5 v07222/230541/250143 v12351/150324/204351"

/-- The block column at an offset from column 000 in row 064. -/
noncomputable def Row064From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 064 from column 000. -/
def Row064From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 64) (Row064From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row064From000Witnesses[j.val]?.getD []) (Row064From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 064 from column 000. -/
abbrev Row064From000Claim (j : Fin 69) : Prop := Row064From000Test j = true

theorem Row064From000Tail : ∀ j : Fin 5, Row064From000Claim (indexAfter (n := 69) 64 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row064From000Test (indexAfter (n := 69) 64 j))
    (by checked_rfl)

theorem Row064From000Check : ∀ j : Fin 69, 64 ≤ j.val + 0 → Row064From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 64) Row064From000Tail j hupper


theorem Row064From000OK (j : Fin 69) (hupper : 64 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 64).val] = some F ∧
      decodeFlag root block.flags[(Row064From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row064From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row064From000Check j hupper)



/-- The pattern keys and flag relabelings for row 065 starting at column 000. -/
noncomputable def Row065From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762 v21781 v22104 v22141 v\
    22104 v22141 v23623 v23644 v24543 v32078 v25155 v32121 v25155 v32121 v34778 v43749;v01982;v047\
    90 v06171 v07222 v12351;v21763 v21782 v22105 v22142 v22105 v22142 v23624 v23645 v24544 v32079 \
    v25157 v32122 v25157 v32122 v34779 v43751"

/-- The serialization and relabeling witnesses for row 065 from column 000. -/
noncomputable def Row065From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762/3420615/3520164 v21781\
    /3420615/3520164 v22104/3420615/3520164 v22141/3420615/3520164 v22104/3421506/5320146 v22141/3\
    421506/5320146 v23623/3420516/3520146 v23644/3420516/3520146 v24543/3406152/2460153 v32078/342\
    5106/5420136 v25155/2503461/2603415 v32121/3420651/3620154 v25155/2506134/2405613 v32121/34251\
    06/5420136 v34778/3405162/2460135 v43749/1602435/2035461;v01982/23104/32014;v04790/230145/2301\
    45 v06171/231054/320154 v07222/230415/240135 v12351/150243/203541;v21763/3420615/3520164 v2178\
    2/3420615/3520164 v22105/3420615/3520164 v22142/3420615/3520164 v22105/3421506/5320146 v22142/\
    3421506/5320146 v23624/3420516/3520146 v23645/3420516/3520146 v24544/3406152/2460153 v32079/34\
    25106/5420136 v25157/2503461/2603415 v32122/3420651/3620154 v25157/2506134/2405613 v32122/3425\
    106/5420136 v34779/3405162/2460135 v43751/1602435/2035461"

/-- The block column at an offset from column 000 in row 065. -/
noncomputable def Row065From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 065 from column 000. -/
def Row065From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 65) (Row065From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row065From000Witnesses[j.val]?.getD []) (Row065From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 065 from column 000. -/
abbrev Row065From000Claim (j : Fin 69) : Prop := Row065From000Test j = true

theorem Row065From000Tail : ∀ j : Fin 4, Row065From000Claim (indexAfter (n := 69) 65 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row065From000Test (indexAfter (n := 69) 65 j))
    (by checked_rfl)

theorem Row065From000Check : ∀ j : Fin 69, 65 ≤ j.val + 0 → Row065From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 65) Row065From000Tail j hupper


theorem Row065From000OK (j : Fin 69) (hupper : 65 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 65).val] = some F ∧
      decodeFlag root block.flags[(Row065From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row065From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row065From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows064From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 066 starting at column 000. -/
noncomputable def Row066From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078;v00290;v01964"

/-- The serialization and relabeling witnesses for row 066 from column 000. -/
noncomputable def Row066From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078/201/120;v00290/2103/2\
    103;v01964/32104/32104"

/-- The block column at an offset from column 000 in row 066. -/
noncomputable def Row066From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 066 from column 000. -/
def Row066From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 66) (Row066From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row066From000Witnesses[j.val]?.getD []) (Row066From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 066 from column 000. -/
abbrev Row066From000Claim (j : Fin 69) : Prop := Row066From000Test j = true

theorem Row066From000Tail : ∀ j : Fin 3, Row066From000Claim (indexAfter (n := 69) 66 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row066From000Test (indexAfter (n := 69) 66 j))
    (by checked_rfl)

theorem Row066From000Check : ∀ j : Fin 69, 66 ≤ j.val + 0 → Row066From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 66) Row066From000Tail j hupper


theorem Row066From000OK (j : Fin 69) (hupper : 66 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 66).val] = some F ∧
      decodeFlag root block.flags[(Row066From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row066From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row066From000Check j hupper)



/-- The pattern keys and flag relabelings for row 067 starting at column 000. -/
noncomputable def Row067From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879 v02426;v04783 v0616\
    4 v07216 v12338"

/-- The serialization and relabeling witnesses for row 067 from column 000. -/
noncomputable def Row067From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879/21034/21034 v02426/4\
    1023/21340;v04783/320514/241053 v06164/321405/421035 v07216/320541/251043 v12338/510324/214350"

/-- The block column at an offset from column 000 in row 067. -/
noncomputable def Row067From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 067 from column 000. -/
def Row067From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 67) (Row067From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row067From000Witnesses[j.val]?.getD []) (Row067From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 067 from column 000. -/
abbrev Row067From000Claim (j : Fin 69) : Prop := Row067From000Test j = true

theorem Row067From000Tail : ∀ j : Fin 2, Row067From000Claim (indexAfter (n := 69) 67 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row067From000Test (indexAfter (n := 69) 67 j))
    (by checked_rfl)

theorem Row067From000Check : ∀ j : Fin 69, 67 ≤ j.val + 0 → Row067From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 67) Row067From000Tail j hupper


theorem Row067From000OK (j : Fin 69) (hupper : 67 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 67).val] = some F ∧
      decodeFlag root block.flags[(Row067From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row067From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row067From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block032.Rows064From000

open EN.Certificate.ReplayGluingRows.Block032



/-- The pattern keys and flag relabelings for row 068 starting at column 000. -/
noncomputable def Row068From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762 v21781 v22104 v2214\
    1 v22104 v22141 v23623 v23644 v24543 v32078 v25155 v32121 v25155 v32121 v34778 v43749"

/-- The serialization and relabeling witnesses for row 068 from column 000. -/
noncomputable def Row068From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762/4320615/3521064 v21\
    781/4320615/3521064 v22104/4320615/3521064 v22141/4320615/3521064 v22104/4321506/5321046 v2214\
    1/4321506/5321046 v23623/4320516/3521046 v23644/4320516/3521046 v24543/4306152/2461053 v32078/\
    4325106/5421036 v25155/5203461/2613405 v32121/4320651/3621054 v25155/5206134/2415603 v32121/43\
    25106/5421036 v34778/4305162/2461035 v43749/6102435/2135460"

/-- The block column at an offset from column 000 in row 068. -/
noncomputable def Row068From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 068 from column 000. -/
def Row068From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 68) (Row068From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row068From000Witnesses[j.val]?.getD []) (Row068From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 068 from column 000. -/
abbrev Row068From000Claim (j : Fin 69) : Prop := Row068From000Test j = true

theorem Row068From000Tail : ∀ j : Fin 1, Row068From000Claim (indexAfter (n := 69) 68 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row068From000Test (indexAfter (n := 69) 68 j))
    (by checked_rfl)

theorem Row068From000Check : ∀ j : Fin 69, 68 ≤ j.val + 0 → Row068From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 68) Row068From000Tail j hupper


theorem Row068From000OK (j : Fin 69) (hupper : 68 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 68).val] = some F ∧
      decodeFlag root block.flags[(Row068From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row068From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row068From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block032.Rows064From000
end
end
end
