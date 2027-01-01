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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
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
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P002
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P006
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock021.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows032From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00875 v01911;v03833 v04839 v04839 v07214;v00199;v00801 v0\
    1858;v03810 v04775 v04775 v07154;v00859 v01931;v03828 v04808 v04827 v07188;v01252 v02158;v0406\
    7 v05394 v06141 v08766;v01155 v02079;v03997 v05254 v06085 v08675;v01197 v02074;v04061 v05380 v\
    06116 v08724;v01237 v02174;v04022 v05296 v06154 v08780;v04049 v05359 v06148 v08787;v01429 v027\
    83;v04121 v05685 v07280 v10050;v01350 v02716;v04091 v05580 v07262 v09945;v01445 v02710;v04126 \
    v05664 v07285 v10043"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00875/m253 v01911/m281;v03833/m2623 v04839/m2635 v04839/m\
    2645 v07214/m2654;v00199/m12;v00801/m253 v01858/m281;v03810/m2623 v04775/m2635 v04775/m2645 v0\
    7154/m2654;v00859/m254 v01931/m282;v03828/m2624 v04808/m2636 v04827/m2645 v07188/m2654;v01252/\
    m255 v02158/m284;v04067/m2626 v05394/m2638 v06141/m2647 v08766/m2657;v01155/m255 v02079/m283;v\
    03997/m2626 v05254/m2638 v06085/m2647 v08675/m2657;v01197/m255 v02074/m284;v04061/m2626 v05380\
    /m2638 v06116/m2647 v08724/m2657;v01237/m256 v02174/m284;v04022/m2626 v05296/m2638 v06154/m264\
    7 v08780/m2657;v04049/m2627 v05359/m2638 v06148/m2648 v08787/m2657;v01429/m259 v02783/m290;v04\
    121/m2632 v05685/m2643 v07280/m2650 v10050/m2660;v01350/m259 v02716/m291;v04091/m2632 v05580/m\
    2643 v07262/m2650 v09945/m2660;v01445/m259 v02710/m290;v04126/m2632 v05664/m2643 v07285/m2650 \
    v10043/m2660"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15947 v16200 v16200 v16814 v16200 v16814 v24136 v24542 v\
    16200 v24136 v16814 v24542 v16814 v24542 v24542 v34699;v00801;v03810 v04775 v04775 v07154;v159\
    43 v16189 v16189 v16801 v16189 v16801 v24133 v24529 v16189 v24133 v16801 v24529 v16801 v24529 \
    v24529 v34694;v03828 v04808 v04808 v07128;v15946 v16194 v16198 v16807 v16194 v16796 v24137 v24\
    524 v16198 v24137 v16810 v24535 v16807 v24524 v24535 v34691;v04067 v05394 v05394 v07563;v1599\
    0 v16330 v16770 v18194 v16330 v17110 v24190 v24853 v16770 v24190 v19417 v26561 v18194 v24853 v\
    26561 v34904;v03997 v05254 v05254 v07527;v15979 v16309 v16749 v18161 v16309 v17092 v24177 v248\
    18 v16749 v24177 v19406 v26544 v18161 v24818 v26544 v34883;v04061 v05380 v05380 v07526;v15989 \
    v16328 v16768 v18191 v16328 v17106 v24184 v24844 v16768 v24184 v19412 v26553 v18191 v24844 v26\
    553 v34895;v04022 v05296 v05296 v07496;v15983 v16315 v16761 v18176 v16315 v17086 v24191 v2480\
    9 v16761 v24191 v19420 v26564 v18176 v24809 v26564 v34870;v15987 v16325 v16756 v18182 v16325 v\
    17103 v24192 v24833 v16756 v24192 v19418 v26562 v18182 v24833 v26562 v34877;v04121 v05685 v056\
    85 v07710;v15999 v16375 v16830 v18342 v16375 v17165 v24596 v24985 v16830 v24596 v19923 v27687 \
    v18342 v24985 v27687 v35002;v04091 v05580 v05580 v07677;v15994 v16359 v16824 v18321 v16359 v17\
    147 v24582 v24957 v16824 v24582 v19913 v27667 v18321 v24957 v27667 v34981;v04126 v05664 v0566\
    4 v07676;v16000 v16372 v16831 v18341 v16372 v17161 v24591 v24979 v16831 v24591 v19924 v27685 v\
    18341 v24979 v27685 v34993"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15947/m2754 v16200/m2762 v16200/m2772 v16814/m2780 v1620\
    0/m2788 v16814/m2796 v24136/m2803 v24542/m2811 v16200/m2818 v24136/m2826 v16814/m2836 v24542/m\
    2842 v16814/m2850 v24542/m2856 v24542/m2863 v34699/m2870;v00801/m253;v03810/m2623 v04775/m264\
    5 v04775/m2737 v07154/m2746;v15943/m2754 v16189/m2762 v16189/m2772 v16801/m2780 v16189/m2788 v\
    16801/m2796 v24133/m2803 v24529/m2811 v16189/m2818 v24133/m2826 v16801/m2836 v24529/m2842 v168\
    01/m2850 v24529/m2856 v24529/m2863 v34694/m2870;v03828/m2712 v04808/m2725 v04808/m2738 v07128/\
    m2746;v15946/m2755 v16194/m2763 v16198/m2773 v16807/m2780 v16194/m2789 v16796/m2796 v24137/m28\
    04 v24524/m2811 v16198/m2819 v24137/m2827 v16810/m2836 v24535/m2843 v16807/m2850 v24524/m2856 \
    v24535/m2864 v34691/m2871;v04067/m2713 v05394/m2726 v05394/m2739 v07563/m2748;v15990/m2756 v16\
    330/m2764 v16770/m2774 v18194/m2781 v16330/m2790 v17110/m2797 v24190/m2805 v24853/m2812 v16770\
    /m2820 v24190/m2828 v19417/m2837 v26561/m2844 v18194/m2851 v24853/m2857 v26561/m2865 v34904/m2\
    872;v03997/m2713 v05254/m2726 v05254/m2739 v07527/m2747;v15979/m2756 v16309/m2764 v16749/m277\
    4 v18161/m2781 v16309/m2790 v17092/m2797 v24177/m2805 v24818/m2812 v16749/m2820 v24177/m2828 v\
    19406/m2837 v26544/m2844 v18161/m2851 v24818/m2857 v26544/m2865 v34883/m2872;v04061/m2713 v053\
    80/m2726 v05380/m2739 v07526/m2748;v15989/m2756 v16328/m2764 v16768/m2774 v18191/m2781 v16328/\
    m2790 v17106/m2797 v24184/m2805 v24844/m2812 v16768/m2820 v24184/m2828 v19412/m2837 v26553/m28\
    44 v18191/m2851 v24844/m2857 v26553/m2865 v34895/m2872;v04022/m2713 v05296/m2726 v05296/m2739 \
    v07496/m2748;v15983/m2756 v16315/m2764 v16761/m2774 v18176/m2781 v16315/m2790 v17086/m2797 v24\
    191/m2805 v24809/m2812 v16761/m2820 v24191/m2828 v19420/m2837 v26564/m2844 v18176/m2851 v24809\
    /m2857 v26564/m2865 v34870/m2872;v15987/m2757 v16325/m2765 v16756/m2775 v18182/m2781 v16325/m2\
    791 v17103/m2797 v24192/m2806 v24833/m2812 v16756/m2821 v24192/m2829 v19418/m2837 v26562/m284\
    4 v18182/m2851 v24833/m2857 v26562/m2865 v34877/m2872;v04121/m2716 v05685/m2729 v05685/m2740 v\
    07710/m2749;v15999/m2758 v16375/m2766 v16830/m2776 v18342/m2782 v16375/m2792 v17165/m2798 v245\
    96/m2807 v24985/m2813 v16830/m2822 v24596/m2830 v19923/m2838 v27687/m2845 v18342/m2852 v24985/\
    m2858 v27687/m2866 v35002/m2873;v04091/m2716 v05580/m2729 v05580/m2740 v07677/m2750;v15994/m27\
    58 v16359/m2766 v16824/m2776 v18321/m2782 v16359/m2792 v17147/m2798 v24582/m2807 v24957/m2813 \
    v16824/m2822 v24582/m2830 v19913/m2838 v27667/m2845 v18321/m2852 v24957/m2858 v27667/m2866 v34\
    981/m2873;v04126/m2716 v05664/m2729 v05664/m2740 v07676/m2749;v16000/m2758 v16372/m2766 v16831\
    /m2776 v18341/m2782 v16372/m2792 v17161/m2798 v24591/m2807 v24979/m2813 v16831/m2822 v24591/m2\
    830 v19924/m2838 v27685/m2845 v18341/m2852 v24979/m2858 v27685/m2866 v34993/m2873"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows032From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00026;v00176;v00764;v00214;v00785;v00347;v01155;v00288;\
    v01118;v00313;v01134;v00382;v01140;v01161;v00492;v01350;v00479;v01292;v00516;v01371"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00026/m1;v00176/m12;v00764/m253;v00214/m13;v00785/m253;\
    v00347/m14;v01155/m820;v00288/m14;v01118/m820;v00313/m15;v01134/m820;v00382/m14;v01140/m862;v0\
    1161/m862;v00492/m16;v01350/m863;v00479/m17;v01292/m863;v00516/m236;v01371/m863"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00764 v01842;v03799 v04756 v04756 v07134;v00785 v\
      01878;v03805 v04763 v04769 v07141;v01155 v02079;v03997 v05254 v06085 v08675;v01118 v0204\
      2;v03972 v05219 v06073 v08661;v01134 v02058;v03991 v05247 v06079 v08668;v01140 v02100;v0\
      3978 v05226 v06098 v08689;v03985 v05240 v06092 v08696;v01350 v02716;v04091 v05580 v0726\
      2 v09945;v01292 v02640;v04073 v05545 v07251 v09910;v01371 v02673;v04097 v05566 v07268 v0\
      9938"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00764/m253 v01842/m281;v03799/m2623 v04756/m2635 v0475\
    6/m2645 v07134/m2654;v00785/m254 v01878/m282;v03805/m2624 v04763/m2636 v04769/m2645 v07141/m26\
    54;v01155/m255 v02079/m283;v03997/m2626 v05254/m2638 v06085/m2647 v08675/m2657;v01118/m255 v02\
    042/m283;v03972/m2626 v05219/m2638 v06073/m2647 v08661/m2657;v01134/m255 v02058/m284;v03991/m2\
    626 v05247/m2638 v06079/m2647 v08668/m2657;v01140/m256 v02100/m283;v03978/m2626 v05226/m2638 v\
    06098/m2647 v08689/m2657;v03985/m2627 v05240/m2638 v06092/m2648 v08696/m2657;v01350/m259 v0271\
    6/m291;v04091/m2632 v05580/m2643 v07262/m2650 v09945/m2660;v01292/m259 v02640/m291;v04073/m263\
    2 v05545/m2643 v07251/m2650 v09910/m2660;v01371/m259 v02673/m290;v04097/m2632 v05566/m2643 v07\
    268/m2650 v09938/m2660"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows040From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15941 v16186 v16186 v16797 v16186 v16797 v24132 v2452\
    5 v16186 v24132 v16797 v24525 v16797 v24525 v24525 v34692;v03805 v04763 v04763 v07108;v15942 v\
    16187 v16188 v16798 v16187 v16792 v24134 v24518 v16188 v24134 v16799 v24526 v16798 v24518 v245\
    26 v34687;v03997 v05254 v05254 v07527;v15979 v16309 v16749 v18161 v16309 v17092 v24177 v24818 \
    v16749 v24177 v19406 v26544 v18161 v24818 v26544 v34883;v03972 v05219 v05219 v07502;v15975 v16\
    304 v16744 v18155 v16304 v17087 v24175 v24811 v16744 v24175 v19404 v26542 v18155 v24811 v2654\
    2 v34878;v03991 v05247 v05247 v07514;v15978 v16308 v16748 v18160 v16308 v17090 v24176 v24815 v\
    16748 v24176 v19405 v26543 v18160 v24815 v26543 v34880;v03978 v05226 v05226 v07484;v15976 v163\
    05 v16746 v18157 v16305 v17081 v24178 v24802 v16746 v24178 v19409 v26547 v18157 v24802 v26547 \
    v34865;v15977 v16307 v16745 v18158 v16307 v17089 v24179 v24813 v16745 v24179 v19407 v26545 v18\
    158 v24813 v26545 v34872;v04091 v05580 v05580 v07677;v15994 v16359 v16824 v18321 v16359 v1714\
    7 v24582 v24957 v16824 v24582 v19913 v27667 v18321 v24957 v27667 v34981;v04073 v05545 v05545 v\
    07653;v15991 v16354 v16821 v18315 v16354 v17142 v24578 v24950 v16821 v24578 v19909 v27662 v183\
    15 v24950 v27662 v34976;v04097 v05566 v05566 v07664;v15995 v16357 v16825 v18320 v16357 v17145 \
    v24580 v24954 v16825 v24580 v19914 v27666 v18320 v24954 v27666 v34978"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15941/m2754 v16186/m2762 v16186/m2772 v16797/m27\
      80 v16186/m2788 v16797/m2796 v24132/m2803 v24525/m2811 v16186/m2818 v24132/m2826 v16797/\
      m2836 v24525/m2842 v16797/m2850 v24525/m2856 v24525/m2863 v34692/m2870;v03805/m2712 v047\
      63/m2725 v04763/m2738 v07108/m2746;v15942/m2755 v16187/m2763 v16188/m2773 v16798/m2780 v\
      16187/m2789 v16792/m2796 v24134/m2804 v24518/m2811 v16188/m2819 v24134/m2827 v16799/m283\
      6 v24526/m2843 v16798/m2850 v24518/m2856 v24526/m2864 v34687/m2871;v03997/m2713 v05254/m\
      2726 v05254/m2739 v07527/m2747;v15979/m2756 v16309/m2764 v16749/m2774 v18161/m2781 v1630\
      9/m2790 v17092/m2797 v24177/m2805 v24818/m2812 v16749/m2820 v24177/m2828 v19406/m2837 v2\
      6544/m2844 v18161/m2851 v24818/m2857 v26544/m2865 v34883/m2872;v03972/m2713 v05219/m272\
      6 v05219/m2739 v07502/m2747;v15975/m2756 v16304/m2764 v16744/m2774 v18155/m2781 v16304/m\
      2790 v17087/m2797 v24175/m2805 v24811/m2812 v16744/m2820 v24175/m2828 v19404/m2837 v2654\
      2/m2844 v18155/m2851 v24811/m2857 v26542/m2865 v34878/m2872;v03991/m2713 v05247/m2726 v0\
      5247/m2739 v07514/m2748;v15978/m2756 v16308/m2764 v16748/m2774 v18160/m2781 v16308/m279\
      0 v17090/m2797 v24176/m2805 v24815/m2812 v16748/m2820 v24176/m2828 v19405/m2837 v26543/m\
      2844 v18160/m2851 v24815/m2857 v26543/m2865 v34880/m2872;v03978/m2713 v05226/m2726 v0522\
      6/m2739 v07484/m2747;v15976/m2756 v16305/m2764 v16746/m2774 v18157/m2781 v16305/m2790 v1\
      7081/m2797 v24178/m2805 v24802/m2812 v16746/m2820 v24178/m2828 v19409/m2837 v26547/m284\
      4 v18157/m2851 v24802/m2857 v26547/m2865 v34865/m2872;v15977/m2757 v16307/m2765 v16745/m\
      2775 v18158/m2781 v16307/m2791 v17089/m2797 v24179/m2806 v24813/m2812 v16745/m2821 v2417\
      9/m2829 v19407/m2837 v26545/m2844 v18158/m2851 v24813/m2857 v26545/m2865 v34872/m2872;v0\
      4091/m2716 v05580/m2729 v05580/m2740 v07677/m2750;v15994/m2758 v16359/m2766 v16824/m277\
      6 v18321/m2782 v16359/m2792 v17147/m2798 v24582/m2807 v24957/m2813 v16824/m2822 v24582/m\
      2830 v19913/m2838 v27667/m2845 v18321/m2852 v24957/m2858 v27667/m2866 v34981/m2873;v0407\
      3/m2716 v05545/m2729 v05545/m2740 v07653/m2750;v15991/m2758 v16354/m2766 v16821/m2776 v1\
      8315/m2782 v16354/m2792 v17142/m2798 v24578/m2807 v24950/m2813 v16821/m2822 v24578/m283\
      0 v19909/m2838 v27662/m2845 v18315/m2852 v24950/m2858 v27662/m2866 v34976/m2873;v04097/m\
      2716 v05566/m2729 v05566/m2740 v07664/m2749;v15995/m2758 v16357/m2766 v16825/m2776 v1832\
      0/m2782 v16357/m2792 v17145/m2798 v24580/m2807 v24954/m2813 v16825/m2822 v24580/m2830 v1\
      9914/m2838 v27666/m2845 v18320/m2852 v24954/m2858 v27666/m2866 v34978/m2873"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00838 v01985;v03822 v04794 v04801 v07115;v0127\
      0 v02195;v04049 v05331 v06148 v08773;v01161 v02121;v03985 v05233 v06092 v08682;v01231 v0\
      2137;v04042 v05324 v06123 v08731;v01203 v02232;v04010 v05275 v06180 v08815;v04035 v0531\
      7 v06173 v08822;v01408 v02771;v04115 v05615 v07239 v09854;v01329 v02661;v04085 v05552 v0\
      7232 v09819;v01408 v02689;v04115 v05601 v07239 v09847"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00838/m253 v01985/m281;v03822/m2623 v04794/m2635 v04\
    801/m2645 v07115/m2654;v01270/m255 v02195/m283;v04049/m2626 v05331/m2638 v06148/m2647 v08773/m\
    2657;v01161/m256 v02121/m283;v03985/m2626 v05233/m2638 v06092/m2647 v08682/m2657;v01231/m255 v\
    02137/m284;v04042/m2626 v05324/m2638 v06123/m2647 v08731/m2657;v01203/m256 v02232/m283;v04010/\
    m2626 v05275/m2638 v06180/m2647 v08815/m2657;v04035/m2626 v05317/m2638 v06173/m2647 v08822/m26\
    57;v01408/m259 v02771/m291;v04115/m2632 v05615/m2643 v07239/m2650 v09854/m2660;v01329/m259 v02\
    661/m291;v04085/m2632 v05552/m2643 v07232/m2650 v09819/m2660;v01408/m260 v02689/m290;v04115/m2\
    633 v05601/m2643 v07239/m2651 v09847/m2660"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows040From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15945 v16192 v16193 v16793 v16193 v16793 v24140 v24\
    517 v16197 v24141 v16804 v24520 v16804 v24520 v24531 v34688;v04049 v05331 v05359 v07558;v1598\
    7 v16320 v16756 v18169 v16325 v17099 v24192 v24826 v16765 v24193 v19419 v26563 v18187 v24839 v\
    26565 v34891;v03985 v05233 v05240 v07509;v15977 v16306 v16745 v18156 v16307 v17088 v24179 v248\
    12 v16747 v24180 v19408 v26546 v18159 v24814 v26548 v34879;v04042 v05324 v05352 v07520;v15986 \
    v16319 v16755 v18168 v16324 v17096 v24186 v24823 v16764 v24187 v19414 v26555 v18186 v24836 v26\
    557 v34886;v04010 v05275 v05282 v07491;v15981 v16312 v16753 v18165 v16313 v17082 v24197 v2480\
    3 v16759 v24198 v19428 v26577 v18174 v24805 v26583 v34866;v15985 v16318 v16752 v18166 v16323 v\
    17095 v24202 v24821 v16754 v24203 v19423 v26570 v18180 v24829 v26572 v34873;v04115 v05615 v056\
    43 v07706;v15998 v16364 v16819 v18306 v16369 v17154 v24576 v24949 v16828 v24587 v19919 v27660 \
    v18332 v24970 v27673 v34989;v04085 v05552 v05559 v07660;v15993 v16355 v16817 v18300 v16356 v17\
    143 v24572 v24942 v16823 v24579 v19911 v27655 v18317 v24952 v27663 v34977;v04115 v05601 v0562\
    9 v07670;v15998 v16362 v16819 v18305 v16367 v17151 v24574 v24946 v16828 v24585 v19919 v27659 v\
    18331 v24967 v27672 v34984"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15945/m2888 v16192/m2762 v16193/m2773 v16793/m2780 \
    v16193/m2789 v16793/m2796 v24140/m2908 v24517/m2811 v16197/m2818 v24141/m2918 v16804/m2836 v24\
    520/m2842 v16804/m2850 v24520/m2856 v24531/m2863 v34688/m2870;v04049/m2713 v05331/m2726 v05359\
    /m2739 v07558/m2747;v15987/m2756 v16320/m2764 v16756/m2774 v18169/m2781 v16325/m2790 v17099/m2\
    797 v24192/m2805 v24826/m2812 v16765/m2820 v24193/m2828 v19419/m2837 v26563/m2844 v18187/m285\
    1 v24839/m2857 v26565/m2865 v34891/m2872;v03985/m2713 v05233/m2726 v05240/m2739 v07509/m2747;v\
    15977/m2756 v16306/m2764 v16745/m2774 v18156/m2781 v16307/m2790 v17088/m2797 v24179/m2805 v248\
    12/m2812 v16747/m2820 v24180/m2828 v19408/m2837 v26546/m2844 v18159/m2851 v24814/m2857 v26548/\
    m2865 v34879/m2872;v04042/m2713 v05324/m2726 v05352/m2739 v07520/m2748;v15986/m2756 v16319/m27\
    64 v16755/m2774 v18168/m2781 v16324/m2790 v17096/m2797 v24186/m2805 v24823/m2812 v16764/m2820 \
    v24187/m2828 v19414/m2837 v26555/m2844 v18186/m2851 v24836/m2857 v26557/m2865 v34886/m2872;v04\
    010/m2713 v05275/m2726 v05282/m2739 v07491/m2747;v15981/m2756 v16312/m2764 v16753/m2774 v18165\
    /m2781 v16313/m2790 v17082/m2797 v24197/m2805 v24803/m2812 v16759/m2820 v24198/m2828 v19428/m2\
    837 v26577/m2844 v18174/m2851 v24805/m2857 v26583/m2865 v34866/m2872;v15985/m2889 v16318/m276\
    5 v16752/m2774 v18166/m2781 v16323/m2790 v17095/m2797 v24202/m2805 v24821/m2812 v16754/m2821 v\
    24203/m2829 v19423/m2837 v26570/m2844 v18180/m2851 v24829/m2857 v26572/m2865 v34873/m2872;v041\
    15/m2716 v05615/m2729 v05643/m2740 v07706/m2750;v15998/m2758 v16364/m2766 v16819/m2776 v18306/\
    m2782 v16369/m2792 v17154/m2798 v24576/m2807 v24949/m2813 v16828/m2822 v24587/m2830 v19919/m28\
    38 v27660/m2845 v18332/m2852 v24970/m2858 v27673/m2866 v34989/m2873;v04085/m2716 v05552/m2729 \
    v05559/m2740 v07660/m2750;v15993/m2758 v16355/m2766 v16817/m2776 v18300/m2782 v16356/m2792 v17\
    143/m2798 v24572/m2807 v24942/m2813 v16823/m2822 v24579/m2830 v19911/m2838 v27655/m2845 v18317\
    /m2852 v24952/m2858 v27663/m2866 v34977/m2873;v04115/m2877 v05601/m2729 v05629/m2740 v07670/m2\
    749;v15998/m2893 v16362/m2766 v16819/m2900 v18305/m2782 v16367/m2792 v17151/m2798 v24574/m280\
    7 v24946/m2813 v16828/m2916 v24585/m2830 v19919/m2924 v27659/m2845 v18331/m2852 v24967/m2858 v\
    27672/m2866 v34984/m2873"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01630 v02366;v04312 v05952 v06555 v09006;v01493 v0\
    2318;v04270 v05899 v06429 v08933;v01571 v02313;v04290 v05923 v06520 v08980;v01650 v02381;v0430\
    7 v05940 v06576 v09019;v04317 v05957 v06569 v09026;v02634 v03223;v05650 v08471 v10036 v11070;v\
    02579 v03135;v05524 v08377 v09896 v11039;v02710 v03239;v05664 v08477 v10043 v11075"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01630/m257 v02366/m289;v04312/m2628 v05952/m2639 v\
    06555/m2649 v09006/m2659;v01493/m257 v02318/m285;v04270/m2628 v05899/m2639 v06429/m2649 v08933\
    /m2658;v01571/m258 v02313/m289;v04290/m2629 v05923/m2640 v06520/m2649 v08980/m2659;v01650/m25\
    8 v02381/m288;v04307/m2631 v05940/m2642 v06576/m2649 v09019/m2658;v04317/m2628 v05957/m2639 v0\
    6569/m2649 v09026/m2658;v02634/m261 v03223/m293;v05650/m2634 v08471/m2644 v10036/m2652 v11070/\
    m2662;v02579/m261 v03135/m292;v05524/m2634 v08377/m2644 v09896/m2652 v11039/m2661;v02710/m261 \
    v03239/m293;v05664/m2634 v08477/m2644 v10043/m2652 v11075/m2662"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows040From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16064 v16507 v17011 v18606 v17011 v18606 v24252 v\
    26476 v17309 v24308 v19577 v26803 v19577 v26803 v27031 v36836;v04270 v05899 v06429 v08933;v160\
    50 v16489 v16976 v18564 v16976 v18564 v24239 v26461 v17298 v24295 v19553 v26776 v19553 v26776 \
    v27016 v36819;v04290 v05923 v06478 v08932;v16063 v16505 v17009 v18603 v17006 v18599 v24245 v26\
    468 v17304 v24302 v19570 v26795 v19562 v26786 v27023 v36827;v04307 v05940 v06562 v09012;v1605\
    6 v16496 v16997 v18581 v16984 v18573 v24253 v26477 v17311 v24310 v19581 v26806 v19579 v26805 v\
    27033 v36837;v16060 v16501 v16991 v18588 v17002 v18594 v24254 v26478 v17310 v24309 v19578 v268\
    04 v19580 v26807 v27032 v36838;v05650 v08471 v09712 v10724;v16370 v17718 v18340 v19257 v18271 \
    v19197 v27609 v27933 v24589 v32540 v27684 v35041 v27595 v32759 v38816 v39324;v05524 v08377 v09\
    644 v10654;v16351 v17703 v18313 v19239 v18257 v19161 v27581 v27897 v24566 v32526 v27651 v3502\
    9 v27560 v32748 v38798 v39311;v05664 v08477 v09724 v10577;v16372 v17719 v18341 v19258 v18273 v\
    19191 v27599 v27923 v24591 v32541 v27685 v35042 v27599 v32741 v38817 v39303"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16064/m2890 v16507/m2895 v17011/m2899 v18606/m290\
    2 v17011/m2904 v18606/m2906 v24252/m2909 v26476/m2911 v17309/m2913 v24308/m2919 v19577/m2923 v\
    26803/m2926 v19577/m2928 v26803/m2930 v27031/m2932 v36836/m2935;v04270/m2874 v05899/m2879 v064\
    29/m2883 v08933/m2885;v16050/m2890 v16489/m2895 v16976/m2899 v18564/m2902 v16976/m2904 v18564/\
    m2906 v24239/m2909 v26461/m2911 v17298/m2913 v24295/m2919 v19553/m2923 v26776/m2926 v19553/m29\
    28 v26776/m2930 v27016/m2932 v36819/m2935;v04290/m2875 v05923/m2880 v06478/m2883 v08932/m2886;\
    v16063/m2892 v16505/m2897 v17009/m2899 v18603/m2902 v17006/m2904 v18599/m2906 v24245/m2909 v26\
    468/m2911 v17304/m2915 v24302/m2921 v19570/m2923 v26795/m2926 v19562/m2928 v26786/m2930 v27023\
    /m2933 v36827/m2935;v04307/m2876 v05940/m2881 v06562/m2883 v09012/m2886;v16056/m2892 v16496/m2\
    897 v16997/m2899 v18581/m2902 v16984/m2904 v18573/m2906 v24253/m2909 v26477/m2911 v17311/m291\
    5 v24310/m2921 v19581/m2923 v26806/m2926 v19579/m2928 v26805/m2930 v27033/m2933 v36837/m2935;v\
    16060/m2891 v16501/m2896 v16991/m2899 v18588/m2902 v17002/m2904 v18594/m2906 v24254/m2909 v264\
    78/m2911 v17310/m2914 v24309/m2920 v19578/m2923 v26804/m2926 v19580/m2928 v26807/m2930 v27032/\
    m2933 v36838/m2935;v05650/m2878 v08471/m2882 v09712/m2884 v10724/m2887;v16370/m2894 v17718/m28\
    98 v18340/m2901 v19257/m2903 v18271/m2905 v19197/m2907 v27609/m2910 v27933/m2912 v24589/m2917 \
    v32540/m2922 v27684/m2925 v35041/m2927 v27595/m2929 v32759/m2931 v38816/m2934 v39324/m2936;v05\
    524/m2878 v08377/m2882 v09644/m2884 v10654/m2887;v16351/m2894 v17703/m2898 v18313/m2901 v19239\
    /m2903 v18257/m2905 v19161/m2907 v27581/m2910 v27897/m2912 v24566/m2917 v32526/m2922 v27651/m2\
    925 v35029/m2927 v27560/m2929 v32748/m2931 v38798/m2934 v39311/m2936;v05664/m2878 v08477/m288\
    2 v09724/m2884 v10577/m2887;v16372/m2894 v17719/m2898 v18341/m2901 v19258/m2903 v18273/m2905 v\
    19191/m2907 v27599/m2910 v27923/m2912 v24591/m2917 v32541/m2922 v27685/m2925 v35042/m2927 v275\
    99/m2929 v32741/m2931 v38817/m2934 v39303/m2936"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01456 v02286;v04258 v05887 v06408 v08913;v0\
      1476 v02301;v04264 v05893 v06422 v08926;v01513 v02338;v04265 v05894 v06450 v08947;v0427\
      1 v05900 v06443 v08954;v02579 v03135;v05524 v08377 v09896 v11039;v02563 v03098;v05496 v0\
      8343 v09861 v11001;v02618 v03185;v05538 v08391 v09903 v11046"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01456/m257 v02286/m285;v04258/m2628 v05887/m263\
    9 v06408/m2649 v08913/m2658;v01476/m258 v02301/m288;v04264/m2629 v05893/m2640 v06422/m2649 v08\
    926/m2658;v01513/m258 v02338/m286;v04265/m2631 v05894/m2642 v06450/m2649 v08947/m2658;v04271/m\
    2630 v05900/m2641 v06443/m2649 v08954/m2658;v02579/m261 v03135/m292;v05524/m2634 v08377/m2644 \
    v09896/m2652 v11039/m2661;v02563/m261 v03098/m292;v05496/m2634 v08343/m2644 v09861/m2652 v1100\
    1/m2661;v02618/m261 v03185/m292;v05538/m2634 v08391/m2644 v09903/m2652 v11046/m2661"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows040From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16046 v16485 v16969 v18557 v16969 v18557 v2423\
    7 v26459 v17296 v24293 v19550 v26773 v19550 v26773 v27014 v36817;v04264 v05893 v06415 v08919;v\
    16049 v16488 v16975 v18563 v16974 v18562 v24238 v26460 v17297 v24294 v19552 v26775 v19551 v267\
    74 v27015 v36818;v04265 v05894 v06436 v08940;v16047 v16486 v16972 v18559 v16970 v18558 v24240 \
    v26462 v17300 v24297 v19557 v26779 v19555 v26778 v27018 v36820;v16048 v16487 v16971 v18560 v16\
    973 v18561 v24241 v26463 v17299 v24296 v19554 v26777 v19556 v26780 v27017 v36821;v05524 v0837\
    7 v09644 v10654;v16351 v17703 v18313 v19239 v18257 v19161 v27581 v27897 v24566 v32526 v27651 v\
    35029 v27560 v32748 v38798 v39311;v05496 v08343 v09618 v10626;v16347 v17698 v18307 v19232 v182\
    52 v19153 v27574 v27889 v24562 v32524 v27645 v35024 v27555 v32746 v38796 v39309;v05538 v08391 \
    v09658 v10549;v16353 v17705 v18314 v19240 v18259 v19158 v27577 v27893 v24568 v32529 v27652 v35\
    030 v27564 v32739 v38801 v39301"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16046/m2890 v16485/m2895 v16969/m2899 v185\
      57/m2902 v16969/m2904 v18557/m2906 v24237/m2909 v26459/m2911 v17296/m2913 v24293/m2919 v\
      19550/m2923 v26773/m2926 v19550/m2928 v26773/m2930 v27014/m2932 v36817/m2935;v04264/m287\
      5 v05893/m2880 v06415/m2883 v08919/m2886;v16049/m2892 v16488/m2897 v16975/m2899 v18563/m\
      2902 v16974/m2904 v18562/m2906 v24238/m2909 v26460/m2911 v17297/m2915 v24294/m2921 v1955\
      2/m2923 v26775/m2926 v19551/m2928 v26774/m2930 v27015/m2933 v36818/m2935;v04265/m2876 v0\
      5894/m2881 v06436/m2883 v08940/m2885;v16047/m2892 v16486/m2897 v16972/m2899 v18559/m290\
      2 v16970/m2904 v18558/m2906 v24240/m2909 v26462/m2911 v17300/m2915 v24297/m2921 v19557/m\
      2923 v26779/m2926 v19555/m2928 v26778/m2930 v27018/m2933 v36820/m2935;v16048/m2891 v1648\
      7/m2896 v16971/m2899 v18560/m2902 v16973/m2904 v18561/m2906 v24241/m2909 v26463/m2911 v1\
      7299/m2914 v24296/m2920 v19554/m2923 v26777/m2926 v19556/m2928 v26780/m2930 v27017/m293\
      3 v36821/m2935;v05524/m2878 v08377/m2882 v09644/m2884 v10654/m2887;v16351/m2894 v17703/m\
      2898 v18313/m2901 v19239/m2903 v18257/m2905 v19161/m2907 v27581/m2910 v27897/m2912 v2456\
      6/m2917 v32526/m2922 v27651/m2925 v35029/m2927 v27560/m2929 v32748/m2931 v38798/m2934 v3\
      9311/m2936;v05496/m2878 v08343/m2882 v09618/m2884 v10626/m2887;v16347/m2894 v17698/m289\
      8 v18307/m2901 v19232/m2903 v18252/m2905 v19153/m2907 v27574/m2910 v27889/m2912 v24562/m\
      2917 v32524/m2922 v27645/m2925 v35024/m2927 v27555/m2929 v32746/m2931 v38796/m2934 v3930\
      9/m2936;v05538/m2878 v08391/m2882 v09658/m2884 v10549/m2887;v16353/m2894 v17705/m2898 v1\
      8314/m2901 v19240/m2903 v18259/m2905 v19158/m2907 v27577/m2910 v27893/m2912 v24568/m291\
      7 v32529/m2922 v27652/m2925 v35030/m2927 v27564/m2929 v32739/m2931 v38801/m2934 v39301/m\
      2936"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01551 v02297;v04283 v05916 v06471 v08925;v0161\
    3 v02350;v04300 v05933 v06499 v08960;v04306 v05939 v06492 v08967;v02655 v03131;v05657 v08451 v\
    10001 v11038;v02600 v03115;v05531 v08370 v09882 v11020;v02765 v03181;v05678 v08464 v10008 v110\
    45"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01551/m257 v02297/m289;v04283/m2628 v05916/m26\
    39 v06471/m2649 v08925/m2659;v01613/m257 v02350/m2622;v04300/m2628 v05933/m2639 v06499/m2649 v\
    08960/m2659;v04306/m2628 v05939/m2639 v06492/m2649 v08967/m2659;v02655/m261 v03131/m293;v05657\
    /m2634 v08451/m2644 v10001/m2652 v11038/m2662;v02600/m261 v03115/m293;v05531/m2634 v08370/m264\
    4 v09882/m2652 v11020/m2662;v02765/m261 v03181/m293;v05678/m2634 v08464/m2644 v10008/m2652 v11\
    045/m2662"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock021.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows048From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16062 v16504 v17005 v18598 v17005 v18598 v242\
    44 v26467 v17303 v24301 v19561 v26785 v19561 v26785 v27022 v36826;v04300 v05933 v06527 v08986;\
    v16055 v16495 v16995 v18579 v16983 v18572 v24247 v26470 v17307 v24305 v19566 v26789 v19572 v26\
    797 v27027 v36830;v16059 v16500 v16989 v18586 v17001 v18593 v24249 v26472 v17305 v24303 v1956\
    3 v26787 v19573 v26799 v27025 v36831;v05657 v08451 v09719 v10717;v16371 v17715 v18335 v19253 v\
    18272 v19196 v27606 v27930 v24590 v32534 v27686 v35038 v27596 v32754 v38808 v39318;v05531 v083\
    70 v09651 v10647;v16352 v17702 v18311 v19236 v18258 v19160 v27579 v27895 v24567 v32525 v27653 \
    v35027 v27561 v32747 v38797 v39310;v05678 v08464 v09731 v10570;v16374 v17717 v18336 v19254 v18\
    274 v19190 v27597 v27921 v24594 v32536 v27688 v35039 v27603 v32740 v38810 v39302"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16062/m2890 v16504/m2895 v17005/m2899 v18598/\
    m2902 v17005/m2904 v18598/m2906 v24244/m2909 v26467/m2911 v17303/m2913 v24301/m2919 v19561/m29\
    23 v26785/m2926 v19561/m2928 v26785/m2930 v27022/m2932 v36826/m2935;v04300/m2874 v05933/m2879 \
    v06527/m2883 v08986/m2886;v16055/m2892 v16495/m2897 v16995/m2899 v18579/m2902 v16983/m2904 v18\
    572/m2906 v24247/m2957 v26470/m2959 v17307/m2913 v24305/m2919 v19566/m2923 v26789/m2926 v19572\
    /m2928 v26797/m2930 v27027/m2932 v36830/m2974;v16059/m2891 v16500/m2896 v16989/m2899 v18586/m2\
    902 v17001/m2904 v18593/m2906 v24249/m2957 v26472/m2959 v17305/m2914 v24303/m2920 v19563/m292\
    3 v26787/m2926 v19573/m2928 v26799/m2930 v27025/m2932 v36831/m2974;v05657/m2878 v08451/m2882 v\
    09719/m2884 v10717/m2887;v16371/m2894 v17715/m2898 v18335/m2901 v19253/m2903 v18272/m2905 v191\
    96/m2907 v27606/m2910 v27930/m2912 v24590/m2917 v32534/m2922 v27686/m2925 v35038/m2927 v27596/\
    m2929 v32754/m2931 v38808/m2934 v39318/m2936;v05531/m2878 v08370/m2882 v09651/m2884 v10647/m28\
    87;v16352/m2894 v17702/m2898 v18311/m2901 v19236/m2903 v18258/m2905 v19160/m2907 v27579/m2910 \
    v27895/m2912 v24567/m2917 v32525/m2922 v27653/m2925 v35027/m2927 v27561/m2929 v32747/m2931 v38\
    797/m2934 v39310/m2936;v05678/m2878 v08464/m2882 v09731/m2943 v10570/m2887;v16374/m2894 v17717\
    /m2898 v18336/m2901 v19254/m2903 v18274/m2954 v19190/m2907 v27597/m2910 v27921/m2912 v24594/m2\
    917 v32536/m2922 v27688/m2925 v35039/m2927 v27603/m2929 v32740/m2931 v38810/m2934 v39302/m2936"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01688 v02414;v04284 v05917 v06604 v09039;v04\
    291 v05924 v06597 v09046;v02689 v03251;v05601 v08417 v09847 v10994;v02606 v03206;v05510 v0835\
    6 v09812 v10982;v02771 v03251;v05615 v08417 v09854 v10994"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01688/m257 v02414/m285;v04284/m2630 v05917/m\
    2641 v06604/m2649 v09039/m2658;v04291/m2630 v05924/m2641 v06597/m2649 v09046/m2658;v02689/m26\
    1 v03251/m293;v05601/m2634 v08417/m2644 v09847/m2652 v10994/m2662;v02606/m262 v03206/m292;v055\
    10/m2634 v08356/m2644 v09812/m2652 v10982/m2661;v02771/m262 v03251/m2664;v05615/m2634 v08417/m\
    2682 v09854/m2652 v10994/m2942"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows048From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16052 v16492 v16980 v18568 v16980 v18568 v2\
    4257 v26482 v17318 v24319 v19592 v26819 v19592 v26819 v27044 v36844;v16053 v16493 v16979 v1856\
    9 v16994 v18578 v24259 v26484 v17315 v24314 v19585 v26812 v19596 v26825 v27039 v36845;v05601 v\
    08417 v09698 v10682;v16362 v17709 v18305 v19231 v18266 v19169 v27573 v27888 v24585 v32543 v276\
    59 v35009 v27590 v32762 v38820 v39326;v05510 v08356 v09637 v10633;v16349 v17700 v18299 v19226 \
    v18255 v19154 v27566 v27880 v24565 v32531 v27646 v35006 v27559 v32751 v38804 v39313;v05615 v08\
    417 v09684 v10556;v16364 v17709 v18306 v19231 v18264 v19166 v27569 v27884 v24587 v32543 v2766\
    0 v35009 v27594 v32744 v38819 v39305"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16052/m2890 v16492/m2895 v16980/m2899 v1856\
    8/m2902 v16980/m2904 v18568/m2906 v24257/m2909 v26482/m2911 v17318/m2913 v24319/m2919 v19592/m\
    2923 v26819/m2926 v19592/m2928 v26819/m2930 v27044/m2932 v36844/m2935;v16053/m2891 v16493/m289\
    6 v16979/m2899 v18569/m2902 v16994/m2904 v18578/m2906 v24259/m2957 v26484/m2959 v17315/m2914 v\
    24314/m2920 v19585/m2923 v26812/m2926 v19596/m2928 v26825/m2930 v27039/m2933 v36845/m2974;v056\
    01/m2878 v08417/m2882 v09698/m2943 v10682/m2887;v16362/m2894 v17709/m2898 v18305/m2901 v19231/\
    m2903 v18266/m2954 v19169/m2907 v27573/m2910 v27888/m2912 v24585/m2917 v32543/m2922 v27659/m29\
    25 v35009/m2927 v27590/m2929 v32762/m2931 v38820/m2934 v39326/m2936;v05510/m2878 v08356/m2882 \
    v09637/m2884 v10633/m2887;v16349/m2894 v17700/m2898 v18299/m2901 v19226/m2903 v18255/m2905 v19\
    154/m2907 v27566/m2910 v27880/m2912 v24565/m2917 v32531/m2922 v27646/m2925 v35006/m2927 v27559\
    /m2929 v32751/m2931 v38804/m2934 v39313/m2936;v05615/m2878 v08417/m2939 v09684/m2943 v10556/m2\
    887;v16364/m2894 v17709/m2948 v18306/m2901 v19231/m2952 v18264/m2954 v19166/m2907 v27569/m291\
    0 v27884/m2912 v24587/m2917 v32543/m2963 v27660/m2925 v35009/m2967 v27594/m2929 v32744/m2931 v\
    38819/m2971 v39305/m2936"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16058 v16499 v16988 v18585 v16988 v18\
      585 v24263 v26489 v17314 v24315 v19586 v26814 v19586 v26814 v27037 v36851;v05629 v08437 \
      v09684 v10703;v16367 v17713 v18331 v19249 v18264 v19176 v27594 v27912 v24574 v32542 v276\
      72 v35022 v27569 v32760 v38819 v39327;v05517 v08363 v09630 v10640;v16350 v17701 v18310 v\
      19235 v18254 v19155 v27576 v27891 v24563 v32530 v27648 v35019 v27556 v32749 v38803 v3931\
      4;v05643 v08437 v09698 v10563;v16369 v17713 v18332 v19249 v18266 v19173 v27590 v27908 v2\
      4576 v32542 v27673 v35022 v27573 v32742 v38820 v39306"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16058/m2890 v16499/m2895 v16988/m2899 v185\
    85/m2902 v16988/m2904 v18585/m2906 v24263/m2909 v26489/m2911 v17314/m2913 v24315/m2919 v19586/\
    m2923 v26814/m2926 v19586/m2928 v26814/m2930 v27037/m2932 v36851/m2935;v05629/m2878 v08437/m28\
    82 v09684/m2884 v10703/m2887;v16367/m2894 v17713/m2898 v18331/m2901 v19249/m2903 v18264/m2905 \
    v19176/m2907 v27594/m2910 v27912/m2912 v24574/m2917 v32542/m2922 v27672/m2925 v35022/m2927 v27\
    569/m2929 v32760/m2931 v38819/m2934 v39327/m2936;v05517/m2878 v08363/m2882 v09630/m2884 v10640\
    /m2887;v16350/m2894 v17701/m2898 v18310/m2901 v19235/m2903 v18254/m2905 v19155/m2907 v27576/m2\
    910 v27891/m2912 v24563/m2917 v32530/m2922 v27648/m2925 v35019/m2927 v27556/m2929 v32749/m293\
    1 v38803/m2934 v39314/m2936;v05643/m2878 v08437/m2939 v09698/m2884 v10563/m2887;v16369/m2894 v\
    17713/m2948 v18332/m2901 v19249/m2952 v18266/m2905 v19173/m2907 v27590/m2910 v27908/m2912 v245\
    76/m2917 v32542/m2963 v27673/m2925 v35022/m2967 v27573/m2929 v32742/m2931 v38820/m2971 v39306/\
    m2936"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows048From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01704 v03228;v04365 v06798 v07847 v10725;\
    v01736 v03244;v04341 v06734 v07807 v10578;v01720 v03140;v04371 v06785 v07853 v10718"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01704/m357 v03228/m398;v04365/m2671 v0679\
    8/m2683 v07847/m2694 v10725/m2704;v01736/m357 v03244/m398;v04341/m2671 v06734/m2683 v07807/m26\
    94 v10578/m2704;v01720/m358 v03140/m399;v04371/m2672 v06785/m2684 v07853/m2694 v10718/m2704"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16073 v16638 v17193 v18790 v17193 v1879\
    0 v25013 v27373 v17493 v25264 v20307 v28831 v20307 v28831 v29851 v37429;v04341 v06734 v07807 v\
    10578;v16068 v16627 v17183 v18762 v17183 v18762 v25006 v27352 v17490 v25256 v20299 v28816 v202\
    99 v28816 v29842 v37418;v04371 v06785 v07834 v10655;v16074 v16636 v17194 v18789 v17191 v18780 \
    v25010 v27369 v17494 v25261 v20308 v28827 v20304 v28822 v29847 v37424"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16073/m2946 v16638/m2949 v17193/m2951 v1\
    8790/m2953 v17193/m2955 v18790/m2956 v25013/m2958 v27373/m2960 v17493/m2961 v25264/m2964 v2030\
    7/m2966 v28831/m2968 v20307/m2969 v28831/m2970 v29851/m2972 v37429/m2975;v04341/m2937 v06734/m\
    2940 v07807/m2944 v10578/m2945;v16068/m2946 v16627/m2949 v17183/m2951 v18762/m2953 v17183/m295\
    5 v18762/m2956 v25006/m2958 v27352/m2960 v17490/m2961 v25256/m2964 v20299/m2966 v28816/m2968 v\
    20299/m2969 v28816/m2970 v29842/m2972 v37418/m2975;v04371/m2938 v06785/m2941 v07834/m2944 v106\
    55/m2945;v16074/m2947 v16636/m2950 v17194/m2951 v18789/m2953 v17191/m2955 v18780/m2956 v25010/\
    m2958 v27369/m2960 v17494/m2962 v25261/m2965 v20308/m2966 v28827/m2968 v20304/m2969 v28822/m29\
    70 v29847/m2973 v37424/m2975"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows048From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01709 v03233;v04323 v06715 v07787 v1053\
    6;v01749 v03190;v04348 v06728 v07814 v10571"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01709/m359 v03233/m400;v04323/m2671 v06\
    715/m2683 v07787/m2694 v10536/m2704;v01749/m361 v03190/m399;v04348/m2672 v06728/m2684 v07814/m\
    2694 v10571/m2704"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16065 v16624 v17179 v18755 v17179 v187\
    55 v25004 v27347 v17488 v25254 v20296 v28813 v20296 v28813 v29840 v37416;v04348 v06728 v07800 \
    v10550;v16069 v16626 v17184 v18761 v17182 v18758 v25005 v27350 v17491 v25255 v20300 v28815 v20\
    298 v28814 v29841 v37417"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16065/m2946 v16624/m2949 v17179/m2951 \
    v18755/m2953 v17179/m2955 v18755/m2956 v25004/m2958 v27347/m2960 v17488/m2961 v25254/m2964 v20\
    296/m2966 v28813/m2968 v20296/m2969 v28813/m2970 v29840/m2972 v37416/m2975;v04348/m2938 v06728\
    /m2941 v07800/m2944 v10550/m2945;v16069/m2947 v16626/m2950 v17184/m2951 v18761/m2953 v17182/m2\
    955 v18758/m2956 v25005/m2958 v27350/m2960 v17491/m2962 v25255/m2965 v20300/m2966 v28815/m296\
    8 v20298/m2969 v28814/m2970 v29841/m2973 v37417/m2975"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows056From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01720 v03120;v04371 v06778 v07834 v10\
    648"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01720/40132/12430 v03120/40123/12340;\
    v04371/410325/214305 v06778/410235/213405 v07834/510243/213540 v10648/420135/231405"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16074 v16635 v17191 v18779 v17191 v1\
    8779 v25009 v27367 v17494 v25260 v20304 v28821 v20304 v28821 v29846 v37423"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16074/4103526/2153046 v16635/4102536\
    /2135046 v17191/5102643/2136504 v18779/4201635/2315064 v17191/5104326/2154306 v18779/4203516/2\
    513046 v25009/6103524/2153640 v27367/4302615/2531064 v17494/6105243/2146530 v25260/6103245/214\
    3560 v20304/6103452/2163450 v28821/6103542/2163540 v20304/6105234/2145630 v28821/6104235/21453\
    60 v29846/6104253/2146350 v37423/6104523/2156340"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows056From000
end
end
end
