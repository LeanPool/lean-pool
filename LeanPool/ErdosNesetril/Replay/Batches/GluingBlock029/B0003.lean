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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P016
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P018
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P059

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock029.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows032From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03286;v01759 v03286;v03286 v03665;v0\
    3286 v03665;v03323 v03686;v03274 v03641;v03286 v03653;v03286 v03653;v05262 v08838 v08392 v1065\
    6;v01486 v02820;v05276 v08845 v08398 v10663;v00570;v01477 v02855;v04132 v05705 v05705 v07917;v\
    00556;v01514 v02897;v04144 v05726 v05726 v07943;v00534;v01457 v02800;v04127 v05686 v05686 v079\
    11;v01494 v02834;v04138 v05698 v05712 v07923;v00553;v01505 v02883;v02092 v03200;v05283 v08733 \
    v08404 v10670;v00563;v01468 v02841;v02096 v03203;v05220 v08684 v08350 v10628;v02171 v03249;v05\
    290 v08775 v08411 v10677"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751/m6822 v03274/m6855;v01759/m6826 v03286/m6856;v01759\
    /m6827 v03286/m6858;v03286/m6831 v03665/m6859;v03286/m6832 v03665/m6861;v03323/m6831 v03686/m6\
    859;v03274/m6831 v03641/m6859;v03286/m6833 v03653/m6859;v03286/m6834 v03653/m6861;v05262/m687\
    7 v08838/m6883 v08392/m6888 v10656/m6896;v01486/m6817 v02820/m6847;v05276/m6877 v08845/m6883 v\
    08398/m6888 v10663/m6896;v00570/m6485;v01477/m6816 v02855/m6847;v04132/m7193 v05705/m7200 v057\
    05/m7205 v07917/m7211;v00556/m6486;v01514/m6816 v02897/m6847;v04144/m7193 v05726/m7200 v05726/\
    m7205 v07943/m7211;v00534/m6486;v01457/m6816 v02800/m6847;v04127/m7193 v05686/m7200 v05686/m72\
    05 v07911/m7211;v01494/m6816 v02834/m6847;v04138/m7193 v05698/m7200 v05712/m7205 v07923/m7211;\
    v00553/m6485;v01505/m7184 v02883/m7190;v02092/m6812 v03200/m6839;v05283/m7197 v08733/m7202 v08\
    404/m7207 v10670/m7215;v00563/m6486;v01468/m7184 v02841/m7190;v02096/m6813 v03203/m6840;v05220\
    /m7197 v08684/m7202 v08350/m7207 v10628/m7215;v02171/m6812 v03249/m6839;v05290/m7197 v08775/m7\
    202 v08411/m7207 v10677/m7215"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v01819 v03409;v03372 v03718;v03422 v03\
      746;v03492 v03746;v03307 v03665;v03372 v03665;v03422 v03686;v05269 v08810 v08350 v10446;\
      v01560 v02843;v05311 v08817 v08357 v10453;v00630;v01552 v02834;v04156 v05698 v05698 v078\
      79;v00670;v01614 v02918;v04174 v05733 v05733 v07905;v00570;v01477 v02815;v04132 v05693 v\
      05693 v07873;v01572 v02855;v04161 v05705 v05712 v07885;v00617;v01681 v03035;v02113 v0315\
      0;v05381 v08747 v08452 v10516;v00665;v01605 v02961;v02138 v03166;v05255 v08698 v08378 v1\
      0495;v02187 v03179;v05395 v08789 v08458 v10523"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6829 v03356/m6855;v01819/m6828 v03409/m6855;v0337\
    2/m6831 v03718/m6859;v03422/m6832 v03746/m6864;v03492/m6831 v03746/m6865;v03307/m6831 v03665/m\
    6864;v03372/m6833 v03665/m6865;v03422/m6834 v03686/m6868;v05269/m6877 v08810/m6883 v08350/m688\
    9 v10446/m6896;v01560/m6817 v02843/m6846;v05311/m6877 v08817/m6883 v08357/m6889 v10453/m6896;v\
    00630/m6485;v01552/m6816 v02834/m6846;v04156/m7193 v05698/m7199 v05698/m7204 v07879/m7211;v006\
    70/m6486;v01614/m6817 v02918/m6846;v04174/m7194 v05733/m7199 v05733/m7204 v07905/m7211;v00570/\
    m6487;v01477/m6817 v02815/m6847;v04132/m7194 v05693/m7200 v05693/m7205 v07873/m7211;v01572/m68\
    17 v02855/m6846;v04161/m7194 v05705/m7199 v05712/m7204 v07885/m7211;v00617/m6487;v01681/m7185 \
    v03035/m7190;v02113/m6812 v03150/m6839;v05381/m7197 v08747/m7202 v08452/m7207 v10516/m7215;v00\
    665/m6487;v01605/m7184 v02961/m7189;v02138/m6813 v03166/m6841;v05255/m7197 v08698/m7202 v08378\
    /m7207 v10495/m7215;v02187/m6812 v03179/m6841;v05395/m7197 v08789/m7202 v08458/m7208 v10523/m7\
    215"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows032From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v03422 v03746;v03372 v03718;v03492 v03746;\
    v03307 v03665;v03422 v03686;v03372 v03665;v05297 v08852 v08404 v10502;v01639 v02959;v05360 v08\
    873 v08424 v10509;v00670;v01614 v02973;v04174 v05759 v05759 v07962;v00620;v01689 v03049;v0420\
    4 v05802 v05802 v08035;v00556;v01514 v02876;v04144 v05719 v05719 v07930;v01651 v02973;v04191 v\
    05759 v05785 v07994;v00667;v01602 v02906;v02134 v03166;v05318 v08726 v08378 v10460;v00624;v015\
    44 v02822;v02117 v03153;v05227 v08677 v08344 v10439;v02191 v03182;v05325 v08768 v08385 v10467"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6830 v03356/m6857;v03422/m6831 v03746/m6859;v033\
    72/m6832 v03718/m6861;v03492/m6832 v03746/m6863;v03307/m6832 v03665/m6866;v03422/m6833 v03686/\
    m6865;v03372/m6834 v03665/m6867;v05297/m6877 v08852/m6883 v08404/m6889 v10502/m6896;v01639/m68\
    17 v02959/m6847;v05360/m6877 v08873/m6883 v08424/m6889 v10509/m6896;v00670/m6488;v01614/m6816 \
    v02973/m6846;v04174/m7193 v05759/m7199 v05759/m7204 v07962/m7211;v00620/m6486;v01689/m6816 v03\
    049/m6847;v04204/m7193 v05802/m7200 v05802/m7205 v08035/m7211;v00556/m6488;v01514/m6817 v02876\
    /m6847;v04144/m7194 v05719/m7200 v05719/m7205 v07930/m7211;v01651/m6817 v02973/m6847;v04191/m7\
    194 v05759/m7200 v05785/m7205 v07994/m7211;v00667/m6485;v01602/m7185 v02906/m7189;v02134/m681\
    2 v03166/m6839;v05318/m7197 v08726/m7202 v08378/m7208 v10460/m7215;v00624/m6488;v01544/m7185 v\
    02822/m7189;v02117/m6813 v03153/m6840;v05227/m7197 v08677/m7202 v08344/m7207 v10439/m7215;v021\
    91/m6813 v03182/m6842;v05325/m7197 v08768/m7202 v08385/m7208 v10467/m7215"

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
      03767;v03665 v03767;v03686 v03779;v05888 v08942 v08921 v10877;v02315 v03378;v05895 v0894\
      9 v08928 v10884;v00687;v02287 v03350;v04642 v06855 v06855 v08157;v00700;v02339 v03458;v0\
      4658 v06903 v06903 v08191;v00713;v02303 v03367;v04647 v06862 v06862 v08163;v02319 v03387\
      \x3bv04652 v06868 v06875 v08168;v00684;v02394 v03511;v02279 v03338;v05905 v08970 v09048 \
      v10891;v00709;v02334 v03449;v02298 v03359;v05888 v08921 v08942 v10877;v02311 v03375;v059\
      18 v08976 v09055 v10898"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6835 v03759/m6869;v03653/m6835 v03767/m6869;v03\
    665/m6836 v03767/m6871;v03653/m6837 v03767/m6872;v03665/m6838 v03767/m6873;v03686/m6836 v03779\
    /m6870;v05888/m6879 v08942/m6884 v08921/m6890 v10877/m6898;v02315/m6818 v03378/m6848;v05895/m6\
    879 v08949/m6884 v08928/m6890 v10884/m6898;v00687/m6489;v02287/m6818 v03350/m6848;v04642/m719\
    5 v06855/m7201 v06855/m7206 v08157/m7212;v00700/m6491;v02339/m6818 v03458/m6848;v04658/m7195 v\
    06903/m7201 v06903/m7206 v08191/m7212;v00713/m6494;v02303/m6818 v03367/m6848;v04647/m7195 v068\
    62/m7201 v06862/m7206 v08163/m7212;v02319/m6818 v03387/m6848;v04652/m7195 v06868/m7201 v06875/\
    m7206 v08168/m7212;v00684/m6495;v02394/m7187 v03511/m7192;v02279/m6900 v03338/m6843;v05905/m71\
    98 v08970/m7203 v09048/m7209 v10891/m7216;v00709/m6489;v02334/m7186 v03449/m7191;v02298/m6814 \
    v03359/m6843;v05888/m7198 v08921/m7203 v08942/m7209 v10877/m7216;v02311/m6900 v03375/m6843;v05\
    918/m7198 v08976/m7203 v09055/m7209 v10898/m7216"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows040From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03653 v03767;v03686 v0377\
    9;v03665 v03767;v05925 v08988 v08988 v10905;v02378 v03495;v05934 v08995 v09014 v10910;v00700;v\
    02339 v03458;v04658 v06903 v06903 v08191;v00679;v02399 v03515;v04684 v07005 v07005 v08223;v007\
    00;v02339 v03458;v04658 v06903 v06903 v08191;v02383 v03503;v04678 v06935 v06960 v08217;v00709;\
    v02334 v03449;v02298 v03359;v05888 v08921 v08942 v10877;v00690;v02283 v03341;v02283 v03341;v05\
    884 v08908 v08908 v10872;v02315 v03378;v05895 v08928 v08949 v10884"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6908 v03759/m6919;v03665/m6909 v03767/m6923;v0\
    3653/m6910 v03767/m6926;v03686/m6909 v03779/m6920;v03665/m6911 v03767/m6927;v05925/m6879 v0898\
    8/m6884 v08988/m6890 v10905/m6898;v02378/m6819 v03495/m6849;v05934/m6878 v08995/m6884 v09014/m\
    6890 v10910/m6897;v00700/m6491;v02339/m6818 v03458/m6848;v04658/m7195 v06903/m7201 v06903/m720\
    6 v08191/m7212;v00679/m6574;v02399/m6818 v03515/m6917;v04684/m7195 v07005/m7201 v07005/m7206 v\
    08223/m7212;v00700/m6496;v02339/m6819 v03458/m6849;v04658/m7225 v06903/m7237 v06903/m7240 v081\
    91/m7245;v02383/m6818 v03503/m6848;v04678/m7195 v06935/m7201 v06960/m7206 v08217/m7212;v00709/\
    m6489;v02334/m7186 v03449/m7191;v02298/m6814 v03359/m6843;v05888/m7198 v08921/m7203 v08942/m72\
    09 v10877/m7216;v00690/m6491;v02283/m7186 v03341/m7191;v02283/m6815 v03341/m6844;v05884/m7231 \
    v08908/m7203 v08908/m7209 v10872/m7247;v02315/m6815 v03378/m6844;v05895/m7198 v08928/m7203 v08\
    949/m7209 v10884/m7216"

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
      6 v03779;v05930 v08956 v08982 v10780;v02378 v03428;v05934 v08963 v09008 v10787;v00700;v0\
      2339 v03403;v04658 v06882 v06882 v08175;v00695;v02415 v03453;v04689 v06986 v06986 v08191\
      \x3bv00719;v02356 v03416;v04664 v06889 v06889 v08180;v02383 v03432;v04678 v06922 v06947 \
      v08184;v00707;v02411 v03449;v02295 v03289;v05912 v08921 v09034 v10766;v00709;v02334 v033\
      99;v02298 v03292;v05888 v08915 v08935 v10759;v02311 v03310;v05918 v08928 v09041 v10773"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6835 v03767/m6924;v03686/m6913 v03779/m6921;v\
    03746/m6835 v03779/m6922;v03746/m6908 v03779/m6925;v05930/m6879 v08956/m6944 v08982/m6890 v107\
    80/m6897;v02378/m6905 v03428/m6917;v05934/m6941 v08963/m6944 v09008/m6890 v10787/m6897;v00700/\
    m6492;v02339/m6904 v03403/m6917;v04658/m7224 v06882/m7201 v06882/m7206 v08175/m7212;v00695/m64\
    93;v02415/m6818 v03453/m6917;v04689/m7195 v06986/m7201 v06986/m7206 v08191/m7244;v00719/m6493;\
    v02356/m6819 v03416/m6917;v04664/m7225 v06889/m7237 v06889/m7240 v08180/m7245;v02383/m6904 v03\
    432/m6917;v04678/m7224 v06922/m7201 v06947/m7206 v08184/m7244;v00707/m6490;v02411/m7186 v03449\
    /m7221;v02295/m6900 v03289/m6843;v05912/m7198 v08921/m7238 v09034/m7209 v10766/m7216;v00709/m6\
    493;v02334/m7217 v03399/m7191;v02298/m6903 v03292/m6844;v05888/m7230 v08915/m7203 v08935/m720\
    9 v10759/m7216;v02311/m6901 v03310/m6843;v05918/m7230 v08928/m7238 v09041/m7209 v10773/m7216"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows040From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03665 v03767;v05905 v09\
    048 v08970 v10891;v02311 v03375;v05918 v09055 v08976 v10898;v00713;v02303 v03367;v04647 v0686\
    2 v06862 v08163;v00700;v02339 v03458;v04658 v06903 v06903 v08191;v00687;v02287 v03350;v04642 v\
    06855 v06855 v08157;v02319 v03387;v04652 v06868 v06875 v08168;v00703;v02330 v03446;v02330 v034\
    46;v05925 v08988 v08988 v10905;v00709;v02298 v03359;v02334 v03449;v05888 v08942 v08921 v10877;\
    v02378 v03495;v05934 v09014 v08995 v10910"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6913 v03759/m6928;v03665/m6912 v03767/m\
      6929;v03665/m6914 v03767/m6931;v05905/m6879 v09048/m6884 v08970/m6890 v10891/m6898;v0231\
      1/m6906 v03375/m6849;v05918/m6879 v09055/m6884 v08976/m6890 v10898/m6898;v00713/m6494;v0\
      2303/m6818 v03367/m6848;v04647/m7195 v06862/m7201 v06862/m7206 v08163/m7212;v00700/m6496\
      \x3bv02339/m6819 v03458/m6849;v04658/m7225 v06903/m7237 v06903/m7240 v08191/m7245;v00687\
      /m6500;v02287/m6819 v03350/m6849;v04642/m7225 v06855/m7237 v06855/m7240 v08157/m7245;v02\
      319/m6819 v03387/m6849;v04652/m7225 v06868/m7237 v06875/m7240 v08168/m7245;v00703/m6494;\
      v02330/m7187 v03446/m7192;v02330/m6814 v03446/m6843;v05925/m7231 v08988/m7203 v08988/m72\
      09 v10905/m7247;v00709/m6500;v02298/m7187 v03359/m7192;v02334/m6815 v03449/m6844;v05888/\
      m7231 v08942/m7203 v08921/m7209 v10877/m7247;v02378/m6814 v03495/m6843;v05934/m7231 v090\
      14/m7203 v08995/m7209 v10910/m7247"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v03746 v03779;v05912 v09034 v08921 v1\
    0766;v02311 v03310;v05918 v09041 v08928 v10773;v00713;v02303 v03301;v04647 v06817 v06817 v0814\
    1;v00719;v02356 v03330;v04664 v06849 v06849 v08153;v00713;v02303 v03301;v04647 v06817 v06817 v\
    08141;v02319 v03318;v04652 v06824 v06830 v08147;v00698;v02407 v03446;v02327 v03396;v05941 v089\
    88 v09062 v10811;v00721;v02352 v03412;v02352 v03412;v05901 v08956 v08956 v10806;v02375 v03425;\
    v05958 v09014 v09068 v10818"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6837 v03767/m6930;v03746/m6914 v03779/\
      m6933;v05912/m6879 v09034/m6884 v08921/m6949 v10766/m6898;v02311/m6907 v03310/m6849;v059\
      18/m6942 v09041/m6884 v08928/m6949 v10773/m6898;v00713/m6495;v02303/m6904 v03301/m6848;v\
      04647/m7224 v06817/m7201 v06817/m7206 v08141/m7212;v00719/m6574;v02356/m6905 v03330/m691\
      7;v04664/m7226 v06849/m7201 v06849/m7206 v08153/m7212;v00713/m6502;v02303/m6907 v03301/m\
      6849;v04647/m7228 v06817/m7237 v06817/m7240 v08141/m7245;v02319/m6905 v03318/m6848;v0465\
      2/m7226 v06824/m7201 v06830/m7206 v08147/m7212;v00698/m6499;v02407/m7219 v03446/m7222;v0\
      2327/m6900 v03396/m6843;v05941/m7198 v08988/m7238 v09062/m7209 v10811/m7216;v00721/m6748\
      \x3bv02352/m7186 v03412/m7222;v02352/m6815 v03412/m6915;v05901/m7231 v08956/m7203 v08956\
      /m7209 v10806/m7247;v02375/m6900 v03425/m6915;v05958/m7198 v09014/m7238 v09068/m7241 v10\
      818/m7216"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows040From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v05941 v09062 v08988 v10811;v02375 v\
    03425;v05958 v09068 v09014 v10818;v00719;v02356 v03416;v04664 v06889 v06889 v08180;v00695;v024\
    15 v03453;v04689 v06986 v06986 v08191;v00700;v02339 v03403;v04658 v06882 v06882 v08175;v02383 \
    v03432;v04678 v06922 v06947 v08184;v00723;v02348 v03326;v02348 v03412;v05930 v08982 v08956 v10\
    780;v00709;v02298 v03292;v02334 v03399;v05888 v08935 v08915 v10759;v02378 v03428;v05934 v0900\
    8 v08963 v10787"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6910 v03767/m6932;v05941/m6879 v09062/m688\
    4 v08988/m6949 v10811/m6898;v02375/m6907 v03425/m6918;v05958/m6879 v09068/m6944 v09014/m6949 v\
    10818/m6898;v00719/m6501;v02356/m6818 v03416/m6918;v04664/m7195 v06889/m7201 v06889/m7206 v081\
    80/m7212;v00695/m6497;v02415/m6819 v03453/m6918;v04689/m7225 v06986/m7237 v06986/m7240 v08191/\
    m7246;v00700/m6575;v02339/m6906 v03403/m6918;v04658/m7227 v06882/m7237 v06882/m7240 v08175/m72\
    45;v02383/m6907 v03432/m6918;v04678/m7228 v06922/m7237 v06947/m7240 v08184/m7246;v00723/m6495;\
    v02348/m7220 v03326/m7192;v02348/m6900 v03412/m6843;v05930/m7232 v08982/m7203 v08956/m7241 v10\
    780/m7247;v00709/m6501;v02298/m7218 v03292/m7191;v02334/m6902 v03399/m6844;v05888/m7232 v08935\
    /m7203 v08915/m7209 v10759/m7247;v02378/m6903 v03428/m6916;v05934/m7232 v09008/m7203 v08963/m7\
    241 v10787/m7247"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025 v16547 v16924 v18672 v16924 v18672 v24881 \
    v27329 v16533 v25149 v18650 v28303 v18650 v28303 v27318 v37240;v04009 v06181 v05551 v09628;v16\
    026 v16545 v16925 v18669 v16918 v18665 v24875 v27325 v16534 v25144 v18651 v28297 v18643 v2828\
    9 v27311 v37232;v01140;v03978 v06098 v05510 v09637;v15976 v16746 v16746 v19409 v16349 v18255 v\
    24565 v27559 v16349 v24565 v18255 v27559 v17167 v24989 v24989 v35054;v01215;v04016 v06129 v056\
    08 v09705;v15982 v16760 v16760 v19415 v16363 v18267 v24586 v27591 v16363 v24586 v18267 v27591 \
    v17178 v25003 v25003 v35065;v01182;v04003 v06193 v05587 v09672;v15980 v16758 v16758 v19431 v16\
    360 v18261 v24584 v27589 v16360 v24584 v18261 v27589 v17173 v24996 v24996 v35060;v04010 v0618\
    0 v05552 v09630;v15981 v16753 v16759 v19428 v16355 v18254 v24579 v27576 v16361 v24573 v18263 v\
    27583 v17174 v24988 v24998 v35061;v01133;v04912 v08252 v08237 v10363;v03989 v05527 v06077 v096\
    46;v16233 v17682 v18094 v19113 v18087 v19105 v27618 v27943 v21767 v32058 v25752 v32625 v25739 \
    v32615 v37038 v41139;v01214;v04912 v08252 v08249 v10390;v04014 v05604 v06127 v09701;v16233 v17\
    682 v18087 v19105 v18094 v19113 v27618 v27943 v21767 v32058 v25739 v32615 v25752 v32625 v3703\
    8 v41139;v04040 v05569 v06120 v09661;v16238 v17688 v18100 v19120 v18105 v19126 v27625 v27951 v\
    21769 v32068 v25749 v32623 v25753 v32624 v37041 v41140"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025/m7071 v16547/m7072 v16924/m7075 v18672/m70\
    76 v16924/m7078 v18672/m7079 v24881/m7082 v27329/m7083 v16533/m7084 v25149/m7286 v18650/m7088 \
    v28303/m7296 v18650/m7090 v28303/m7092 v27318/m7093 v37240/m7097;v04009/m7223 v06181/m7239 v05\
    551/m7064 v09628/m7068;v16026/m7252 v16545/m7258 v16925/m7075 v18669/m7076 v16918/m7078 v18665\
    /m7079 v24875/m7273 v27325/m7083 v16534/m7280 v25144/m7287 v18651/m7088 v28297/m7296 v18643/m7\
    090 v28289/m7092 v27311/m7094 v37232/m7309;v01140/m6511;v03978/m7060 v06098/m7061 v05510/m706\
    4 v09637/m7067;v15976/m7253 v16746/m7259 v16746/m7264 v19409/m7266 v16349/m7268 v18255/m7270 v\
    24565/m7274 v27559/m7277 v16349/m7281 v24565/m7288 v18255/m7293 v27559/m7297 v17167/m7299 v249\
    89/m7301 v24989/m7304 v35054/m7310;v01215/m6510;v04016/m7060 v06129/m7061 v05608/m7064 v09705/\
    m7068;v15982/m7253 v16760/m7259 v16760/m7264 v19415/m7266 v16363/m7268 v18267/m7271 v24586/m72\
    74 v27591/m7277 v16363/m7281 v24586/m7288 v18267/m7294 v27591/m7297 v17178/m7299 v25003/m7302 \
    v25003/m7305 v35065/m7310;v01182/m6511;v04003/m7060 v06193/m7061 v05587/m7064 v09672/m7068;v15\
    980/m7253 v16758/m7259 v16758/m7264 v19431/m7266 v16360/m7268 v18261/m7271 v24584/m7274 v27589\
    /m7277 v16360/m7281 v24584/m7288 v18261/m7294 v27589/m7297 v17173/m7299 v24996/m7302 v24996/m7\
    305 v35060/m7310;v04010/m7223 v06180/m7239 v05552/m7064 v09630/m7068;v15981/m7254 v16753/m726\
    0 v16759/m7264 v19428/m7266 v16355/m7268 v18254/m7271 v24579/m7274 v27576/m7277 v16361/m7282 v\
    24573/m7289 v18263/m7294 v27583/m7297 v17174/m7299 v24988/m7302 v24998/m7305 v35061/m7310;v011\
    33/m6511;v04912/m7235 v08252/m7242 v08237/m7249 v10363/m7251;v03989/m6616 v05527/m6621 v06077/\
    m7062 v09646/m7065;v16233/m7255 v17682/m7261 v18094/m7265 v19113/m7267 v18087/m7269 v19105/m72\
    72 v27618/m7275 v27943/m7278 v21767/m7283 v32058/m7290 v25752/m7295 v32625/m7298 v25739/m7300 \
    v32615/m7303 v37038/m7306 v41139/m7311;v01214/m6511;v04912/m7236 v08252/m7243 v08249/m7249 v10\
    390/m7251;v04014/m6616 v05604/m6621 v06127/m7062 v09701/m7066;v16233/m7257 v17682/m7263 v18087\
    /m7265 v19105/m7267 v18094/m7269 v19113/m7272 v27618/m7276 v27943/m7279 v21767/m7285 v32058/m7\
    292 v25739/m7295 v32615/m7298 v25752/m7300 v32625/m7303 v37038/m7308 v41139/m7314;v04040/m705\
    9 v05569/m6621 v06120/m7063 v09661/m7066;v16238/m7256 v17688/m7262 v18100/m7265 v19120/m7267 v\
    18105/m7269 v19126/m7272 v27625/m7275 v27951/m7278 v21769/m7284 v32068/m7291 v25749/m7295 v326\
    23/m7298 v25753/m7300 v32624/m7303 v37041/m7306 v41140/m7312"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows040From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963 v02454;v04034 v06174 v05558 v09635;v\
      00361;v00923 v02447;v03847 v04861 v04861 v07305;v00444;v00983 v02490;v03867 v04883 v0488\
      3 v07322;v00360;v00922 v02446;v03846 v04860 v04860 v07304;v00967 v02459;v03862 v04866 v0\
      4871 v07311;v00346;v01192 v02643;v01154 v02576;v04919 v08259 v08304 v10298;v00434;v0122\
      6 v02677;v01235 v02686;v04925 v08266 v08265 v10291;v01269 v02670;v04935 v08290 v08323 v1\
      0305"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963/m6578 v02454/m6667;v04034/m6617 v06174/m6\
    620 v05558/m6622 v09635/m6625;v00361/m6473;v00923/m6576 v02447/m6666;v03847/m7111 v04861/m714\
    2 v04861/m7150 v07305/m7132;v00444/m6474;v00983/m6578 v02490/m6667;v03867/m7113 v04883/m7143 v\
    04883/m7151 v07322/m7133;v00360/m6474;v00922/m6578 v02446/m6600;v03846/m7113 v04860/m7124 v048\
    60/m7129 v07304/m7133;v00967/m6578 v02459/m6667;v03862/m7113 v04866/m7143 v04871/m7151 v07311/\
    m7133;v00346/m6473;v01192/m6582 v02643/m6604;v01154/m6511 v02576/m6596;v04919/m7117 v08259/m71\
    26 v08304/m7131 v10298/m7134;v00434/m6474;v01226/m6583 v02677/m6604;v01235/m6510 v02686/m6596;\
    v04925/m7229 v08266/m7127 v08265/m7130 v10291/m7135;v01269/m6511 v02670/m6596;v04935/m7117 v08\
    290/m7126 v08323/m7131 v10305/m7134"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030 v16544 v16919 v18664 v16919 v18664 v2487\
    4 v27324 v16539 v25143 v18644 v28288 v18644 v28288 v27310 v37231;v01161;v03985 v06092 v05517 v\
    09630;v15977 v16745 v16745 v19407 v16350 v18254 v24563 v27556 v16350 v24563 v18254 v27556 v171\
    69 v24988 v24988 v35046;v01231;v04042 v06123 v05636 v09691;v15986 v16755 v16755 v19413 v16368 \
    v18265 v24575 v27570 v16368 v24575 v18265 v27570 v17189 v25002 v25002 v35052;v01203;v04010 v06\
    180 v05594 v09677;v15981 v16753 v16753 v19424 v16361 v18262 v24573 v27568 v16361 v24573 v1826\
    2 v27568 v17175 v24997 v24997 v35047;v04035 v06173 v05559 v09637;v15985 v16752 v16754 v19423 v\
    16356 v18255 v24572 v27566 v16366 v24571 v18263 v27567 v17181 v24989 v24998 v35048;v01154;v049\
    19 v08259 v08244 v10370;v03995 v05520 v06083 v09639;v16234 v17683 v18096 v19110 v18088 v19106 \
    v27616 v27941 v21772 v32059 v25779 v32604 v25740 v32616 v37044 v41129;v01235;v04925 v08266 v08\
    282 v10397;v04020 v05597 v06152 v09694;v16235 v17684 v18089 v19102 v18095 v19114 v27614 v2793\
    9 v21774 v32060 v25746 v32599 v25759 v32630 v37050 v41128;v04047 v05562 v06145 v09654;v16239 v\
    17689 v18102 v19117 v18106 v19127 v27623 v27949 v21779 v32073 v25767 v32602 v25760 v32629 v370\
    46 v41130"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030/m7071 v16544/m7072 v16919/m7075 v18664/m\
    7076 v16919/m7078 v18664/m7079 v24874/m7082 v27324/m7083 v16539/m7084 v25143/m7286 v18644/m708\
    8 v28288/m7296 v18644/m7090 v28288/m7092 v27310/m7093 v37231/m7097;v01161/m6511;v03985/m7060 v\
    06092/m7061 v05517/m7064 v09630/m7067;v15977/m7253 v16745/m7259 v16745/m7264 v19407/m7266 v163\
    50/m7268 v18254/m7270 v24563/m7274 v27556/m7277 v16350/m7281 v24563/m7288 v18254/m7293 v27556/\
    m7297 v17169/m7299 v24988/m7301 v24988/m7304 v35046/m7310;v01231/m6510;v04042/m7060 v06123/m70\
    61 v05636/m7064 v09691/m7067;v15986/m7253 v16755/m7259 v16755/m7264 v19413/m7266 v16368/m7268 \
    v18265/m7270 v24575/m7274 v27570/m7277 v16368/m7281 v24575/m7288 v18265/m7293 v27570/m7297 v17\
    189/m7299 v25002/m7301 v25002/m7304 v35052/m7310;v01203/m6511;v04010/m7060 v06180/m7061 v05594\
    /m7064 v09677/m7067;v15981/m7253 v16753/m7259 v16753/m7264 v19424/m7266 v16361/m7268 v18262/m7\
    270 v24573/m7274 v27568/m7277 v16361/m7281 v24573/m7288 v18262/m7293 v27568/m7297 v17175/m729\
    9 v24997/m7301 v24997/m7304 v35047/m7310;v04035/m7060 v06173/m7061 v05559/m7064 v09637/m7068;v\
    15985/m7253 v16752/m7259 v16754/m7264 v19423/m7266 v16356/m7268 v18255/m7271 v24572/m7274 v275\
    66/m7277 v16366/m7281 v24571/m7288 v18263/m7293 v27567/m7297 v17181/m7299 v24989/m7302 v24998/\
    m7304 v35048/m7310;v01154/m6511;v04919/m7233 v08259/m7242 v08244/m7248 v10370/m7251;v03995/m66\
    16 v05520/m6621 v06083/m7062 v09639/m7065;v16234/m7255 v17683/m7261 v18096/m7265 v19110/m7267 \
    v18088/m7269 v19106/m7272 v27616/m7275 v27941/m7278 v21772/m7283 v32059/m7290 v25779/m7295 v32\
    604/m7298 v25740/m7300 v32616/m7303 v37044/m7306 v41129/m7313;v01235/m6510;v04925/m7234 v08266\
    /m7243 v08282/m7249 v10397/m7250;v04020/m6616 v05597/m6621 v06152/m7062 v09694/m7066;v16235/m7\
    257 v17684/m7263 v18089/m7265 v19102/m7267 v18095/m7269 v19114/m7272 v27614/m7276 v27939/m727\
    9 v21774/m7285 v32060/m7292 v25746/m7295 v32599/m7298 v25759/m7300 v32630/m7303 v37050/m7308 v\
    41128/m7313;v04047/m7059 v05562/m6621 v06145/m7063 v09654/m7066;v16239/m7256 v17689/m7262 v181\
    02/m7265 v19117/m7267 v18106/m7269 v19127/m7272 v27623/m7275 v27949/m7278 v21779/m7284 v32073/\
    m7291 v25767/m7295 v32602/m7298 v25760/m7300 v32629/m7303 v37046/m7307 v41130/m7313"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock029.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows048From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083;v00303;v00891;v00095;v00397;v00940;v001\
    12;v00327;v00903;v00362;v00924;v00088;v00458;v00287;v01171;v00105;v00378;v00316;v01129;v00346;\
    v01192"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083/m6465;v00303/m6473;v00891/m6576;v00095/\
    m6466;v00397/m6473;v00940/m6576;v00112/m6467;v00327/m6473;v00903/m6576;v00362/m6473;v00924/m65\
    76;v00088/m6465;v00458/m6479;v00287/m6471;v01171/m6640;v00105/m6466;v00378/m6479;v00316/m6472;\
    v01129/m6640;v00346/m6471;v01192/m6640"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891 v02435;v03838 v04857 v04857 v0733\
      0;v00397;v00940 v02476;v03853 v04879 v04879 v07355;v00327;v00903 v02460;v03842 v04867 v0\
      4867 v07335;v00924 v02448;v03848 v04862 v04873 v07342;v00297;v01180 v02733;v01117 v02560\
      \x3bv04908 v08232 v08299 v10376;v00391;v01214 v02746;v01133 v02597;v04912 v08237 v08249 \
      v10362;v01154 v02576;v04919 v08244 v08304 v10383"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891/m6576 v02435/m6597;v03838/m7111 v04857\
    /m7121 v04857/m7128 v07330/m7132;v00397/m6473;v00940/m6576 v02476/m6597;v03853/m7111 v04879/m7\
    121 v04879/m7128 v07355/m7132;v00327/m6473;v00903/m6576 v02460/m6597;v03842/m7111 v04867/m712\
    1 v04867/m7128 v07335/m7132;v00924/m6577 v02448/m6598;v03848/m7112 v04862/m7122 v04873/m7128 v\
    07342/m7132;v00297/m6473;v01180/m6582 v02733/m6604;v01117/m6510 v02560/m6595;v04908/m7115 v082\
    32/m7126 v08299/m7130 v10376/m7134;v00391/m6473;v01214/m6583 v02746/m6605;v01133/m6510 v02597/\
    m6595;v04912/m7116 v08237/m7127 v08249/m7130 v10362/m7134;v01154/m6510 v02576/m6595;v04919/m71\
    15 v08244/m7126 v08304/m7130 v10383/m7134"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows048From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948 v16203 v16203 v16840 v16203 v168\
      40 v24455 v24608 v16203 v24455 v16840 v24608 v16840 v24608 v24608 v34707;v00940;v03853 v\
      04879 v04879 v07355;v15951 v16207 v16207 v16845 v16207 v16845 v24458 v24613 v16207 v2445\
      8 v16845 v24613 v16845 v24613 v24613 v34710;v00903;v03842 v04867 v04867 v07335;v15949 v1\
      6205 v16205 v16841 v16205 v16841 v24457 v24609 v16205 v24457 v16841 v24609 v16841 v2460\
      9 v24609 v34708;v03848 v04862 v04862 v07307;v15950 v16204 v16206 v16842 v16204 v16835 v2\
      4456 v24601 v16206 v24456 v16843 v24610 v16842 v24601 v24610 v34702;v00885;v04001 v0558\
      3 v05583 v07751;v03970 v05492 v05492 v07713;v16230 v18083 v18091 v25647 v18083 v20033 v2\
      7610 v29699 v18091 v27610 v20040 v29718 v25647 v29699 v29718 v36140;v00934;v04014 v0560\
      4 v05604 v07777;v03989 v05527 v05527 v07745;v16233 v18087 v18094 v25652 v18087 v20038 v2\
      7618 v29707 v18094 v27618 v20044 v29724 v25652 v29707 v29724 v36147;v03995 v05520 v0552\
      0 v07732;v16234 v18088 v18096 v25653 v18088 v20039 v27616 v29706 v18096 v27616 v20042 v2\
      9721 v25653 v29706 v29721 v36145"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948/m7330 v16203/m7335 v16203/m7340 \
      v16840/m7344 v16203/m7348 v16840/m7353 v24455/m7356 v24608/m7362 v16203/m7365 v24455/m73\
      69 v16840/m7375 v24608/m7378 v16840/m7382 v24608/m7386 v24608/m7389 v34707/m7393;v00940/\
      m6576;v03853/m7111 v04879/m7128 v04879/m7321 v07355/m7327;v15951/m7330 v16207/m7335 v162\
      07/m7340 v16845/m7344 v16207/m7348 v16845/m7353 v24458/m7356 v24613/m7362 v16207/m7365 v\
      24458/m7369 v16845/m7375 v24613/m7378 v16845/m7382 v24613/m7386 v24613/m7389 v34710/m739\
      3;v00903/m6576;v03842/m7111 v04867/m7128 v04867/m7321 v07335/m7327;v15949/m7330 v16205/m\
      7335 v16205/m7340 v16841/m7344 v16205/m7348 v16841/m7353 v24457/m7356 v24609/m7362 v1620\
      5/m7365 v24457/m7369 v16841/m7375 v24609/m7378 v16841/m7382 v24609/m7386 v24609/m7389 v3\
      4708/m7393;v03848/m7315 v04862/m7317 v04862/m7322 v07307/m7327;v15950/m7331 v16204/m733\
      6 v16206/m7341 v16842/m7344 v16204/m7349 v16835/m7353 v24456/m7357 v24601/m7362 v16206/m\
      7366 v24456/m7370 v16843/m7375 v24610/m7379 v16842/m7382 v24601/m7386 v24610/m7390 v3470\
      2/m7394;v00885/m6576;v04001/m7316 v05583/m7319 v05583/m7325 v07751/m7329;v03970/m6617 v0\
      5492/m6622 v05492/m7320 v07713/m7326;v16230/m7333 v18083/m7339 v18091/m7343 v25647/m734\
      6 v18083/m7352 v20033/m7355 v27610/m7360 v29699/m7364 v18091/m7368 v27610/m7373 v20040/m\
      7377 v29718/m7381 v25647/m7384 v29699/m7388 v29718/m7392 v36140/m7396;v00934/m6576;v0401\
      4/m7316 v05604/m7319 v05604/m7325 v07777/m7329;v03989/m6617 v05527/m6622 v05527/m7320 v0\
      7745/m7326;v16233/m7333 v18087/m7339 v18094/m7343 v25652/m7346 v18087/m7352 v20038/m735\
      5 v27618/m7360 v29707/m7364 v18094/m7368 v27618/m7373 v20044/m7377 v29724/m7381 v25652/m\
      7384 v29707/m7388 v29724/m7392 v36147/m7396;v03995/m6617 v05520/m6622 v05520/m7320 v0773\
      2/m7326;v16234/m7333 v18088/m7339 v18096/m7343 v25653/m7346 v18088/m7352 v20039/m7355 v2\
      7616/m7360 v29706/m7364 v18096/m7368 v27616/m7373 v20042/m7377 v29721/m7381 v25653/m738\
      4 v29706/m7388 v29721/m7392 v36145/m7396"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00073;v00469;v00996;v00095;v00397;v00940;v\
    00445;v00984;v00105;v00378;v00316;v01129;v00086;v00284;v00284;v01113;v00343;v01150"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00073/m6466;v00469/m6473;v00996/m6576;v000\
    95/m6468;v00397/m6474;v00940/m6578;v00445/m6473;v00984/m6576;v00105/m6466;v00378/m6479;v00316/\
    m6472;v01129/m6640;v00086/m6466;v00284/m6479;v00284/m6472;v01113/m6641;v00343/m6472;v01150/m66\
    40"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows048From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00996 v02504;v03872 v04899 v04899 v0\
      7406;v00397;v00940 v02476;v03853 v04879 v04879 v07355;v00984 v02492;v03868 v04885 v0489\
      4 v07384;v00391;v01214 v02746;v01133 v02597;v04912 v08237 v08249 v10362;v00465;v01175 v0\
      2728;v01175 v02728;v04907 v08230 v08230 v10356;v01196 v02652;v04918 v08242 v08256 v10369"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00996/m6576 v02504/m6597;v03872/m7111 v04\
    899/m7121 v04899/m7128 v07406/m7132;v00397/m6474;v00940/m6578 v02476/m6600;v03853/m7113 v04879\
    /m7124 v04879/m7129 v07355/m7133;v00984/m6577 v02492/m6599;v03868/m7112 v04885/m7123 v04894/m7\
    128 v07384/m7132;v00391/m6473;v01214/m6583 v02746/m6605;v01133/m6510 v02597/m6595;v04912/m711\
    6 v08237/m7127 v08249/m7130 v10362/m7134;v00465/m6473;v01175/m6583 v02728/m6605;v01175/m6510 v\
    02728/m6595;v04907/m7116 v08230/m7127 v08230/m7130 v10356/m7135;v01196/m6510 v02652/m6595;v049\
    18/m7116 v08242/m7127 v08256/m7130 v10369/m7134"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15955 v16212 v16212 v16858 v16212 v1685\
    8 v24460 v24626 v16212 v24460 v16858 v24626 v16858 v24626 v24626 v34715;v00940;v03853 v04879 v\
    04879 v07355;v15951 v16207 v16207 v16845 v16207 v16845 v24458 v24613 v16207 v24458 v16845 v246\
    13 v16845 v24613 v24613 v34710;v03868 v04885 v04885 v07324;v15954 v16208 v16211 v16851 v16208 \
    v16839 v24459 v24607 v16211 v24459 v16854 v24619 v16851 v24607 v24619 v34706;v00934;v04014 v05\
    604 v05604 v07777;v03989 v05527 v05527 v07745;v16233 v18087 v18094 v25652 v18087 v20038 v2761\
    8 v29707 v18094 v27618 v20044 v29724 v25652 v29707 v29724 v36147;v00992;v04053 v05667 v05667 v\
    07863;v04053 v05667 v05667 v07863;v16240 v18109 v18109 v25664 v18109 v20061 v27634 v29751 v181\
    09 v27634 v20061 v29751 v25664 v29751 v29751 v36164;v04059 v05653 v05653 v07837;v16241 v18110 \
    v18111 v25665 v18110 v20062 v27630 v29749 v18111 v27630 v20055 v29742 v25665 v29749 v29742 v36\
    158"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15955/m7330 v16212/m7335 v16212/m7340 v1\
    6858/m7344 v16212/m7348 v16858/m7353 v24460/m7356 v24626/m7362 v16212/m7365 v24460/m7369 v1685\
    8/m7375 v24626/m7378 v16858/m7382 v24626/m7386 v24626/m7389 v34715/m7393;v00940/m6578;v03853/m\
    7113 v04879/m7129 v04879/m7324 v07355/m7328;v15951/m7332 v16207/m7338 v16207/m7342 v16845/m734\
    5 v16207/m7351 v16845/m7354 v24458/m7359 v24613/m7363 v16207/m7367 v24458/m7372 v16845/m7376 v\
    24613/m7380 v16845/m7383 v24613/m7387 v24613/m7391 v34710/m7395;v03868/m7315 v04885/m7318 v048\
    85/m7323 v07324/m7327;v15954/m7331 v16208/m7337 v16211/m7341 v16851/m7344 v16208/m7350 v16839/\
    m7353 v24459/m7358 v24607/m7362 v16211/m7366 v24459/m7371 v16854/m7375 v24619/m7379 v16851/m73\
    82 v24607/m7386 v24619/m7390 v34706/m7394;v00934/m6576;v04014/m7316 v05604/m7319 v05604/m7325 \
    v07777/m7329;v03989/m6617 v05527/m6622 v05527/m7320 v07745/m7326;v16233/m7333 v18087/m7339 v18\
    094/m7343 v25652/m7346 v18087/m7352 v20038/m7355 v27618/m7360 v29707/m7364 v18094/m7368 v27618\
    /m7373 v20044/m7377 v29724/m7381 v25652/m7384 v29707/m7388 v29724/m7392 v36147/m7396;v00992/m6\
    576;v04053/m7316 v05667/m7319 v05667/m7325 v07863/m7329;v04053/m6617 v05667/m6622 v05667/m732\
    0 v07863/m7326;v16240/m7334 v18109/m7339 v18109/m7343 v25664/m7347 v18109/m7352 v20061/m7355 v\
    27634/m7360 v29751/m7364 v18109/m7368 v27634/m7373 v20061/m7377 v29751/m7381 v25664/m7385 v297\
    51/m7388 v29751/m7392 v36164/m7396;v04059/m6617 v05653/m6622 v05653/m7320 v07837/m7326;v16241/\
    m7333 v18110/m7339 v18111/m7343 v25665/m7346 v18110/m7352 v20062/m7355 v27630/m7361 v29749/m73\
    64 v18111/m7368 v27630/m7374 v20055/m7377 v29742/m7381 v25665/m7384 v29749/m7388 v29742/m7392 \
    v36158/m7397"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows048From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083;v00303;v00891;v00362;v00924;v0010\
    9;v00381;v00381;v01210;v00105;v00316;v00378;v01129;v00434;v01226"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083/m6470;v00303/m6474;v00891/m6578;v\
    00362/m6474;v00924/m6578;v00109/m6467;v00381/m6480;v00381/m6471;v01210/m6641;v00105/m6468;v003\
    16/m6479;v00378/m6472;v01129/m6641;v00434/m6472;v01226/m6641"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891 v02435;v03838 v04857 v04857 v073\
    30;v00924 v02448;v03848 v04862 v04873 v07342;v00323;v01138 v02602;v01138 v02602;v04913 v08251 \
    v08251 v10389;v00391;v01133 v02597;v01214 v02746;v04912 v08249 v08237 v10362;v01235 v02686;v04\
    925 v08282 v08265 v10395"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891/m6578 v02435/m6600;v03838/m\
      7113 v04857/m7124 v04857/m7129 v07330/m7133;v00924/m6579 v02448/m6601;v03848/m7114 v0486\
      2/m7125 v04873/m7129 v07342/m7133;v00323/m6473;v01138/m6582 v02602/m6604;v01138/m6511 v0\
      2602/m6596;v04913/m7118 v08251/m7126 v08251/m7131 v10389/m7135;v00391/m6474;v01133/m658\
      3 v02597/m6605;v01214/m6510 v02746/m6595;v04912/m7229 v08249/m7127 v08237/m7130 v10362/m\
      7135;v01235/m6511 v02686/m6595;v04925/m7119 v08282/m7127 v08265/m7131 v10395/m7135"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows056From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948 v16203 v16203 v16840 v1620\
      3 v16840 v24455 v24608 v16203 v24455 v16840 v24608 v16840 v24608 v24608 v34707;v03848 v0\
      4862 v04862 v07307;v15950 v16204 v16206 v16842 v16204 v16835 v24456 v24601 v16206 v2445\
      6 v16843 v24610 v16842 v24601 v24610 v34702;v00899;v03976 v05506 v05506 v07719;v03976 v0\
      5506 v05506 v07719;v16231 v18084 v18084 v25648 v18084 v20034 v27611 v29701 v18084 v2761\
      1 v20034 v29701 v25648 v29701 v29701 v36141;v00934;v03989 v05527 v05527 v07745;v04014 v0\
      5604 v05604 v07777;v16233 v18094 v18087 v25652 v18094 v20044 v27618 v29724 v18087 v2761\
      8 v20038 v29707 v25652 v29724 v29707 v36147;v04020 v05597 v05597 v07764;v16235 v18095 v1\
      8089 v25654 v18095 v20045 v27614 v29723 v18089 v27614 v20036 v29704 v25654 v29723 v2970\
      4 v36143"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948/m7332 v16203/m7338 v16203/m734\
    2 v16840/m7345 v16203/m7351 v16840/m7354 v24455/m7359 v24608/m7363 v16203/m7367 v24455/m7372 v\
    16840/m7376 v24608/m7380 v16840/m7383 v24608/m7387 v24608/m7391 v34707/m7395;v03848/m7398 v048\
    62/m7401 v04862/m7403 v07307/m7328;v15950/m7411 v16204/m7415 v16206/m7419 v16842/m7345 v16204/\
    m7422 v16835/m7354 v24456/m7426 v24601/m7363 v16206/m7431 v24456/m7435 v16843/m7376 v24610/m74\
    39 v16842/m7383 v24601/m7387 v24610/m7443 v34702/m7446;v00899/m6576;v03976/m7316 v05506/m7319 \
    v05506/m7325 v07719/m7329;v03976/m6617 v05506/m6622 v05506/m7320 v07719/m7326;v16231/m7334 v18\
    084/m7339 v18084/m7343 v25648/m7347 v18084/m7352 v20034/m7355 v27611/m7360 v29701/m7364 v18084\
    /m7368 v27611/m7373 v20034/m7377 v29701/m7381 v25648/m7385 v29701/m7388 v29701/m7392 v36141/m7\
    396;v00934/m6578;v03989/m7316 v05527/m7319 v05527/m7325 v07745/m7329;v04014/m6617 v05604/m662\
    2 v05604/m7320 v07777/m7326;v16233/m7334 v18094/m7339 v18087/m7343 v25652/m7347 v18094/m7352 v\
    20044/m7355 v27618/m7361 v29724/m7364 v18087/m7368 v27618/m7374 v20038/m7377 v29707/m7381 v256\
    52/m7385 v29724/m7388 v29707/m7392 v36147/m7397;v04020/m6617 v05597/m6622 v05597/m7320 v07764/\
    m7326;v16235/m7334 v18095/m7339 v18089/m7343 v25654/m7347 v18095/m7352 v20045/m7355 v27614/m73\
    61 v29723/m7364 v18089/m7368 v27614/m7374 v20036/m7377 v29704/m7381 v25654/m7385 v29723/m7388 \
    v29704/m7392 v36143/m7397"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00968 v02460;v03863 v04867 v04873 v0\
    7313;v00356;v01201 v02657;v01159 v02581;v04920 v08258 v08306 v10296;v00441;v01230 v02691;v0123\
    0 v02691;v04924 v08263 v08263 v10290;v01269 v02670;v04935 v08289 v08323 v10303"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00968/m6576 v02460/m6666;v03863/m711\
    1 v04867/m7142 v04873/m7150 v07313/m7132;v00356/m6473;v01201/m6582 v02657/m6604;v01159/m6511 v\
    02581/m6596;v04920/m7117 v08258/m7126 v08306/m7131 v10296/m7134;v00441/m6473;v01230/m6583 v026\
    91/m6604;v01230/m6510 v02691/m6596;v04924/m7116 v08263/m7127 v08263/m7130 v10290/m7135;v01269/\
    m6510 v02670/m6595;v04935/m7115 v08289/m7126 v08323/m7130 v10303/m7134"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows056From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 058 starting at column 000. -/
noncomputable def Row058From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15953 v16205 v16206 v16836 v16206 v\
    16836 v24456 v24600 v16210 v24457 v16848 v24603 v16848 v24603 v24615 v34703;v00917;v04008 v055\
    48 v05590 v07758;v03983 v05499 v05513 v07726;v16232 v18085 v18092 v25642 v18086 v20035 v27612 \
    v29700 v18093 v27613 v20041 v29710 v25649 v29702 v29719 v36142;v00979;v04040 v05569 v05632 v07\
    818;v04040 v05569 v05632 v07818;v16238 v18100 v18100 v25645 v18105 v20051 v27625 v29716 v1810\
    5 v27625 v20051 v29716 v25657 v29731 v29731 v36153;v04047 v05562 v05625 v07797;v16239 v18101 v\
    18102 v25646 v18106 v20052 v27623 v29715 v18107 v27621 v20048 v29713 v25658 v29730 v29728 v361\
    50"

/-- The serialization and relabeling witnesses for row 058 from column 000. -/
noncomputable def Row058From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15953/m7410 v16205/m7414 v16206/m74\
    18 v16836/m7344 v16206/m7350 v16836/m7353 v24456/m7425 v24600/m7362 v16210/m7430 v24457/m7434 \
    v16848/m7375 v24603/m7378 v16848/m7382 v24603/m7386 v24615/m7389 v34703/m7393;v00917/m6576;v04\
    008/m7316 v05548/m7319 v05590/m7325 v07758/m7329;v03983/m6617 v05499/m6622 v05513/m7320 v07726\
    /m7326;v16232/m7333 v18085/m7339 v18092/m7343 v25642/m7346 v18086/m7352 v20035/m7355 v27612/m7\
    360 v29700/m7364 v18093/m7368 v27613/m7373 v20041/m7377 v29710/m7381 v25649/m7384 v29702/m738\
    8 v29719/m7392 v36142/m7396;v00979/m6576;v04040/m7316 v05569/m7319 v05632/m7325 v07818/m7329;v\
    04040/m6617 v05569/m6622 v05632/m7320 v07818/m7326;v16238/m7334 v18100/m7339 v18100/m7343 v256\
    45/m7347 v18105/m7352 v20051/m7355 v27625/m7360 v29716/m7364 v18105/m7368 v27625/m7374 v20051/\
    m7377 v29716/m7381 v25657/m7385 v29731/m7388 v29731/m7392 v36153/m7396;v04047/m6617 v05562/m66\
    22 v05625/m7320 v07797/m7326;v16239/m7333 v18101/m7339 v18102/m7343 v25646/m7346 v18106/m7352 \
    v20052/m7355 v27623/m7360 v29715/m7364 v18107/m7368 v27621/m7374 v20048/m7377 v29713/m7381 v25\
    658/m7384 v29730/m7388 v29728/m7392 v36150/m7397"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080;v00464;v00294;v01181;v00108;\
    v00392;v00322;v01139;v00353;v01202"

/-- The serialization and relabeling witnesses for row 059 from column 000. -/
noncomputable def Row059From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080/m6467;v00464/m6480;v00294/m6\
    471;v01181/m6640;v00108/m6465;v00392/m6479;v00322/m6471;v01139/m6640;v00353/m6471;v01202/m6640"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows056From000
end
end
end

/- ENReplay.Batches.GluingBlock029.B0005 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows056From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 060 starting at column 000. -/
noncomputable def Row060From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991 v02495;v01181 v02736;v0405\
    4 v06111 v05670 v09737;v00392;v00935 v02471;v01139 v02605;v03990 v06080 v05530 v09650;v01202 v\
    02660;v04060 v06117 v05656 v09718"

/-- The serialization and relabeling witnesses for row 060 from column 000. -/
noncomputable def Row060From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991/m6656 v02495/m6710;v01181/m\
    6640 v02736/m6674;v04054/m7141 v06111/m7149 v05670/m7156 v09737/m7161;v00392/m6479;v00935/m665\
    4 v02471/m6708;v01139/m6640 v02605/m6674;v03990/m7141 v06080/m7149 v05530/m7156 v09650/m7161;v\
    01202/m6640 v02660/m6674;v04060/m7141 v06117/m7149 v05656/m7156 v09718/m7161"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882 v02422;v04002 v05586 v0619\
    4 v09670;v00322;v01139 v02605;v00898 v02451;v03977 v05509 v06099 v09636;v00913 v02438;v04009 v\
    05593 v06181 v09676"

/-- The serialization and relabeling witnesses for row 061 from column 000. -/
noncomputable def Row061From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882/m6506 v02422/m6528;v04002/\
    m7099 v05586/m7102 v06194/m7104 v09670/m7107;v00322/m6471;v01139/m6516 v02605/m6539;v00898/m65\
    06 v02451/m6528;v03977/m7099 v05509/m7102 v06099/m7104 v09636/m7108;v00913/m6507 v02438/m6529;\
    v04009/m7100 v05593/m7102 v06181/m7105 v09676/m7107"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows056From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 062 starting at column 000. -/
noncomputable def Row062From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025 v16533 v16924 v1865\
      0 v16924 v18650 v24881 v27318 v16547 v25149 v18672 v28303 v18672 v28303 v27329 v37240;v0\
      1139;v03990 v06080 v05530 v09650;v03977 v05509 v06099 v09636;v16023 v16528 v16914 v1863\
      5 v16914 v18635 v24871 v27304 v16531 v25140 v18639 v28284 v18639 v28284 v27306 v37227;v0\
      4009 v05551 v06181 v09628;v16026 v16534 v16918 v18643 v16925 v18651 v24875 v27311 v1654\
      5 v25144 v18665 v28289 v18669 v28297 v27325 v37232"

/-- The serialization and relabeling witnesses for row 062 from column 000. -/
noncomputable def Row062From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025/m7412 v16533/m7416 v\
      16924/m7420 v18650/m7421 v16924/m7423 v18650/m7424 v24881/m7427 v27318/m7429 v16547/m743\
      2 v25149/m7436 v18672/m7438 v28303/m7440 v18672/m7441 v28303/m7442 v27329/m7444 v37240/m\
      7447;v01139/m6640;v03990/m7400 v06080/m7402 v05530/m7406 v09650/m7409;v03977/m6725 v0550\
      9/m6737 v06099/m7404 v09636/m7408;v16023/m7412 v16528/m7416 v16914/m7420 v18635/m7421 v1\
      6914/m7423 v18635/m7424 v24871/m7427 v27304/m7429 v16531/m7432 v25140/m7436 v18639/m743\
      8 v28284/m7440 v18639/m7441 v28284/m7442 v27306/m7444 v37227/m7447;v04009/m7399 v05551/m\
      6737 v06181/m7405 v09628/m7407;v16026/m7413 v16534/m7417 v16918/m7420 v18643/m7421 v1692\
      5/m7423 v18651/m7424 v24875/m7428 v27311/m7429 v16545/m7433 v25144/m7437 v18665/m7438 v2\
      8289/m7440 v18669/m7441 v28297/m7442 v27325/m7445 v37232/m7448"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00090;v00298;v00298;v01119;v00\
    357;v01160"

/-- The serialization and relabeling witnesses for row 063 from column 000. -/
noncomputable def Row063From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00090/m6466;v00298/m6479;v0029\
    8/m6472;v01119/m6641;v00357/m6472;v01160/m6640"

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

end EN.Certificate.ReplayGluingRows.Block029.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows064From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 064 starting at column 000. -/
noncomputable def Row064From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886 v02430;v01119 v02564;v0\
    3971 v06074 v05495 v09617;v01160 v02584;v03996 v06086 v05523 v09643"

/-- The serialization and relabeling witnesses for row 064 from column 000. -/
noncomputable def Row064From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886/m6654 v02430/m6708;v011\
    19/m6641 v02564/m6675;v03971/m7141 v06074/m7149 v05495/m7156 v09617/m7161;v01160/m6640 v02584/\
    m6674;v03996/m7141 v06086/m7149 v05523/m7156 v09643/m7161"

/-- The block column at an offset from column 000 in row 064. -/
noncomputable def Row064From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 064 from column 000. -/
def Row064From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 64) (Row064From000Column j)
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
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row064From000Check j hupper)



/-- The pattern keys and flag relabelings for row 065 starting at column 000. -/
noncomputable def Row065From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886 v02430;v03971 v05495 v\
    06074 v09617;v00918 v02443;v03984 v05516 v06093 v09629"

/-- The serialization and relabeling witnesses for row 065 from column 000. -/
noncomputable def Row065From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886/m6508 v02430/m6533;v03\
    971/m7099 v05495/m7102 v06074/m7104 v09617/m7108;v00918/m6509 v02443/m6594;v03984/m7100 v05516\
    /m7102 v06093/m7105 v09629/m7108"

/-- The block column at an offset from column 000 in row 065. -/
noncomputable def Row065From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 065 from column 000. -/
def Row065From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 65) (Row065From000Column j)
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
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row065From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block029.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows064From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 066 starting at column 000. -/
noncomputable def Row066From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16022 v16527 v16912 v18633 \
    v16912 v18633 v24869 v27302 v16527 v25138 v18633 v28281 v18633 v28281 v27302 v37225;v03984 v05\
    502 v06093 v09622;v16024 v16529 v16913 v18634 v16915 v18636 v24870 v27303 v16530 v25139 v1863\
    7 v28282 v18638 v28283 v27305 v37226"

/-- The serialization and relabeling witnesses for row 066 from column 000. -/
noncomputable def Row066From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16022/m7449 v16527/m7416 v1\
    6912/m7450 v18633/m7421 v16912/m7451 v18633/m7424 v24869/m7452 v27302/m7429 v16527/m7432 v2513\
    8/m7436 v18633/m7438 v28281/m7440 v18633/m7441 v28281/m7453 v27302/m7444 v37225/m7454;v03984/m\
    7399 v05502/m6737 v06093/m7405 v09622/m7407;v16024/m7413 v16529/m7417 v16913/m7420 v18634/m742\
    1 v16915/m7423 v18636/m7424 v24870/m7428 v27303/m7429 v16530/m7433 v25139/m7437 v18637/m7438 v\
    28282/m7440 v18638/m7441 v28283/m7442 v27305/m7445 v37226/m7448"

/-- The block column at an offset from column 000 in row 066. -/
noncomputable def Row066From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 066 from column 000. -/
def Row066From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 66) (Row066From000Column j)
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
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row066From000Check j hupper)



/-- The pattern keys and flag relabelings for row 067 starting at column 000. -/
noncomputable def Row067From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963 v02454;v04034 v0555\
    8 v06174 v09635"

/-- The serialization and relabeling witnesses for row 067 from column 000. -/
noncomputable def Row067From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963/m6506 v02454/m6530;v\
    04034/m7099 v05558/m7102 v06174/m7104 v09635/m7107"

/-- The block column at an offset from column 000 in row 067. -/
noncomputable def Row067From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 067 from column 000. -/
def Row067From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 67) (Row067From000Column j)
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
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row067From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block029.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block029.Rows064From000

open EN.Certificate.ReplayGluingRows.Block029



/-- The pattern keys and flag relabelings for row 068 starting at column 000. -/
noncomputable def Row068From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030 v16539 v16919 v1864\
    4 v16919 v18644 v24874 v27310 v16544 v25143 v18664 v28288 v18664 v28288 v27324 v37231"

/-- The serialization and relabeling witnesses for row 068 from column 000. -/
noncomputable def Row068From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030/m7412 v16539/m7416 \
    v16919/m7420 v18644/m7421 v16919/m7423 v18644/m7424 v24874/m7427 v27310/m7429 v16544/m7432 v25\
    143/m7436 v18664/m7438 v28288/m7440 v18664/m7441 v28288/m7442 v27324/m7444 v37231/m7447"

/-- The block column at an offset from column 000 in row 068. -/
noncomputable def Row068From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 068 from column 000. -/
def Row068From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 68) (Row068From000Column j)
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
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row068From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block029.Rows064From000
end
end
end
