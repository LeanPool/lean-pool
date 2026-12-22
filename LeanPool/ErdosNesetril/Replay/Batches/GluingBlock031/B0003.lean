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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007866
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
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
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P071

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock031.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows032From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03286;v01759 v03286;v03286 v03665;v0\
    3286 v03665;v03323 v03686;v03274 v03641;v03286 v03653;v03286 v03653;v04144 v05726 v05726 v0794\
    3;v00570;v01477 v02855;v04132 v05705 v05705 v07917;v00534;v01457 v02800;v04127 v05686 v05686 v\
    07911;v01494 v02834;v04138 v05698 v05712 v07923;v00544;v02087 v03198;v08602 v09147 v12789 v130\
    17;v00544;v02087 v03198;v08602 v09147 v12789 v13017;v02166 v03247;v08550 v09105 v12812 v12979;\
    v00525;v02203 v03263;v08596 v09142 v12826 v13024;v08576 v09130 v12822 v12998;v00560;v01463 v02\
    843;v07109 v08817 v09820 v12607"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751/m6822 v03274/m6855;v01759/m6826 v03286/m6856;v01759\
    /m6827 v03286/m6858;v03286/m6831 v03665/m6859;v03286/m6832 v03665/m6861;v03323/m6831 v03686/m6\
    859;v03274/m6831 v03641/m6859;v03286/m6833 v03653/m6859;v03286/m6834 v03653/m6861;v04144/m773\
    5 v05726/m7740 v05726/m7744 v07943/m7747;v00570/m6486;v01477/m7184 v02855/m7190;v04132/m7735 v\
    05705/m7740 v05705/m7744 v07917/m7747;v00534/m6485;v01457/m7184 v02800/m7190;v04127/m7735 v056\
    86/m7740 v05686/m7744 v07911/m7747;v01494/m7184 v02834/m7190;v04138/m7735 v05698/m7740 v05712/\
    m7744 v07923/m7747;v00544/m6485;v02087/m6812 v03198/m6839;v08602/m7750 v09147/m7755 v12789/m77\
    62 v13017/m7770;v00544/m6486;v02087/m6813 v03198/m6840;v08602/m7751 v09147/m7756 v12789/m7763 \
    v13017/m7771;v02166/m6812 v03247/m6839;v08550/m7750 v09105/m7755 v12812/m7762 v12979/m7770;v00\
    525/m6487;v02203/m6812 v03263/m6839;v08596/m7750 v09142/m7755 v12826/m7764 v13024/m7770;v08576\
    /m7750 v09130/m7755 v12822/m7764 v12998/m7770;v00560/m6485;v01463/m6816 v02843/m6847;v07109/m7\
    753 v08817/m7760 v09820/m7768 v12607/m7775"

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
    03492 v03746;v03307 v03665;v03372 v03665;v03422 v03686;v04204 v05802 v05802 v08035;v00670;v016\
    14 v02973;v04174 v05759 v05759 v07962;v00556;v01514 v02876;v04144 v05719 v05719 v07930;v01651 \
    v02973;v04191 v05759 v05785 v07994;v00611;v02108 v03148;v08623 v09161 v12780 v12908;v00659;v02\
    129 v03164;v08636 v09173 v12785 v12915;v02182 v03177;v08563 v09118 v12766 v12894;v00541;v0221\
    9 v03198;v08609 v09147 v12789 v12922;v08589 v09135 v12773 v12901;v00623;v01542 v02820;v07162 v\
    08845 v09869 v12657"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6829 v03356/m6855;v01819/m6828 v03409/m6855;v0337\
    2/m6831 v03718/m6859;v03422/m6832 v03746/m6864;v03492/m6831 v03746/m6865;v03307/m6831 v03665/m\
    6864;v03372/m6833 v03665/m6865;v03422/m6834 v03686/m6868;v04204/m7735 v05802/m7740 v05802/m774\
    4 v08035/m7747;v00670/m6487;v01614/m7184 v02973/m7189;v04174/m7735 v05759/m7739 v05759/m7743 v\
    07962/m7747;v00556/m6487;v01514/m7185 v02876/m7190;v04144/m7736 v05719/m7740 v05719/m7744 v079\
    30/m7747;v01651/m7185 v02973/m7190;v04191/m7736 v05759/m7740 v05785/m7744 v07994/m7747;v00611/\
    m6487;v02108/m6812 v03148/m6839;v08623/m7750 v09161/m7755 v12780/m7764 v12908/m7770;v00659/m64\
    87;v02129/m6813 v03164/m6840;v08636/m7751 v09173/m7757 v12785/m7764 v12915/m7770;v02182/m6812 \
    v03177/m6841;v08563/m7750 v09118/m7755 v12766/m7764 v12894/m7770;v00541/m6487;v02219/m6812 v03\
    198/m6841;v08609/m7750 v09147/m7757 v12789/m7764 v12922/m7770;v08589/m7750 v09135/m7757 v12773\
    /m7764 v12901/m7770;v00623/m6485;v01542/m6816 v02820/m6846;v07162/m7753 v08845/m7760 v09869/m7\
    768 v12657/m7775"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows032From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v03422 v03746;v03372 v03718;v03492 v03746;\
    v03307 v03665;v03422 v03686;v03372 v03665;v04174 v05733 v05733 v07905;v00630;v01552 v02834;v04\
    156 v05698 v05698 v07879;v00570;v01477 v02815;v04132 v05693 v05693 v07873;v01572 v02855;v0416\
    1 v05705 v05712 v07885;v00659;v02129 v03164;v08636 v09173 v12785 v12915;v00611;v02108 v03148;v\
    08623 v09161 v12780 v12908;v02182 v03177;v08563 v09118 v12766 v12894;v00541;v02219 v03198;v086\
    09 v09147 v12789 v12922;v08589 v09135 v12773 v12901;v00664;v01600 v02959;v07175 v08873 v09953 \
    v12696"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6830 v03356/m6857;v03422/m6831 v03746/m6859;v033\
    72/m6832 v03718/m6861;v03492/m6832 v03746/m6863;v03307/m6832 v03665/m6866;v03422/m6833 v03686/\
    m6865;v03372/m6834 v03665/m6867;v04174/m7736 v05733/m7739 v05733/m7743 v07905/m7747;v00630/m64\
    86;v01552/m7184 v02834/m7189;v04156/m7735 v05698/m7739 v05698/m7743 v07879/m7747;v00570/m6488;\
    v01477/m7185 v02815/m7190;v04132/m7736 v05693/m7740 v05693/m7744 v07873/m7747;v01572/m7185 v02\
    855/m7189;v04161/m7736 v05705/m7739 v05712/m7743 v07885/m7747;v00659/m6488;v02129/m6812 v03164\
    /m6839;v08636/m7750 v09173/m7755 v12785/m7765 v12915/m7771;v00611/m6488;v02108/m6813 v03148/m6\
    840;v08623/m7751 v09161/m7756 v12780/m7765 v12908/m7771;v02182/m6813 v03177/m6842;v08563/m775\
    1 v09118/m7756 v12766/m7765 v12894/m7771;v00541/m6488;v02219/m6813 v03198/m6842;v08609/m7751 v\
    09147/m7758 v12789/m7765 v12922/m7771;v08589/m7751 v09135/m7758 v12773/m7765 v12901/m7771;v006\
    64/m6488;v01600/m6816 v02959/m6846;v07175/m7753 v08873/m7760 v09953/m7768 v12696/m7774"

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
      03767;v03665 v03767;v03686 v03779;v04684 v07005 v07005 v08223;v00700;v02339 v03458;v0465\
      8 v06903 v06903 v08191;v00700;v02339 v03458;v04658 v06903 v06903 v08191;v02383 v03503;v0\
      4678 v06935 v06960 v08217;v00683;v02277 v03336;v11982 v12101 v13055 v13363;v00706;v0229\
      3 v03357;v11988 v12108 v13062 v13370;v02309 v03373;v11953 v12042 v13068 v13331;v00697;v0\
      2325 v03444;v11994 v12125 v13098 v13376;v11970 v12072 v13082 v13350;v00683;v02277 v03336\
      \x3bv11982 v12101 v13055 v13363"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6835 v03759/m6869;v03653/m6835 v03767/m686\
      9;v03665/m6836 v03767/m6871;v03653/m6837 v03767/m6872;v03665/m6838 v03767/m6873;v03686/m\
      6836 v03779/m6870;v04684/m7737 v07005/m7741 v07005/m7745 v08223/m7748;v00700/m6489;v0233\
      9/m7186 v03458/m7191;v04658/m7737 v06903/m7741 v06903/m7745 v08191/m7748;v00700/m6494;v0\
      2339/m7187 v03458/m7192;v04658/m7738 v06903/m7742 v06903/m7746 v08191/m7749;v02383/m718\
      6 v03503/m7191;v04678/m7737 v06935/m7741 v06960/m7745 v08217/m7748;v00683/m6494;v02277/m\
      6814 v03336/m6843;v11982/m7752 v12101/m7759 v13055/m7766 v13363/m7772;v00706/m6489;v0229\
      3/m6814 v03357/m6843;v11988/m7752 v12108/m7759 v13062/m7766 v13370/m7772;v02309/m6814 v0\
      3373/m6843;v11953/m7752 v12042/m7759 v13068/m7766 v13331/m7772;v00697/m6498;v02325/m681\
      4 v03444/m6843;v11994/m7752 v12125/m7759 v13098/m7766 v13376/m7772;v11970/m7752 v12072/m\
      7759 v13082/m7766 v13350/m7772;v00683/m6489;v02277/m6818 v03336/m6848;v11982/m7754 v1210\
      1/m7761 v13055/m7769 v13363/m7776"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows040From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03653 v03767;v03686 v0377\
    9;v03665 v03767;v04658 v06903 v06903 v08191;v00687;v02287 v03350;v04642 v06855 v06855 v08157;v\
    00713;v02303 v03367;v04647 v06862 v06862 v08163;v02319 v03387;v04652 v06868 v06875 v08168;v007\
    06;v02293 v03357;v11988 v12108 v13062 v13370;v00683;v02277 v03336;v11982 v12101 v13055 v13363;\
    v02309 v03373;v11953 v12042 v13068 v13331;v00697;v02325 v03444;v11994 v12125 v13098 v13376;v11\
    970 v12072 v13082 v13350;v00697;v02325 v03444;v11994 v12125 v13098 v13376"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6908 v03759/m6919;v03665/m6909 v03767/m6923;v0\
    3653/m6910 v03767/m6926;v03686/m6909 v03779/m6920;v03665/m6911 v03767/m6927;v04658/m7737 v0690\
    3/m7741 v06903/m7745 v08191/m7748;v00687/m6491;v02287/m7186 v03350/m7191;v04642/m7737 v06855/m\
    7741 v06855/m7745 v08157/m7748;v00713/m6496;v02303/m7186 v03367/m7191;v04647/m7737 v06862/m774\
    1 v06862/m7745 v08163/m7748;v02319/m7186 v03387/m7191;v04652/m7737 v06868/m7741 v06875/m7745 v\
    08168/m7748;v00706/m6489;v02293/m6814 v03357/m6843;v11988/m7752 v12108/m7759 v13062/m7766 v133\
    70/m7772;v00683/m6496;v02277/m6815 v03336/m6844;v11982/m7786 v12101/m7796 v13055/m7799 v13363/\
    m7808;v02309/m6815 v03373/m6844;v11953/m7786 v12042/m7796 v13068/m7799 v13331/m7808;v00697/m65\
    00;v02325/m6815 v03444/m6844;v11994/m7786 v12125/m7796 v13098/m7799 v13376/m7808;v11970/m7786 \
    v12072/m7796 v13082/m7799 v13350/m7808;v00697/m6491;v02325/m6818 v03444/m6848;v11994/m7754 v12\
    125/m7761 v13098/m7769 v13376/m7776"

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
      6 v03779;v04689 v06986 v06986 v08191;v00700;v02339 v03403;v04658 v06882 v06882 v08175;v0\
      0719;v02356 v03416;v04664 v06889 v06889 v08180;v02383 v03432;v04678 v06922 v06947 v08184\
      \x3bv00706;v02293 v03287;v11988 v12089 v13034 v13220;v00706;v02293 v03287;v11988 v12089 \
      v13034 v13220;v02309 v03308;v11953 v12036 v13041 v13208;v00718;v02346 v03324;v12001 v120\
      96 v13051 v13227;v11970 v12067 v13047 v13214;v00697;v02325 v03394;v11994 v12114 v13089 v\
      13267"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6835 v03767/m6924;v03686/m6913 v03779/m6921;v\
    03746/m6835 v03779/m6922;v03746/m6908 v03779/m6925;v04689/m7737 v06986/m7741 v06986/m7745 v081\
    91/m7783;v00700/m6493;v02339/m7217 v03403/m7221;v04658/m7778 v06882/m7741 v06882/m7745 v08175/\
    m7748;v00719/m6492;v02356/m7187 v03416/m7221;v04664/m7738 v06889/m7742 v06889/m7746 v08180/m77\
    49;v02383/m7217 v03432/m7221;v04678/m7778 v06922/m7741 v06947/m7745 v08184/m7783;v00706/m6490;\
    v02293/m6900 v03287/m6843;v11988/m7785 v12089/m7759 v13034/m7766 v13220/m7772;v00706/m6493;v02\
    293/m6903 v03287/m6844;v11988/m7789 v12089/m7796 v13034/m7799 v13220/m7808;v02309/m6901 v03308\
    /m6843;v11953/m7787 v12036/m7759 v13041/m7766 v13208/m7772;v00718/m6503;v02346/m6901 v03324/m6\
    843;v12001/m7787 v12096/m7759 v13051/m7800 v13227/m7772;v11970/m7787 v12067/m7759 v13047/m780\
    0 v13214/m7772;v00697/m6492;v02325/m6904 v03394/m6848;v11994/m7790 v12114/m7761 v13089/m7802 v\
    13267/m7776"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows040From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03665 v03767;v04658 v06\
    903 v06903 v08191;v00713;v02303 v03367;v04647 v06862 v06862 v08163;v00687;v02287 v03350;v0464\
    2 v06855 v06855 v08157;v02319 v03387;v04652 v06868 v06875 v08168;v00697;v02325 v03444;v11994 v\
    12125 v13098 v13376;v00697;v02325 v03444;v11994 v12125 v13098 v13376;v02373 v03493;v11959 v120\
    56 v13121 v13338;v00678;v02389 v03509;v12007 v12132 v13135 v13383;v11976 v12079 v13131 v13357;\
    v00706;v02293 v03357;v11988 v12108 v13062 v13370"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6913 v03759/m6928;v03665/m6912 v03767/m\
      6929;v03665/m6914 v03767/m6931;v04658/m7738 v06903/m7742 v06903/m7746 v08191/m7749;v0071\
      3/m6496;v02303/m7186 v03367/m7191;v04647/m7737 v06862/m7741 v06862/m7745 v08163/m7748;v0\
      0687/m6498;v02287/m7187 v03350/m7192;v04642/m7738 v06855/m7742 v06855/m7746 v08157/m7749\
      \x3bv02319/m7187 v03387/m7192;v04652/m7738 v06868/m7742 v06875/m7746 v08168/m7749;v00697\
      /m6498;v02325/m6814 v03444/m6843;v11994/m7752 v12125/m7759 v13098/m7766 v13376/m7772;v00\
      697/m6500;v02325/m6815 v03444/m6844;v11994/m7786 v12125/m7796 v13098/m7799 v13376/m7808;\
      v02373/m6814 v03493/m6843;v11959/m7752 v12056/m7759 v13121/m7766 v13338/m7772;v00678/m65\
      03;v02389/m6814 v03509/m6843;v12007/m7752 v12132/m7759 v13135/m7800 v13383/m7772;v11976/\
      m7752 v12079/m7759 v13131/m7800 v13357/m7772;v00706/m6494;v02293/m6818 v03357/m6848;v119\
      88/m7754 v12108/m7761 v13062/m7769 v13370/m7776"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v03746 v03779;v04689 v06986 v06986 v0\
    8191;v00719;v02356 v03416;v04664 v06889 v06889 v08180;v00700;v02339 v03403;v04658 v06882 v0688\
    2 v08175;v02383 v03432;v04678 v06922 v06947 v08184;v00697;v02325 v03394;v11994 v12114 v13089 v\
    13267;v00718;v02346 v03410;v12001 v12120 v13094 v13274;v02373 v03423;v11959 v12049 v13075 v132\
    53;v00694;v02405 v03444;v12013 v12125 v13098 v13281;v11976 v12072 v13082 v13260;v00706;v02293 \
    v03287;v11988 v12089 v13034 v13220"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6837 v03767/m6930;v03746/m6914 v03779/\
      m6933;v04689/m7738 v06986/m7742 v06986/m7746 v08191/m7784;v00719/m6748;v02356/m7186 v034\
      16/m7222;v04664/m7737 v06889/m7741 v06889/m7745 v08180/m7748;v00700/m6502;v02339/m7219 v\
      03403/m7222;v04658/m7780 v06882/m7742 v06882/m7746 v08175/m7749;v02383/m7220 v03432/m722\
      2;v04678/m7781 v06922/m7742 v06947/m7746 v08184/m7784;v00697/m6499;v02325/m6900 v03394/m\
      6843;v11994/m7785 v12114/m7759 v13089/m7800 v13267/m7772;v00718/m6504;v02346/m6815 v0341\
      0/m6844;v12001/m7786 v12120/m7796 v13094/m7800 v13274/m7772;v02373/m6900 v03423/m6915;v1\
      1959/m7785 v12049/m7759 v13075/m7800 v13253/m7772;v00694/m6502;v02405/m6814 v03444/m6915\
      \x3bv12013/m7752 v12125/m7797 v13098/m7800 v13281/m7772;v11976/m7785 v12072/m7797 v13082\
      /m7800 v13260/m7772;v00706/m6495;v02293/m6904 v03287/m6848;v11988/m7790 v12089/m7761 v13\
      034/m7769 v13220/m7776"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows040From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v04664 v06849 v06849 v08153;v00713;v\
    02303 v03301;v04647 v06817 v06817 v08141;v00713;v02303 v03301;v04647 v06817 v06817 v08141;v023\
    19 v03318;v04652 v06824 v06830 v08147;v00718;v02346 v03410;v12001 v12120 v13094 v13274;v00697;\
    v02325 v03394;v11994 v12114 v13089 v13267;v02373 v03423;v11959 v12049 v13075 v13253;v00694;v02\
    405 v03444;v12013 v12125 v13098 v13281;v11976 v12072 v13082 v13260;v00718;v02346 v03410;v1200\
    1 v12120 v13094 v13274"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6910 v03767/m6932;v04664/m7779 v06849/m774\
    1 v06849/m7745 v08153/m7748;v00713/m6497;v02303/m7217 v03301/m7191;v04647/m7778 v06817/m7741 v\
    06817/m7745 v08141/m7748;v00713/m6503;v02303/m7220 v03301/m7192;v04647/m7781 v06817/m7742 v068\
    17/m7746 v08141/m7749;v02319/m7218 v03318/m7191;v04652/m7779 v06824/m7741 v06830/m7745 v08147/\
    m7748;v00718/m6505;v02346/m6814 v03410/m6843;v12001/m7752 v12120/m7759 v13094/m7801 v13274/m78\
    08;v00697/m6501;v02325/m6902 v03394/m6844;v11994/m7788 v12114/m7796 v13089/m7801 v13267/m7808;\
    v02373/m6903 v03423/m6916;v11959/m7789 v12049/m7796 v13075/m7801 v13253/m7808;v00694/m6503;v02\
    405/m6815 v03444/m6916;v12013/m7786 v12125/m7798 v13098/m7801 v13281/m7808;v11976/m7789 v12072\
    /m7798 v13082/m7801 v13260/m7808;v00718/m6501;v02346/m6818 v03410/m6848;v12001/m7754 v12120/m7\
    761 v13094/m7803 v13274/m7809"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15955 v16212 v16212 v16858 v16212 v16858 v24460 \
    v24626 v16212 v24460 v16858 v24626 v16858 v24626 v24626 v34715;v00940;v03853 v04879 v04879 v07\
    355;v15951 v16207 v16207 v16845 v16207 v16845 v24458 v24613 v16207 v24458 v16845 v24613 v1684\
    5 v24613 v24613 v34710;v00940;v03853 v04879 v04879 v07355;v15951 v16207 v16207 v16845 v16207 v\
    16845 v24458 v24613 v16207 v24458 v16845 v24613 v16845 v24613 v24613 v34710;v03868 v04885 v048\
    85 v07324;v15954 v16208 v16211 v16851 v16208 v16839 v24459 v24607 v16211 v24459 v16854 v24619 \
    v16851 v24607 v24619 v34706;v00989;v04052 v05669 v05669 v07865;v16303 v16968 v18246 v22216 v16\
    968 v17351 v24928 v25390 v18246 v24928 v20165 v28585 v22216 v25390 v28585 v35291;v00932;v0398\
    8 v05529 v05529 v07747;v16287 v16940 v18221 v22186 v16940 v17344 v24893 v25370 v18221 v24893 v\
    20141 v28541 v22186 v25370 v28541 v35257;v04058 v05655 v05655 v07839;v16300 v16962 v18243 v222\
    12 v16962 v17327 v24919 v25379 v18243 v24919 v20164 v28583 v22212 v25379 v28583 v35282;v00929;\
    v04013 v05606 v05606 v07779;v16292 v16947 v18234 v22201 v16947 v17347 v24908 v25384 v18234 v24\
    908 v20147 v28558 v22201 v25384 v28558 v35264;v16302 v16967 v18247 v22218 v16967 v17340 v2492\
    3 v25385 v18247 v24923 v20158 v28571 v22218 v25385 v28571 v35278;v00989;v04052 v05669 v05669 v\
    07865;v16303 v16968 v18246 v22216 v16968 v17351 v24928 v25390 v18246 v24928 v20165 v28585 v222\
    16 v25390 v28585 v35291"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15955/m7810 v16212/m7813 v16212/m7816 v16858/m78\
    19 v16212/m7821 v16858/m7824 v24460/m7826 v24626/m7829 v16212/m7831 v24460/m7834 v16858/m7837 \
    v24626/m7839 v16858/m7842 v24626/m7844 v24626/m7846 v34715/m7849;v00940/m6654;v03853/m7667 v04\
    879/m7677 v04879/m7793 v07355/m7806;v15951/m7810 v16207/m7813 v16207/m7816 v16845/m7819 v16207\
    /m7821 v16845/m7824 v24458/m7826 v24613/m7829 v16207/m7831 v24458/m7834 v16845/m7837 v24613/m7\
    839 v16845/m7842 v24613/m7844 v24613/m7846 v34710/m7849;v00940/m6656;v03853/m7669 v04879/m767\
    8 v04879/m7795 v07355/m7807;v15951/m7812 v16207/m7815 v16207/m7818 v16845/m7820 v16207/m7823 v\
    16845/m7825 v24458/m7828 v24613/m7830 v16207/m7833 v24458/m7836 v16845/m7838 v24613/m7841 v168\
    45/m7843 v24613/m7845 v24613/m7848 v34710/m7851;v03868/m7777 v04885/m7782 v04885/m7794 v07324/\
    m7806;v15954/m7811 v16208/m7814 v16211/m7817 v16851/m7819 v16208/m7822 v16839/m7824 v24459/m78\
    27 v24607/m7829 v16211/m7832 v24459/m7835 v16854/m7837 v24619/m7840 v16851/m7842 v24607/m7844 \
    v24619/m7847 v34706/m7850;v00989/m6656;v04052/m7141 v05669/m7156 v05669/m7791 v07865/m7804;v16\
    303/m7852 v16968/m7854 v18246/m7856 v22216/m7858 v16968/m7860 v17351/m7862 v24928/m7864 v25390\
    /m7866 v18246/m7869 v24928/m7871 v20165/m7873 v28585/m7875 v22216/m7877 v25390/m7879 v28585/m7\
    882 v35291/m7884;v00932/m6654;v03988/m7141 v05529/m7156 v05529/m7791 v07747/m7804;v16287/m785\
    2 v16940/m7854 v18221/m7856 v22186/m7858 v16940/m7860 v17344/m7862 v24893/m7864 v25370/m7866 v\
    18221/m7869 v24893/m7871 v20141/m7873 v28541/m7875 v22186/m7877 v25370/m7879 v28541/m7882 v352\
    57/m7884;v04058/m7141 v05655/m7156 v05655/m7791 v07839/m7804;v16300/m7852 v16962/m7854 v18243/\
    m7856 v22212/m7858 v16962/m7860 v17327/m7862 v24919/m7864 v25379/m7867 v18243/m7869 v24919/m78\
    71 v20164/m7873 v28583/m7875 v22212/m7877 v25379/m7880 v28583/m7882 v35282/m7884;v00929/m6656;\
    v04013/m7141 v05606/m7156 v05606/m7791 v07779/m7804;v16292/m7852 v16947/m7854 v18234/m7856 v22\
    201/m7858 v16947/m7860 v17347/m7862 v24908/m7864 v25384/m7866 v18234/m7869 v24908/m7871 v20147\
    /m7873 v28558/m7875 v22201/m7877 v25384/m7879 v28558/m7882 v35264/m7884;v16302/m7852 v16967/m7\
    854 v18247/m7856 v22218/m7858 v16967/m7860 v17340/m7862 v24923/m7864 v25385/m7867 v18247/m786\
    9 v24923/m7871 v20158/m7873 v28571/m7875 v22218/m7877 v25385/m7880 v28571/m7882 v35278/m7884;v\
    00989/m6654;v04052/m7477 v05669/m7485 v05669/m7792 v07865/m7805;v16303/m7853 v16968/m7855 v182\
    46/m7857 v22216/m7859 v16968/m7861 v17351/m7863 v24928/m7865 v25390/m7868 v18246/m7870 v24928/\
    m7872 v20165/m7874 v28585/m7876 v22216/m7878 v25390/m7881 v28585/m7883 v35291/m7885"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows040From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083;v00303;v00891;v00112;v00327;v00903;v\
      00362;v00924;v00102;v00312;v01980;v00087;v00286;v01963;v00345;v01873;v00107;v00380;v0200\
      0;v01926;v00097;v00371;v01996"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083/m6466;v00303/m6479;v00891/m6654;v001\
      12/m6468;v00327/m6479;v00903/m6654;v00362/m6479;v00924/m6654;v00102/m6465;v00312/m6471;v\
      01980/m7625;v00087/m6466;v00286/m6472;v01963/m7626;v00345/m6472;v01873/m7626;v00107/m647\
      0;v00380/m6472;v02000/m7626;v01926/m7626;v00097/m6465;v00371/m6473;v01996/m7627"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891 v02435;v03838 v04857 v04857 v07330;v0032\
    7;v00903 v02460;v03842 v04867 v04867 v07335;v00924 v02448;v03848 v04862 v04873 v07342;v00389;v\
    01131 v02598;v05107 v06359 v09525 v12533;v00295;v01115 v02561;v05072 v06338 v09512 v12520;v011\
    52 v02577;v05093 v06233 v09518 v12526;v00320;v01137 v02604;v05079 v06345 v09526 v12534;v05100 \
    v06310 v09533 v12544;v00386;v01212 v02747;v05142 v06380 v09585 v12577"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891/m6654 v02435/m6708;v03838/m7667 v04857/m\
    7672 v04857/m7677 v07330/m7683;v00327/m6479;v00903/m6654 v02460/m6708;v03842/m7667 v04867/m767\
    2 v04867/m7677 v07335/m7683;v00924/m6655 v02448/m6776;v03848/m7668 v04862/m7710 v04873/m7677 v\
    07342/m7683;v00389/m6479;v01131/m6640 v02598/m6674;v05107/m7689 v06359/m7693 v09525/m7697 v125\
    33/m7704;v00295/m6479;v01115/m6640 v02561/m6674;v05072/m7689 v06338/m7693 v09512/m7697 v12520/\
    m7704;v01152/m6640 v02577/m6674;v05093/m7689 v06233/m7693 v09518/m7697 v12526/m7704;v00320/m64\
    80;v01137/m6641 v02604/m6675;v05079/m7689 v06345/m7693 v09526/m7698 v12534/m7705;v05100/m7689 \
    v06310/m7693 v09533/m7698 v12544/m7705;v00386/m6479;v01212/m6642 v02747/m6676;v05142/m7690 v06\
    380/m7694 v09585/m7699 v12577/m7706"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock031.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows048From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948 v16203 v16203 v16840 v16203 v16840 v244\
    55 v24608 v16203 v24455 v16840 v24608 v16840 v24608 v24608 v34707;v00903;v03842 v04867 v04867 \
    v07335;v15949 v16205 v16205 v16841 v16205 v16841 v24457 v24609 v16205 v24457 v16841 v24609 v16\
    841 v24609 v24609 v34708;v03848 v04862 v04862 v07307;v15950 v16204 v16206 v16842 v16204 v1683\
    5 v24456 v24601 v16206 v24456 v16843 v24610 v16842 v24601 v24610 v34702;v00932;v03988 v05529 v\
    05529 v07747;v16287 v16940 v18221 v22186 v16940 v17344 v24893 v25370 v18221 v24893 v20141 v285\
    41 v22186 v25370 v28541 v35257;v00883;v03969 v05494 v05494 v07715;v16282 v16933 v18216 v22181 \
    v16933 v17341 v24886 v25362 v18216 v24886 v20135 v28533 v22181 v25362 v28533 v35250;v03994 v05\
    522 v05522 v07734;v16285 v16937 v18220 v22185 v16937 v17324 v24890 v25366 v18220 v24890 v2014\
    0 v28540 v22185 v25366 v28540 v35254;v00896;v03975 v05508 v05508 v07721;v16283 v16934 v18218 v\
    22183 v16934 v17342 v24888 v25364 v18218 v24888 v20136 v28535 v22183 v25364 v28535 v35251;v162\
    86 v16939 v18222 v22188 v16939 v17337 v24891 v25368 v18222 v24891 v20138 v28537 v22188 v25368 \
    v28537 v35253;v00929;v04013 v05606 v05606 v07779;v16292 v16947 v18234 v22201 v16947 v17347 v24\
    908 v25384 v18234 v24908 v20147 v28558 v22201 v25384 v28558 v35264"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948/m7810 v16203/m7813 v16203/m7816 v16840/\
    m7819 v16203/m7821 v16840/m7824 v24455/m7826 v24608/m7829 v16203/m7831 v24455/m7834 v16840/m78\
    37 v24608/m7839 v16840/m7842 v24608/m7844 v24608/m7846 v34707/m7849;v00903/m6654;v03842/m7667 \
    v04867/m7677 v04867/m7793 v07335/m7806;v15949/m7810 v16205/m7813 v16205/m7816 v16841/m7819 v16\
    205/m7821 v16841/m7824 v24457/m7826 v24609/m7829 v16205/m7831 v24457/m7834 v16841/m7837 v24609\
    /m7839 v16841/m7842 v24609/m7844 v24609/m7846 v34708/m7849;v03848/m7777 v04862/m7887 v04862/m7\
    889 v07307/m7806;v15950/m7811 v16204/m7894 v16206/m7817 v16842/m7819 v16204/m7899 v16835/m782\
    4 v24456/m7901 v24601/m7829 v16206/m7832 v24456/m7906 v16843/m7837 v24610/m7840 v16842/m7842 v\
    24601/m7844 v24610/m7847 v34702/m7850;v00932/m6654;v03988/m7141 v05529/m7156 v05529/m7791 v077\
    47/m7804;v16287/m7852 v16940/m7854 v18221/m7856 v22186/m7858 v16940/m7860 v17344/m7862 v24893/\
    m7864 v25370/m7866 v18221/m7869 v24893/m7871 v20141/m7873 v28541/m7875 v22186/m7877 v25370/m78\
    79 v28541/m7882 v35257/m7884;v00883/m6654;v03969/m7141 v05494/m7156 v05494/m7791 v07715/m7804;\
    v16282/m7852 v16933/m7854 v18216/m7856 v22181/m7858 v16933/m7860 v17341/m7862 v24886/m7864 v25\
    362/m7866 v18216/m7869 v24886/m7871 v20135/m7873 v28533/m7875 v22181/m7877 v25362/m7879 v28533\
    /m7882 v35250/m7884;v03994/m7141 v05522/m7156 v05522/m7791 v07734/m7804;v16285/m7852 v16937/m7\
    854 v18220/m7856 v22185/m7858 v16937/m7860 v17324/m7862 v24890/m7864 v25366/m7866 v18220/m786\
    9 v24890/m7871 v20140/m7873 v28540/m7875 v22185/m7877 v25366/m7879 v28540/m7882 v35254/m7884;v\
    00896/m6656;v03975/m7141 v05508/m7156 v05508/m7791 v07721/m7804;v16283/m7852 v16934/m7854 v182\
    18/m7856 v22183/m7858 v16934/m7860 v17342/m7862 v24888/m7864 v25364/m7866 v18218/m7869 v24888/\
    m7871 v20136/m7873 v28535/m7875 v22183/m7877 v25364/m7879 v28535/m7882 v35251/m7884;v16286/m78\
    52 v16939/m7854 v18222/m7856 v22188/m7858 v16939/m7860 v17337/m7862 v24891/m7864 v25368/m7866 \
    v18222/m7869 v24891/m7871 v20138/m7873 v28537/m7875 v22188/m7877 v25368/m7879 v28537/m7882 v35\
    253/m7884;v00929/m6654;v04013/m7477 v05606/m7485 v05606/m7792 v07779/m7805;v16292/m7853 v16947\
    /m7855 v18234/m7857 v22201/m7859 v16947/m7861 v17347/m7863 v24908/m7865 v25384/m7868 v18234/m7\
    870 v24908/m7872 v20147/m7874 v28558/m7876 v22201/m7878 v25384/m7881 v28558/m7883 v35264/m7885"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083;v00303;v00891;v00362;v00924;v00097;v00\
    371;v01996;v00107;v00380;v02000;v00430;v01890;v00079;v00454;v02017;v01943;v00102;v00312;v01980"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083/m6469;v00303/m6480;v00891/m6656;v\
      00362/m6480;v00924/m6656;v00097/m6467;v00371/m6471;v01996/m7625;v00107/m6470;v00380/m647\
      2;v02000/m7626;v00430/m6471;v01890/m7625;v00079/m6469;v00454/m6471;v02017/m7625;v01943/m\
      7625;v00102/m6467;v00312/m6473;v01980/m7627"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows048From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891 v02435;v03838 v04857 v04857 v07330;v0\
    0924 v02448;v03848 v04862 v04873 v07342;v00386;v01212 v02747;v05142 v06380 v09585 v12577;v0032\
    0;v01137 v02604;v05079 v06345 v09526 v12534;v01234 v02687;v05128 v06240 v09558 v12564;v00292;v\
    01179 v02735;v05114 v06366 v09580 v12572;v05135 v06317 v09592 v12581;v00389;v01131 v02598;v051\
    07 v06359 v09525 v12533"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891/m6656 v02435/m6710;v03838/m7669 v0485\
    7/m7674 v04857/m7678 v07330/m7684;v00924/m6753 v02448/m6778;v03848/m7707 v04862/m7713 v04873/m\
    7678 v07342/m7684;v00386/m6480;v01212/m6640 v02747/m6674;v05142/m7689 v06380/m7693 v09585/m769\
    7 v12577/m7704;v00320/m6480;v01137/m6641 v02604/m6675;v05079/m7689 v06345/m7693 v09526/m7698 v\
    12534/m7705;v01234/m6641 v02687/m6674;v05128/m7689 v06240/m7693 v09558/m7697 v12564/m7704;v002\
    92/m6480;v01179/m6641 v02735/m6675;v05114/m7689 v06366/m7693 v09580/m7698 v12572/m7705;v05135/\
    m7689 v06317/m7693 v09592/m7698 v12581/m7891;v00389/m6480;v01131/m6642 v02598/m6676;v05107/m76\
    90 v06359/m7694 v09525/m7699 v12533/m7706"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948 v16203 v16203 v16840 v16203 v16840 v\
    24455 v24608 v16203 v24455 v16840 v24608 v16840 v24608 v24608 v34707;v03848 v04862 v04862 v073\
    07;v15950 v16204 v16206 v16842 v16204 v16835 v24456 v24601 v16206 v24456 v16843 v24610 v16842 \
    v24601 v24610 v34702;v00929;v04013 v05606 v05606 v07779;v16292 v16947 v18234 v22201 v16947 v17\
    347 v24908 v25384 v18234 v24908 v20147 v28558 v22201 v25384 v28558 v35264;v00896;v03975 v0550\
    8 v05508 v07721;v16283 v16934 v18218 v22183 v16934 v17342 v24888 v25364 v18218 v24888 v20136 v\
    28535 v22183 v25364 v28535 v35251;v04019 v05599 v05599 v07766;v16290 v16944 v18233 v22200 v169\
    44 v17325 v24905 v25376 v18233 v24905 v20146 v28557 v22200 v25376 v28557 v35261;v00880;v04000 \
    v05585 v05585 v07753;v16288 v16941 v18231 v22198 v16941 v17345 v24903 v25380 v18231 v24903 v20\
    142 v28552 v22198 v25380 v28552 v35258;v16291 v16946 v18235 v22203 v16946 v17338 v24906 v2538\
    2 v18235 v24906 v20144 v28554 v22203 v25382 v28554 v35260;v00932;v03988 v05529 v05529 v07747;v\
    16287 v16940 v18221 v22186 v16940 v17344 v24893 v25370 v18221 v24893 v20141 v28541 v22186 v253\
    70 v28541 v35257"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948/m7812 v16203/m7815 v16203/m781\
      8 v16840/m7820 v16203/m7823 v16840/m7825 v24455/m7828 v24608/m7830 v16203/m7833 v24455/m\
      7836 v16840/m7838 v24608/m7841 v16840/m7843 v24608/m7845 v24608/m7848 v34707/m7851;v0384\
      8/m7886 v04862/m7888 v04862/m7890 v07307/m7807;v15950/m7893 v16204/m7896 v16206/m7898 v1\
      6842/m7820 v16204/m7900 v16835/m7825 v24456/m7903 v24601/m7830 v16206/m7905 v24456/m790\
      8 v16843/m7838 v24610/m7909 v16842/m7843 v24601/m7845 v24610/m7910 v34702/m7911;v00929/m\
      6656;v04013/m7141 v05606/m7156 v05606/m7791 v07779/m7804;v16292/m7852 v16947/m7854 v1823\
      4/m7856 v22201/m7858 v16947/m7860 v17347/m7862 v24908/m7864 v25384/m7866 v18234/m7869 v2\
      4908/m7871 v20147/m7873 v28558/m7875 v22201/m7877 v25384/m7879 v28558/m7882 v35264/m7884\
      \x3bv00896/m6656;v03975/m7141 v05508/m7156 v05508/m7791 v07721/m7804;v16283/m7852 v16934\
      /m7854 v18218/m7856 v22183/m7858 v16934/m7860 v17342/m7862 v24888/m7864 v25364/m7866 v18\
      218/m7869 v24888/m7871 v20136/m7873 v28535/m7875 v22183/m7877 v25364/m7879 v28535/m7882 \
      v35251/m7884;v04019/m7141 v05599/m7156 v05599/m7791 v07766/m7804;v16290/m7852 v16944/m78\
      54 v18233/m7856 v22200/m7858 v16944/m7860 v17325/m7862 v24905/m7864 v25376/m7867 v18233/\
      m7869 v24905/m7871 v20146/m7873 v28557/m7875 v22200/m7877 v25376/m7880 v28557/m7882 v352\
      61/m7884;v00880/m6656;v04000/m7141 v05585/m7156 v05585/m7791 v07753/m7804;v16288/m7852 v\
      16941/m7854 v18231/m7856 v22198/m7858 v16941/m7860 v17345/m7862 v24903/m7864 v25380/m786\
      6 v18231/m7869 v24903/m7871 v20142/m7873 v28552/m7875 v22198/m7877 v25380/m7879 v28552/m\
      7882 v35258/m7884;v16291/m7852 v16946/m7854 v18235/m7856 v22203/m7858 v16946/m7860 v1733\
      8/m7862 v24906/m7864 v25382/m7866 v18235/m7869 v24906/m7871 v20144/m7873 v28554/m7875 v2\
      2203/m7877 v25382/m7879 v28554/m7882 v35260/m7884;v00932/m6656;v03988/m7477 v05529/m748\
      5 v05529/m7792 v07747/m7805;v16287/m7853 v16940/m7855 v18221/m7857 v22186/m7859 v16940/m\
      7861 v17344/m7863 v24893/m7865 v25370/m7868 v18221/m7870 v24893/m7872 v20141/m7874 v2854\
      1/m7876 v22186/m7878 v25370/m7881 v28541/m7883 v35257/m7885"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows048From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00968 v02460;v03863 v04867 v04873 v0\
      7313;v00438;v01228 v02693;v05170 v06394 v09559 v12565;v00354;v01158 v02583;v05086 v0635\
      2 v09519 v12527;v01267 v02671;v05156 v06247 v09552 v12558;v00351;v01200 v02659;v05121 v0\
      6373 v09547 v12555;v05163 v06324 v09566 v12562;v00438;v01228 v02693;v05170 v06394 v0955\
      9 v12565"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00968/m6654 v02460/m6777;v03863/m7667 v04\
    867/m7711 v04873/m7716 v07313/m7683;v00438/m6480;v01228/m6640 v02693/m6675;v05170/m7689 v06394\
    /m7693 v09559/m7698 v12565/m7705;v00354/m6479;v01158/m6641 v02583/m6675;v05086/m7689 v06352/m7\
    693 v09519/m7698 v12527/m7705;v01267/m6640 v02671/m6674;v05156/m7689 v06247/m7693 v09552/m769\
    7 v12558/m7730;v00351/m6480;v01200/m6641 v02659/m6675;v05121/m7689 v06373/m7693 v09547/m7698 v\
    12555/m7705;v05163/m7689 v06324/m7693 v09566/m7698 v12562/m7730;v00438/m6479;v01228/m6642 v026\
    93/m6677;v05170/m7690 v06394/m7694 v09559/m7727 v12565/m7733"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15953 v16205 v16206 v16836 v16206 v1683\
    6 v24456 v24600 v16210 v24457 v16848 v24603 v16848 v24603 v24615 v34703;v00975;v04039 v05571 v\
    05634 v07820;v16297 v16953 v18228 v22194 v16958 v17350 v24901 v25378 v18239 v24914 v20154 v285\
    50 v22207 v25388 v28565 v35273;v00914;v03982 v05501 v05515 v07728;v16284 v16935 v18217 v22182 \
    v16936 v17343 v24887 v25363 v18219 v24889 v20137 v28534 v22184 v25365 v28536 v35252;v04046 v05\
    564 v05627 v07799;v16295 v16950 v18227 v22193 v16955 v17326 v24898 v25375 v18238 v24911 v2015\
    3 v28549 v22206 v25377 v28564 v35268;v00910;v04007 v05550 v05592 v07760;v16289 v16942 v18225 v\
    22191 v16943 v17346 v24896 v25373 v18232 v24904 v20143 v28544 v22199 v25381 v28553 v35259;v162\
    96 v16952 v18229 v22196 v16957 v17339 v24899 v25376 v18240 v24912 v20150 v28546 v22209 v25383 \
    v28561 v35267;v00975;v04039 v05571 v05634 v07820;v16297 v16953 v18228 v22194 v16958 v17350 v24\
    901 v25378 v18239 v24914 v20154 v28550 v22207 v25388 v28565 v35273"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15953/m7892 v16205/m7895 v16206/m7897 v1\
    6836/m7819 v16206/m7822 v16836/m7824 v24456/m7902 v24600/m7829 v16210/m7904 v24457/m7907 v1684\
    8/m7837 v24603/m7839 v16848/m7842 v24603/m7844 v24615/m7846 v34703/m7849;v00975/m6656;v04039/m\
    7141 v05571/m7156 v05634/m7791 v07820/m7804;v16297/m7852 v16953/m7854 v18228/m7856 v22194/m785\
    8 v16958/m7860 v17350/m7862 v24901/m7864 v25378/m7866 v18239/m7869 v24914/m7871 v20154/m7873 v\
    28550/m7875 v22207/m7877 v25388/m7879 v28565/m7882 v35273/m7884;v00914/m6654;v03982/m7141 v055\
    01/m7156 v05515/m7791 v07728/m7804;v16284/m7852 v16935/m7854 v18217/m7856 v22182/m7858 v16936/\
    m7860 v17343/m7862 v24887/m7864 v25363/m7866 v18219/m7869 v24889/m7871 v20137/m7873 v28534/m78\
    75 v22184/m7877 v25365/m7879 v28536/m7882 v35252/m7884;v04046/m7141 v05564/m7156 v05627/m7791 \
    v07799/m7804;v16295/m7852 v16950/m7854 v18227/m7856 v22193/m7858 v16955/m7860 v17326/m7862 v24\
    898/m7864 v25375/m7866 v18238/m7869 v24911/m7871 v20153/m7873 v28549/m7875 v22206/m7877 v25377\
    /m7880 v28564/m7882 v35268/m7884;v00910/m6656;v04007/m7141 v05550/m7156 v05592/m7791 v07760/m7\
    804;v16289/m7852 v16942/m7854 v18225/m7856 v22191/m7858 v16943/m7860 v17346/m7862 v24896/m786\
    4 v25373/m7866 v18232/m7869 v24904/m7871 v20143/m7873 v28544/m7875 v22199/m7877 v25381/m7879 v\
    28553/m7882 v35259/m7884;v16296/m7852 v16952/m7854 v18229/m7856 v22196/m7858 v16957/m7860 v173\
    39/m7862 v24899/m7864 v25376/m7866 v18240/m7869 v24912/m7871 v20150/m7873 v28546/m7875 v22209/\
    m7877 v25383/m7880 v28561/m7882 v35267/m7884;v00975/m6654;v04039/m7477 v05571/m7485 v05634/m77\
    92 v07820/m7805;v16297/m7853 v16953/m7855 v18228/m7857 v22194/m7859 v16958/m7861 v17350/m7863 \
    v24901/m7865 v25378/m7868 v18239/m7870 v24914/m7872 v20154/m7874 v28550/m7876 v22207/m7878 v25\
    388/m7881 v28565/m7883 v35273/m7885"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows048From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078;v00290;v01964;v00106;v00318;v0198\
    2;v00349;v01874;v00093;v00384;v02001;v01927;v00084;v00280;v01960"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078/m6467;v00290/m6471;v01964/m7625;v\
    00106/m6465;v00318/m6471;v01982/m7625;v00349/m6471;v01874/m7625;v00093/m6469;v00384/m6471;v020\
    01/m7625;v01927/m7625;v00084/m6465;v00280/m6473;v01960/m7627"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879 v02426;v04783 v06164 v07216 v123\
    38;v00318;v00895 v02455;v04790 v06171 v07222 v12351;v00908 v02442;v04758 v06089 v07227 v12344;\
    v00384;v00928 v02467;v04810 v06184 v07241 v12356;v04803 v06145 v07234 v12368;v00280;v01110 v02\
    558;v05067 v06335 v09510 v12519"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879/m6506 v02426/m6528;v04783/m7632 \
    v06164/m7635 v07216/m7639 v12338/m7644;v00318/m6471;v00895/m6506 v02455/m6528;v04790/m7632 v06\
    171/m7635 v07222/m7639 v12351/m7644;v00908/m6507 v02442/m6529;v04758/m7632 v06089/m7635 v07227\
    /m7639 v12344/m7644;v00384/m6471;v00928/m6506 v02467/m6528;v04810/m7632 v06184/m7635 v07241/m7\
    639 v12356/m7644;v04803/m7632 v06145/m7635 v07234/m7639 v12368/m7644;v00280/m6471;v01110/m651\
    2 v02558/m6535;v05067/m7634 v06335/m7637 v09510/m7642 v12519/m7647"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows056From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762 v21781 v22104 v22141 v22104 v22\
    141 v23623 v23644 v24543 v32078 v25155 v32121 v25155 v32121 v34778 v43749;v01982;v04790 v0617\
    1 v07222 v12351;v21763 v21782 v22105 v22142 v22105 v22142 v23624 v23645 v24544 v32079 v25157 v\
    32122 v25157 v32122 v34779 v43751;v04796 v06177 v07228 v12345;v21756 v21775 v22099 v22136 v220\
    84 v22121 v23615 v23636 v24545 v32062 v25158 v32123 v25156 v32096 v34780 v43750;v02001;v04810 \
    v06184 v07241 v12356;v21764 v21783 v22106 v22143 v22106 v22143 v23625 v23646 v24548 v32080 v25\
    162 v32124 v25162 v32124 v34783 v43752;v21760 v21779 v22102 v22139 v22095 v22132 v23621 v2364\
    2 v24547 v32073 v25161 v32114 v25163 v32109 v34782 v43754;v01960;v05067 v06335 v09510 v12519;v\
    21797 v21818 v22175 v22220 v22175 v22220 v23662 v23685 v27398 v32151 v28256 v32200 v28256 v322\
    00 v38233 v43834"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762/m7930 v21781/m7936 v22104/m794\
    2 v22141/m7945 v22104/m7948 v22141/m7951 v23623/m7954 v23644/m7963 v24543/m7973 v32078/m7979 v\
    25155/m7983 v32121/m7986 v25155/m7989 v32121/m7992 v34778/m7995 v43749/m8003;v01982/m7625;v047\
    90/m7912 v06171/m7915 v07222/m7918 v12351/m7924;v21763/m7930 v21782/m7936 v22105/m7942 v22142/\
    m7945 v22105/m7948 v22142/m7951 v23624/m7954 v23645/m7963 v24544/m7973 v32079/m7979 v25157/m79\
    83 v32122/m7986 v25157/m7989 v32122/m7992 v34779/m7995 v43751/m8003;v04796/m7912 v06177/m7915 \
    v07228/m7919 v12345/m7925;v21756/m7931 v21775/m7937 v22099/m7942 v22136/m7945 v22084/m7948 v22\
    121/m7951 v23615/m7956 v23636/m7965 v24545/m7973 v32062/m7979 v25158/m7983 v32123/m7986 v25156\
    /m7989 v32096/m7992 v34780/m7997 v43750/m8005;v02001/m7625;v04810/m7912 v06184/m7915 v07241/m7\
    918 v12356/m7924;v21764/m7930 v21783/m7936 v22106/m7942 v22143/m7945 v22106/m7948 v22143/m795\
    1 v23625/m7954 v23646/m7963 v24548/m7973 v32080/m7979 v25162/m7983 v32124/m7986 v25162/m7989 v\
    32124/m7992 v34783/m7995 v43752/m8003;v21760/m7931 v21779/m7937 v22102/m7942 v22139/m7945 v220\
    95/m7948 v22132/m7951 v23621/m7957 v23642/m7966 v24547/m7972 v32073/m7979 v25161/m7983 v32114/\
    m7986 v25163/m7989 v32109/m7992 v34782/m7998 v43754/m8006;v01960/m7625;v05067/m7914 v06335/m79\
    17 v09510/m7923 v12519/m7929;v21797/m7935 v21818/m7941 v22175/m7944 v22220/m7947 v22175/m7950 \
    v22220/m7953 v23662/m7961 v23685/m7971 v27398/m7977 v32151/m7981 v28256/m7985 v32200/m7988 v28\
    256/m7991 v32200/m7994 v38233/m8002 v43834/m8011"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078;v00290;v01964;v00349;v01874;v0\
    0093;v00384;v02001;v01927;v00101;v00374;v01997"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078/m6468;v00290/m6472;v01964/m762\
    6;v00349/m6472;v01874/m7626;v00093/m6470;v00384/m6472;v02001/m7626;v01927/m7626;v00101/m6466;v\
    00374/m6473;v01997/m7627"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows056From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 058 starting at column 000. -/
noncomputable def Row058From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879 v02426;v04783 v06164 v07216 v\
    12338;v00908 v02442;v04758 v06089 v07227 v12344;v00384;v00928 v02467;v04810 v06184 v07241 v123\
    56;v04803 v06145 v07234 v12368;v00309;v01124 v02594;v05074 v06342 v09522 v12531"

/-- The serialization and relabeling witnesses for row 058 from column 000. -/
noncomputable def Row058From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879/m6508 v02426/m6533;v04783/m76\
    33 v06164/m7636 v07216/m7641 v12338/m7646;v00908/m6509 v02442/m6534;v04758/m7633 v06089/m7636 \
    v07227/m7641 v12344/m7646;v00384/m6472;v00928/m6508 v02467/m6533;v04810/m7633 v06184/m7636 v07\
    241/m7641 v12356/m7646;v04803/m7633 v06145/m7636 v07234/m7641 v12368/m7646;v00309/m6472;v01124\
    /m6512 v02594/m6535;v05074/m7634 v06342/m7637 v09522/m7642 v12531/m7647"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762 v21781 v22104 v22141 v22104 \
    v22141 v23623 v23644 v24543 v32078 v25155 v32121 v25155 v32121 v34778 v43749;v04796 v06177 v07\
    228 v12345;v21756 v21775 v22099 v22136 v22084 v22121 v23615 v23636 v24545 v32062 v25158 v3212\
    3 v25156 v32096 v34780 v43750;v02001;v04810 v06184 v07241 v12356;v21764 v21783 v22106 v22143 v\
    22106 v22143 v23625 v23646 v24548 v32080 v25162 v32124 v25162 v32124 v34783 v43752;v21760 v217\
    79 v22102 v22139 v22095 v22132 v23621 v23642 v24547 v32073 v25161 v32114 v25163 v32109 v34782 \
    v43754;v01978;v05102 v06356 v09523 v12532;v21798 v21819 v22177 v22222 v22176 v22221 v23663 v23\
    686 v27400 v32152 v28263 v32203 v28257 v32201 v38235 v43836"

/-- The serialization and relabeling witnesses for row 059 from column 000. -/
noncomputable def Row059From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762/m7932 v21781/m7938 v22104/m7\
    943 v22141/m7946 v22104/m7949 v22141/m7952 v23623/m7958 v23644/m7967 v24543/m7975 v32078/m798\
    0 v25155/m7984 v32121/m7987 v25155/m7990 v32121/m7993 v34778/m7999 v43749/m8007;v04796/m7913 v\
    06177/m7916 v07228/m7921 v12345/m7927;v21756/m7933 v21775/m7939 v22099/m7943 v22136/m7946 v220\
    84/m7949 v22121/m7952 v23615/m7959 v23636/m7968 v24545/m7975 v32062/m7980 v25158/m7984 v32123/\
    m7987 v25156/m7990 v32096/m7993 v34780/m8000 v43750/m8008;v02001/m7626;v04810/m7913 v06184/m79\
    16 v07241/m7920 v12356/m7926;v21764/m7932 v21783/m7938 v22106/m7943 v22143/m7946 v22106/m7949 \
    v22143/m7952 v23625/m7958 v23646/m7967 v24548/m7975 v32080/m7980 v25162/m7984 v32124/m7987 v25\
    162/m7990 v32124/m7993 v34783/m7999 v43752/m8007;v21760/m7933 v21779/m7939 v22102/m7943 v22139\
    /m7946 v22095/m7949 v22132/m7952 v23621/m7960 v23642/m7969 v24547/m7974 v32073/m7980 v25161/m7\
    984 v32114/m7987 v25163/m7990 v32109/m7993 v34782/m8001 v43754/m8009;v01978/m7626;v05102/m791\
    4 v06356/m7917 v09523/m7922 v12532/m7928;v21798/m7934 v21819/m7940 v22177/m7944 v22222/m7947 v\
    22176/m7950 v22221/m7953 v23663/m7961 v23686/m7970 v27400/m7976 v32152/m7981 v28263/m7985 v322\
    03/m7988 v28257/m7991 v32201/m7994 v38235/m8002 v43836/m8010"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows056From000
end
end
end

/- ENReplay.Batches.GluingBlock031.B0005 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows056From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 060 starting at column 000. -/
noncomputable def Row060From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00960 v02456;v04765 v06096 v0725\
    3 v12381;v00436;v00973 v02485;v04829 v06197 v07271 v12387;v04823 v06152 v07265 v12405;v00339;v\
    01145 v02573;v05081 v06349 v09515 v12524"

/-- The serialization and relabeling witnesses for row 060 from column 000. -/
noncomputable def Row060From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00960/m6506 v02456/m6530;v04765/m\
    7632 v06096/m7635 v07253/m7639 v12381/m7644;v00436/m6471;v00973/m6506 v02485/m6530;v04829/m763\
    2 v06197/m7635 v07271/m7638 v12387/m7643;v04823/m7632 v06152/m7635 v07265/m7638 v12405/m7643;v\
    00339/m6471;v01145/m6512 v02573/m6535;v05081/m7634 v06349/m7637 v09515/m7642 v12524/m7647"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21754 v21773 v22082 v22119 v2208\
    2 v22119 v23613 v23634 v24550 v32063 v25165 v32097 v25165 v32097 v34785 v43757;v01892;v04777 v\
    06102 v07270 v12386;v21757 v21776 v22085 v22122 v22100 v22137 v23616 v23637 v24554 v32064 v251\
    69 v32098 v25175 v32126 v34789 v43758;v21755 v21774 v22083 v22120 v22093 v22130 v23614 v23635 \
    v24552 v32060 v25168 v32094 v25176 v32110 v34788 v43761;v01870;v05088 v06230 v09516 v12525;v21\
    789 v21810 v22150 v22195 v22168 v22213 v23652 v23675 v27399 v32133 v28262 v32170 v28258 v3220\
    2 v38234 v43835"

/-- The serialization and relabeling witnesses for row 061 from column 000. -/
noncomputable def Row061From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21754/m7930 v21773/m7936 v22082/\
    m7942 v22119/m7945 v22082/m7948 v22119/m7951 v23613/m7954 v23634/m7963 v24550/m7973 v32063/m79\
    79 v25165/m7983 v32097/m7986 v25165/m7989 v32097/m7992 v34785/m7995 v43757/m8003;v01892/m7625;\
    v04777/m7912 v06102/m7915 v07270/m7918 v12386/m7924;v21757/m7930 v21776/m7936 v22085/m7942 v22\
    122/m7945 v22100/m7948 v22137/m7951 v23616/m7954 v23637/m7963 v24554/m7972 v32064/m7978 v25169\
    /m7983 v32098/m7986 v25175/m7989 v32126/m7992 v34789/m7995 v43758/m8003;v21755/m7930 v21774/m7\
    936 v22083/m7942 v22120/m7945 v22093/m7948 v22130/m7951 v23614/m7955 v23635/m7964 v24552/m797\
    2 v32060/m7978 v25168/m7983 v32094/m7986 v25176/m7989 v32110/m7992 v34788/m7996 v43761/m8004;v\
    01870/m7625;v05088/m7914 v06230/m7917 v09516/m7922 v12525/m7928;v21789/m7935 v21810/m7941 v221\
    50/m7944 v22195/m7947 v22168/m7950 v22213/m7953 v23652/m7962 v23675/m7971 v27399/m7976 v32133/\
    m7982 v28262/m7985 v32170/m7988 v28258/m7991 v32202/m7994 v38234/m8002 v43835/m8010"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows056From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 062 starting at column 000. -/
noncomputable def Row062From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00071;v00460;v02019;v01945;v001\
    01;v00309;v01978"

/-- The serialization and relabeling witnesses for row 062 from column 000. -/
noncomputable def Row062From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00071/m6470;v00460/m6471;v02019\
    /m7625;v01945/m7625;v00101/m6469;v00309/m6474;v01978/m7648"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00988 v02499;v04847 v06203 v07\
    293 v12410;v04841 v06158 v07287 v12420;v00374;v01124 v02594;v05102 v06356 v09523 v12532"

/-- The serialization and relabeling witnesses for row 063 from column 000. -/
noncomputable def Row063From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00988/m6506 v02499/m6528;v0484\
    7/m7632 v06203/m7635 v07293/m7639 v12410/m7644;v04841/m7632 v06158/m7635 v07287/m7639 v12420/m\
    7644;v00374/m6471;v01124/m6513 v02594/m6536;v05102/m7634 v06356/m7637 v09523/m7659 v12532/m766\
    3"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows064From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 064 starting at column 000. -/
noncomputable def Row064From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21765 v21784 v22107 v22144 v2\
    2107 v22144 v23626 v23647 v24561 v32081 v25189 v32127 v25189 v32127 v34798 v43763;v21761 v2178\
    0 v22103 v22140 v22096 v22133 v23622 v23643 v24560 v32074 v25187 v32116 v25190 v32111 v34797 v\
    43765;v01997;v05074 v06342 v09522 v12531;v21798 v21819 v22176 v22221 v22177 v22222 v23663 v236\
    86 v27400 v32152 v28257 v32201 v28263 v32203 v38235 v43836"

/-- The serialization and relabeling witnesses for row 064 from column 000. -/
noncomputable def Row064From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21765/m7930 v21784/m7936 v221\
    07/m7942 v22144/m7945 v22107/m7948 v22144/m7951 v23626/m7954 v23647/m7963 v24561/m7973 v32081/\
    m7979 v25189/m7983 v32127/m7986 v25189/m7989 v32127/m7992 v34798/m7995 v43763/m8003;v21761/m79\
    31 v21780/m7937 v22103/m7942 v22140/m7945 v22096/m7948 v22133/m7951 v23622/m7957 v23643/m7966 \
    v24560/m7972 v32074/m7979 v25187/m7983 v32116/m7986 v25190/m7989 v32111/m7992 v34797/m7998 v43\
    765/m8006;v01997/m7625;v05074/m7914 v06342/m7917 v09522/m7923 v12531/m7929;v21798/m7935 v21819\
    /m7941 v22176/m7944 v22221/m7947 v22177/m7950 v22222/m7953 v23663/m7962 v23686/m7971 v27400/m7\
    977 v32152/m7982 v28257/m7985 v32201/m7988 v28263/m7991 v32203/m7994 v38235/m8028 v43836/m8011"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21759 v21778 v22094 v22131 v\
    22094 v22131 v23620 v23641 v24559 v32071 v25188 v32107 v25188 v32107 v34796 v43773;v01923;v050\
    95 v06307 v09529 v12541;v21794 v21815 v22163 v22208 v22172 v22217 v23659 v23682 v27402 v32145 \
    v28264 v32185 v28261 v32191 v38237 v43838"

/-- The serialization and relabeling witnesses for row 065 from column 000. -/
noncomputable def Row065From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21759/m7930 v21778/m7936 v22\
    094/m7942 v22131/m7945 v22094/m7948 v22131/m7951 v23620/m7954 v23641/m7963 v24559/m7973 v32071\
    /m7979 v25188/m7983 v32107/m7986 v25188/m7989 v32107/m7992 v34796/m7995 v43773/m8003;v01923/m7\
    625;v05095/m7914 v06307/m7917 v09529/m7923 v12541/m7929;v21794/m7935 v21815/m7941 v22163/m794\
    4 v22208/m7947 v22172/m7950 v22217/m7953 v23659/m7962 v23682/m7971 v27402/m7976 v32145/m7982 v\
    28264/m7985 v32185/m7988 v28261/m7991 v32191/m7994 v38237/m8028 v43838/m8011"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows064From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 066 starting at column 000. -/
noncomputable def Row066From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078;v00290;v01964"

/-- The serialization and relabeling witnesses for row 066 from column 000. -/
noncomputable def Row066From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00078/m6465;v00290/m6473;v0\
    1964/m7627"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879 v02426;v04783 v0616\
    4 v07216 v12338"

/-- The serialization and relabeling witnesses for row 067 from column 000. -/
noncomputable def Row067From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00879/m6576 v02426/m6597;v\
    04783/m7654 v06164/m7656 v07216/m8012 v12338/m8013"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block031.Rows064From000

open EN.Certificate.ReplayGluingRows.Block031



/-- The pattern keys and flag relabelings for row 068 starting at column 000. -/
noncomputable def Row068From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762 v21781 v22104 v2214\
    1 v22104 v22141 v23623 v23644 v24543 v32078 v25155 v32121 v25155 v32121 v34778 v43749"

/-- The serialization and relabeling witnesses for row 068 from column 000. -/
noncomputable def Row068From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v21762/m8014 v21781/m8015 \
    v22104/m8016 v22141/m8017 v22104/m8018 v22141/m8019 v23623/m8020 v23644/m8021 v24543/m8022 v32\
    078/m8023 v25155/m8024 v32121/m8025 v25155/m8026 v32121/m8027 v34778/m8029 v43749/m8030"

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

end EN.Certificate.ReplayGluingRows.Block031.Rows064From000
end
end
end
