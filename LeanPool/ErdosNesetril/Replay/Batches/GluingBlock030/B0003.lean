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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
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
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P067

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock030.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows032From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03286;v01759 v03286;v03286 v03665;v0\
    3286 v03665;v03323 v03686;v03274 v03641;v03286 v03653;v03286 v03653;v00531;v01449 v02786;v0220\
    8 v03265;v05262 v08838 v08392 v10656;v01486 v02820;v05276 v08845 v08398 v10663;v00566;v01509 v\
    02892;v01472 v02850;v04259 v06417 v06445 v10233;v00566;v01472 v02850;v01509 v02892;v04259 v064\
    45 v06417 v10233;v00537;v01453 v02795;v01453 v02795;v04255 v06403 v06403 v10216;v01490 v02829;\
    v04266 v06424 v06438 v10226;v01490 v02829;v04266 v06438 v06424 v10226;v00556;v01514 v02897"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751/m6822 v03274/m6855;v01759/m6826 v03286/m6856;v\
      01759/m6827 v03286/m6858;v03286/m6831 v03665/m6859;v03286/m6832 v03665/m6861;v03323/m683\
      1 v03686/m6859;v03274/m6831 v03641/m6859;v03286/m6833 v03653/m6859;v03286/m6834 v03653/m\
      6861;v00531/m6487;v01449/m7185 v02786/m7190;v02208/m6812 v03265/m6839;v05262/m7197 v0883\
      8/m7202 v08392/m7207 v10656/m7215;v01486/m7185 v02820/m7190;v05276/m7197 v08845/m7202 v0\
      8398/m7207 v10663/m7215;v00566/m6485;v01509/m7184 v02892/m7190;v01472/m6816 v02850/m6847\
      \x3bv04259/m7495 v06417/m7501 v06445/m7503 v10233/m7509;v00566/m6486;v01472/m7184 v02850\
      /m7190;v01509/m6816 v02892/m6847;v04259/m7496 v06445/m7501 v06417/m7503 v10233/m7510;v00\
      537/m6485;v01453/m7184 v02795/m7190;v01453/m6816 v02795/m6847;v04255/m7496 v06403/m7501 \
      v06403/m7503 v10216/m7510;v01490/m6816 v02829/m6847;v04266/m7495 v06424/m7501 v06438/m75\
      03 v10226/m7509;v01490/m7184 v02829/m7190;v04266/m7496 v06438/m7501 v06424/m7503 v10226/\
      m7510;v00556/m6485;v01514/m7184 v02897/m7190"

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
    03492 v03746;v03307 v03665;v03372 v03665;v03422 v03686;v00551;v01502 v02862;v02224 v03200;v052\
    97 v08852 v08404 v10502;v01639 v02959;v05360 v08873 v08424 v10509;v00627;v01685 v03044;v01548 \
    v02825;v04279 v06466 v06599 v10226;v00674;v01609 v02964;v01609 v02909;v04297 v06494 v06522 v10\
    240;v00566;v01509 v02871;v01472 v02810;v04259 v06410 v06431 v10221;v01567 v02846;v04285 v0647\
    3 v06592 v10233;v01646 v02968;v04301 v06487 v06557 v10240;v00620;v01689 v03049"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6829 v03356/m6855;v01819/m6828 v03409/m6855;v0337\
    2/m6831 v03718/m6859;v03422/m6832 v03746/m6864;v03492/m6831 v03746/m6865;v03307/m6831 v03665/m\
    6864;v03372/m6833 v03665/m6865;v03422/m6834 v03686/m6868;v00551/m6487;v01502/m7185 v02862/m719\
    0;v02224/m6812 v03200/m6841;v05297/m7197 v08852/m7202 v08404/m7208 v10502/m7215;v01639/m7185 v\
    02959/m7190;v05360/m7197 v08873/m7202 v08424/m7208 v10509/m7215;v00627/m6485;v01685/m7184 v030\
    44/m7190;v01548/m6816 v02825/m6846;v04279/m7495 v06466/m7501 v06599/m7503 v10226/m7507;v00674/\
    m6487;v01609/m7184 v02964/m7189;v01609/m6817 v02909/m6846;v04297/m7496 v06494/m7501 v06522/m75\
    03 v10240/m7505;v00566/m6487;v01509/m7185 v02871/m7190;v01472/m6817 v02810/m6846;v04259/m7497 \
    v06410/m7501 v06431/m7503 v10221/m7509;v01567/m6817 v02846/m6846;v04285/m7497 v06473/m7501 v06\
    592/m7503 v10233/m7507;v01646/m7185 v02968/m7190;v04301/m7497 v06487/m7501 v06557/m7503 v10240\
    /m7507;v00620/m6485;v01689/m7184 v03049/m7190"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows032From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v03422 v03746;v03372 v03718;v03492 v03746;\
    v03307 v03665;v03422 v03686;v03372 v03665;v00561;v01465 v02807;v02228 v03203;v05269 v08810 v08\
    350 v10446;v01560 v02843;v05311 v08817 v08357 v10453;v00674;v01609 v02909;v01609 v02964;v0429\
    7 v06522 v06494 v10240;v00627;v01548 v02825;v01685 v03044;v04279 v06599 v06466 v10226;v00566;v\
    01472 v02810;v01509 v02871;v04259 v06431 v06410 v10221;v01646 v02968;v04301 v06557 v06487 v102\
    40;v01567 v02846;v04285 v06592 v06473 v10233;v00670;v01614 v02918"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6830 v03356/m6857;v03422/m6831 v03746/m6859;v033\
    72/m6832 v03718/m6861;v03492/m6832 v03746/m6863;v03307/m6832 v03665/m6866;v03422/m6833 v03686/\
    m6865;v03372/m6834 v03665/m6867;v00561/m6488;v01465/m7185 v02807/m7190;v02228/m6813 v03203/m68\
    42;v05269/m7197 v08810/m7202 v08350/m7208 v10446/m7215;v01560/m7185 v02843/m7189;v05311/m7197 \
    v08817/m7202 v08357/m7208 v10453/m7215;v00674/m6485;v01609/m7185 v02909/m7189;v01609/m6816 v02\
    964/m6846;v04297/m7498 v06522/m7501 v06494/m7503 v10240/m7506;v00627/m6486;v01548/m7184 v02825\
    /m7189;v01685/m6816 v03044/m6847;v04279/m7496 v06599/m7501 v06466/m7503 v10226/m7508;v00566/m6\
    488;v01472/m7185 v02810/m7189;v01509/m6817 v02871/m6847;v04259/m7498 v06431/m7501 v06410/m750\
    3 v10221/m7510;v01646/m6817 v02968/m6847;v04301/m7498 v06557/m7501 v06487/m7503 v10240/m7508;v\
    01567/m7185 v02846/m7189;v04285/m7498 v06592/m7501 v06473/m7503 v10233/m7508;v00670/m6485;v016\
    14/m7185 v02918/m7189"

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
      03767;v03665 v03767;v03686 v03779;v00703;v02330 v03446;v02330 v03446;v05925 v08988 v0898\
      8 v10905;v02378 v03495;v05934 v08995 v09014 v10910;v00684;v02394 v03511;v02279 v03338;v0\
      5905 v08970 v09048 v10891;v00703;v02330 v03446;v02330 v03446;v05925 v08988 v08988 v10905\
      \x3bv00709;v02334 v03449;v02298 v03359;v05888 v08921 v08942 v10877;v02311 v03375;v05918 \
      v08976 v09055 v10898;v02378 v03495;v05934 v08995 v09014 v10910;v00679;v02399 v03515"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6835 v03759/m6869;v03653/m6835 v03767/m6869;v03\
    665/m6836 v03767/m6871;v03653/m6837 v03767/m6872;v03665/m6838 v03767/m6873;v03686/m6836 v03779\
    /m6870;v00703/m6494;v02330/m7187 v03446/m7192;v02330/m6814 v03446/m6843;v05925/m7231 v08988/m7\
    203 v08988/m7209 v10905/m7247;v02378/m7187 v03495/m7192;v05934/m7198 v08995/m7203 v09014/m720\
    9 v10910/m7216;v00684/m6490;v02394/m7186 v03511/m7191;v02279/m6904 v03338/m6848;v05905/m7499 v\
    08970/m7502 v09048/m7504 v10891/m7511;v00703/m6489;v02330/m7186 v03446/m7191;v02330/m6818 v034\
    46/m6848;v05925/m7500 v08988/m7502 v08988/m7504 v10905/m7512;v00709/m6494;v02334/m7187 v03449/\
    m7192;v02298/m6818 v03359/m6848;v05888/m7499 v08921/m7502 v08942/m7504 v10877/m7511;v02311/m69\
    04 v03375/m6848;v05918/m7499 v08976/m7502 v09055/m7504 v10898/m7511;v02378/m7186 v03495/m7191;\
    v05934/m7499 v08995/m7502 v09014/m7504 v10910/m7511;v00679/m6490;v02399/m7186 v03515/m7221"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows040From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03653 v03767;v03686 v0377\
    9;v03665 v03767;v00709;v02298 v03359;v02334 v03449;v05888 v08942 v08921 v10877;v02315 v03378;v\
    05895 v08949 v08928 v10884;v00703;v02330 v03446;v02330 v03446;v05925 v08988 v08988 v10905;v006\
    84;v02279 v03338;v02394 v03511;v05905 v09048 v08970 v10891;v00709;v02298 v03359;v02334 v03449;\
    v05888 v08942 v08921 v10877;v02378 v03495;v05934 v09014 v08995 v10910;v02311 v03375;v05918 v09\
    055 v08976 v10898;v00700;v02339 v03458"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6908 v03759/m6919;v03665/m6909 v03767/m6923;v0\
    3653/m6910 v03767/m6926;v03686/m6909 v03779/m6920;v03665/m6911 v03767/m6927;v00709/m6500;v0229\
    8/m7187 v03359/m7192;v02334/m6815 v03449/m6844;v05888/m7231 v08942/m7203 v08921/m7209 v10877/m\
    7247;v02315/m7186 v03378/m7191;v05895/m7231 v08949/m7203 v08928/m7209 v10884/m7247;v00703/m648\
    9;v02330/m7186 v03446/m7191;v02330/m6818 v03446/m6848;v05925/m7500 v08988/m7502 v08988/m7504 v\
    10905/m7512;v00684/m6574;v02279/m7217 v03338/m7191;v02394/m6818 v03511/m6848;v05905/m7500 v090\
    48/m7502 v08970/m7504 v10891/m7512;v00709/m6496;v02298/m7186 v03359/m7191;v02334/m6819 v03449/\
    m6849;v05888/m7500 v08942/m7502 v08921/m7504 v10877/m7512;v02378/m6818 v03495/m6848;v05934/m75\
    00 v09014/m7502 v08995/m7504 v10910/m7512;v02311/m7217 v03375/m7191;v05918/m7500 v09055/m7502 \
    v08976/m7504 v10898/m7512;v00700/m6489;v02339/m7186 v03458/m7191"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v03686 v03779;v03746 v03779;v03746 v037\
    79;v00723;v02348 v03412;v02348 v03326;v05930 v08956 v08982 v10780;v02378 v03428;v05934 v08963 \
    v09008 v10787;v00698;v02407 v03446;v02327 v03396;v05941 v08988 v09062 v10811;v00698;v02327 v03\
    396;v02407 v03446;v05941 v09062 v08988 v10811;v00721;v02352 v03412;v02352 v03412;v05901 v0895\
    6 v08956 v10806;v02375 v03425;v05958 v09014 v09068 v10818;v02375 v03425;v05958 v09068 v09014 v\
    10818;v00695;v02415 v03453"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6835 v03767/m6924;v03686/m6913 v03779/m6\
      921;v03746/m6835 v03779/m6922;v03746/m6908 v03779/m6925;v00723/m7513;v02348/m7219 v03412\
      /m7192;v02348/m6901 v03326/m6843;v05930/m7231 v08956/m7238 v08982/m7209 v10780/m7216;v02\
      378/m7218 v03428/m7221;v05934/m7230 v08963/m7238 v09008/m7209 v10787/m7216;v00698/m6492;\
      v02407/m7217 v03446/m7221;v02327/m6904 v03396/m6848;v05941/m7499 v08988/m7517 v09062/m75\
      04 v10811/m7511;v00698/m6493;v02327/m7217 v03396/m7191;v02407/m6904 v03446/m6917;v05941/\
      m7500 v09062/m7502 v08988/m7518 v10811/m7512;v00721/m6492;v02352/m7187 v03412/m7221;v023\
      52/m6819 v03412/m6917;v05901/m7500 v08956/m7502 v08956/m7504 v10806/m7512;v02375/m6904 v\
      03425/m6917;v05958/m7499 v09014/m7517 v09068/m7518 v10818/m7511;v02375/m7217 v03425/m722\
      1;v05958/m7500 v09068/m7517 v09014/m7518 v10818/m7512;v00695/m6490;v02415/m7186 v03453/m\
      7221"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows040From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03665 v03767;v0068\
      4;v02279 v03338;v02394 v03511;v05905 v09048 v08970 v10891;v02311 v03375;v05918 v09055 v0\
      8976 v10898;v00709;v02334 v03449;v02298 v03359;v05888 v08921 v08942 v10877;v00709;v0229\
      8 v03359;v02334 v03449;v05888 v08942 v08921 v10877;v00690;v02283 v03341;v02283 v03341;v0\
      5884 v08908 v08908 v10872;v02315 v03378;v05895 v08928 v08949 v10884;v02315 v03378;v0589\
      5 v08949 v08928 v10884;v00700;v02339 v03458"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6913 v03759/m6928;v03665/m6912 v03767/m\
      6929;v03665/m6914 v03767/m6931;v00684/m7514;v02279/m7219 v03338/m7192;v02394/m6814 v0351\
      1/m6843;v05905/m7231 v09048/m7203 v08970/m7209 v10891/m7247;v02311/m7219 v03375/m7192;v0\
      5918/m7231 v09055/m7203 v08976/m7209 v10898/m7247;v00709/m6494;v02334/m7187 v03449/m7192\
      \x3bv02298/m6818 v03359/m6848;v05888/m7499 v08921/m7502 v08942/m7504 v10877/m7511;v00709\
      /m6496;v02298/m7186 v03359/m7191;v02334/m6819 v03449/m6849;v05888/m7500 v08942/m7502 v08\
      921/m7504 v10877/m7512;v00690/m6500;v02283/m7187 v03341/m7192;v02283/m6819 v03341/m6849;\
      v05884/m7500 v08908/m7502 v08908/m7504 v10872/m7512;v02315/m6819 v03378/m6849;v05895/m74\
      99 v08928/m7502 v08949/m7504 v10884/m7511;v02315/m7187 v03378/m7192;v05895/m7500 v08949/\
      m7502 v08928/m7504 v10884/m7512;v00700/m6494;v02339/m7187 v03458/m7192"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v03746 v03779;v00698;v02327 v03396;v0\
    2407 v03446;v05941 v09062 v08988 v10811;v02375 v03425;v05958 v09068 v09014 v10818;v00707;v0241\
    1 v03449;v02295 v03289;v05912 v08921 v09034 v10766;v00723;v02348 v03412;v02348 v03326;v05930 v\
    08956 v08982 v10780;v00709;v02334 v03399;v02298 v03292;v05888 v08915 v08935 v10759;v02311 v033\
    10;v05918 v08928 v09041 v10773;v02378 v03428;v05934 v08963 v09008 v10787;v00695;v02415 v03453"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6837 v03767/m6930;v03746/m6914 v03779/\
      m6933;v00698/m6502;v02327/m7219 v03396/m7192;v02407/m6900 v03446/m6915;v05941/m7231 v090\
      62/m7203 v08988/m7241 v10811/m7247;v02375/m7220 v03425/m7222;v05958/m7231 v09068/m7238 v\
      09014/m7241 v10818/m7247;v00707/m6495;v02411/m7187 v03449/m7222;v02295/m6904 v03289/m684\
      8;v05912/m7499 v08921/m7517 v09034/m7504 v10766/m7511;v00723/m6574;v02348/m7217 v03412/m\
      7191;v02348/m6905 v03326/m6848;v05930/m7500 v08956/m7517 v08982/m7504 v10780/m7511;v0070\
      9/m6502;v02334/m7219 v03399/m7192;v02298/m6907 v03292/m6849;v05888/m7515 v08915/m7502 v0\
      8935/m7504 v10759/m7511;v02311/m6905 v03310/m6848;v05918/m7515 v08928/m7517 v09041/m750\
      4 v10773/m7511;v02378/m7220 v03428/m7222;v05934/m7515 v08963/m7517 v09008/m7504 v10787/m\
      7511;v00695/m6495;v02415/m7187 v03453/m7222"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows040From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v00707;v02295 v03289;v02411 v03449;v\
    05912 v09034 v08921 v10766;v02311 v03310;v05918 v09041 v08928 v10773;v00723;v02348 v03326;v023\
    48 v03412;v05930 v08982 v08956 v10780;v00707;v02295 v03289;v02411 v03449;v05912 v09034 v08921 \
    v10766;v00709;v02298 v03292;v02334 v03399;v05888 v08935 v08915 v10759;v02378 v03428;v05934 v09\
    008 v08963 v10787;v02311 v03310;v05918 v09041 v08928 v10773;v00719;v02356 v03330"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6910 v03767/m6932;v00707/m6503;v02295/m722\
    0 v03289/m7192;v02411/m6815 v03449/m6916;v05912/m7231 v09034/m7203 v08921/m7241 v10766/m7247;v\
    02311/m7220 v03310/m7192;v05918/m7232 v09041/m7203 v08928/m7241 v10773/m7247;v00723/m6490;v023\
    48/m7218 v03326/m7191;v02348/m6904 v03412/m6848;v05930/m7516 v08982/m7502 v08956/m7518 v10780/\
    m7512;v00707/m6497;v02295/m7217 v03289/m7191;v02411/m6819 v03449/m6918;v05912/m7500 v09034/m75\
    02 v08921/m7518 v10766/m7512;v00709/m6575;v02298/m7220 v03292/m7192;v02334/m6906 v03399/m6849;\
    v05888/m7516 v08935/m7502 v08915/m7504 v10759/m7512;v02378/m6907 v03428/m6918;v05934/m7516 v09\
    008/m7502 v08963/m7518 v10787/m7512;v02311/m7218 v03310/m7191;v05918/m7516 v09041/m7502 v08928\
    /m7518 v10773/m7512;v00719/m6490;v02356/m7218 v03330/m7221"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080;v00294;v00464;v01181;v00353;v01202;v00105;\
    v00391;v00316;v01133;v00109;v00323;v00381;v01138;v00088;v00297;v00287;v01117;v00346;v01154;v00\
    356;v01159;v00098;v00395"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080/m6469;v00294/m6480;v00464/m6471;v01181/m66\
    41;v00353/m6480;v01202/m6641;v00105/m6467;v00391/m6480;v00316/m6473;v01133/m6642;v00109/m6468;\
    v00323/m6479;v00381/m6474;v01138/m6643;v00088/m6469;v00297/m6480;v00287/m6474;v01117/m6642;v00\
    346/m6474;v01154/m6642;v00356/m6480;v01159/m6643;v00098/m6467;v00395/m6480"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows040From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882 v02422;v01181 v02736;v04002 v06194 v0558\
    6 v09670;v00913 v02438;v04009 v06181 v05593 v09676;v00391;v00934 v02469;v01133 v02597;v03989 v\
    06077 v05527 v09646;v00323;v00899 v02456;v01138 v02602;v03976 v06096 v05506 v09632;v00297;v008\
    85 v02428;v01117 v02560;v03970 v06071 v05492 v09613;v01154 v02576;v03995 v06083 v05520 v09639;\
    v00917 v02442;v03983 v06089 v05513 v09625;v00395;v00938 v02473"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882/m6656 v02422/m6710;v01181/m6641 v02736/m6\
    675;v04002/m7141 v06194/m7149 v05586/m7156 v09670/m7180;v00913/m6753 v02438/m6778;v04009/m747\
    6 v06181/m7481 v05593/m7156 v09676/m7180;v00391/m6480;v00934/m6656 v02469/m6710;v01133/m6642 v\
    02597/m6676;v03989/m7477 v06077/m7482 v05527/m7485 v09646/m7488;v00323/m6479;v00899/m6654 v024\
    56/m6708;v01138/m6643 v02602/m6677;v03976/m7477 v06096/m7482 v05506/m7485 v09632/m7488;v00297/\
    m6480;v00885/m6656 v02428/m6710;v01117/m6642 v02560/m6676;v03970/m7477 v06071/m7482 v05492/m74\
    85 v09613/m7488;v01154/m6642 v02576/m6676;v03995/m7477 v06083/m7482 v05520/m7485 v09639/m7488;\
    v00917/m6753 v02442/m7474;v03983/m7478 v06089/m7483 v05513/m7485 v09625/m7488;v00395/m6480;v00\
    938/m6656 v02473/m6710"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991 v02495;v04054 v05670 v06111 v09737;v0120\
    2 v02660;v04060 v05656 v06117 v09718;v00378;v01214 v02746;v01129 v02588;v04912 v08237 v08252 v\
    10363;v00381;v01138 v02602;v01210 v02740;v04913 v08251 v08238 v10364;v00458;v01180 v02733;v011\
    71 v02719;v04908 v08232 v08233 v10357;v01192 v02643;v04919 v08244 v08259 v10370;v01201 v02657;\
    v04920 v08258 v08245 v10371;v00372;v01215 v02749"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991/m6506 v02495/m6528;v04054/m7099 v05670/m\
    7102 v06111/m7104 v09737/m7108;v01202/m6517 v02660/m6540;v04060/m7099 v05656/m7102 v06117/m710\
    4 v09718/m7108;v00378/m6471;v01214/m6516 v02746/m6539;v01129/m6513 v02588/m6536;v04912/m7457 v\
    08237/m7460 v08252/m7463 v10363/m7464;v00381/m6472;v01138/m6517 v02602/m6540;v01210/m6512 v027\
    40/m6535;v04913/m7458 v08251/m7461 v08238/m7462 v10364/m7465;v00458/m6471;v01180/m6517 v02733/\
    m6540;v01171/m6513 v02719/m6536;v04908/m7459 v08232/m7461 v08233/m7463 v10357/m7464;v01192/m65\
    13 v02643/m6536;v04919/m7459 v08244/m7461 v08259/m7463 v10370/m7464;v01201/m6517 v02657/m6540;\
    v04920/m7466 v08258/m7461 v08245/m7463 v10371/m7465;v00372/m6471;v01215/m6516 v02749/m6539"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock030.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows048From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025 v16547 v16924 v18672 v16924 v18672 v248\
    81 v27329 v16533 v25149 v18650 v28303 v18650 v28303 v27318 v37240;v04009 v06181 v05551 v09628;\
    v16026 v16545 v16925 v18669 v16918 v18665 v24875 v27325 v16534 v25144 v18651 v28297 v18643 v28\
    289 v27311 v37232;v01214;v04014 v06127 v05604 v09701;v04912 v08249 v08252 v10390;v16233 v2176\
    7 v18094 v25752 v18087 v25739 v27618 v37038 v17682 v32058 v19113 v32625 v19105 v32615 v27943 v\
    41139;v01138;v03976 v06096 v05506 v09632;v04913 v08251 v08238 v10364;v16231 v21773 v18084 v257\
    44 v18084 v25744 v27611 v37049 v17680 v32063 v19099 v32619 v19099 v32619 v27935 v41138;v01180;\
    v04001 v06191 v05583 v09668;v04908 v08299 v08233 v10378;v16230 v21771 v18091 v25777 v18083 v25\
    738 v27610 v37043 v17679 v32057 v19107 v32639 v19098 v32614 v27934 v41135;v04919 v08304 v0825\
    9 v10298;v16234 v21772 v18096 v25779 v18088 v25740 v27616 v37044 v17683 v32059 v19110 v32604 v\
    19106 v32616 v27941 v41129;v04008 v06177 v05548 v09626;v16232 v21775 v18093 v25778 v18085 v257\
    41 v27613 v37047 v17681 v32062 v19109 v32637 v19100 v32617 v27937 v41137;v01215;v04016 v06129 \
    v05608 v09705"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025/m7449 v16547/m7416 v16924/m7450 v18672/\
    m7421 v16924/m7451 v18672/m7424 v24881/m7452 v27329/m7429 v16533/m7432 v25149/m7588 v18650/m74\
    38 v28303/m7598 v18650/m7441 v28303/m7453 v27318/m7444 v37240/m7454;v04009/m7524 v06181/m7529 \
    v05551/m7406 v09628/m7541;v16026/m7544 v16545/m7552 v16925/m7450 v18669/m7421 v16918/m7451 v18\
    665/m7424 v24875/m7569 v27325/m7429 v16534/m7581 v25144/m7589 v18651/m7438 v28297/m7598 v18643\
    /m7441 v28289/m7453 v27311/m7445 v37232/m7611;v01214/m6640;v04014/m7400 v06127/m7402 v05604/m7\
    406 v09701/m7541;v04912/m7519 v08249/m7527 v08252/m7533 v10390/m7537;v16233/m7546 v21767/m755\
    4 v18094/m7559 v25752/m7562 v18087/m7564 v25739/m7567 v27618/m7571 v37038/m7579 v17682/m7583 v\
    32058/m7591 v19113/m7596 v32625/m7599 v19105/m7602 v32615/m7604 v27943/m7608 v41139/m7615;v011\
    38/m6641;v03976/m7400 v06096/m7402 v05506/m7406 v09632/m7409;v04913/m7520 v08251/m7528 v08238/\
    m7532 v10364/m7538;v16231/m7545 v21773/m7553 v18084/m7559 v25744/m7562 v18084/m7564 v25744/m75\
    67 v27611/m7571 v37049/m7576 v17680/m7582 v32063/m7591 v19099/m7596 v32619/m7599 v19099/m7602 \
    v32619/m7604 v27935/m7608 v41138/m7612;v01180/m6641;v04001/m7400 v06191/m7402 v05583/m7406 v09\
    668/m7541;v04908/m7521 v08299/m7527 v08233/m7533 v10378/m7538;v16230/m7546 v21771/m7554 v18091\
    /m7559 v25777/m7562 v18083/m7564 v25738/m7567 v27610/m7571 v37043/m7579 v17679/m7583 v32057/m7\
    591 v19107/m7596 v32639/m7599 v19098/m7602 v32614/m7604 v27934/m7608 v41135/m7615;v04919/m752\
    1 v08304/m7527 v08259/m7533 v10298/m7538;v16234/m7546 v21772/m7554 v18096/m7559 v25779/m7562 v\
    18088/m7564 v25740/m7567 v27616/m7571 v37044/m7579 v17683/m7583 v32059/m7591 v19110/m7596 v326\
    04/m7599 v19106/m7602 v32616/m7604 v27941/m7608 v41129/m7613;v04008/m7524 v06177/m7529 v05548/\
    m7406 v09626/m7541;v16232/m7547 v21775/m7555 v18093/m7559 v25778/m7562 v18085/m7564 v25741/m75\
    67 v27613/m7571 v37047/m7577 v17681/m7584 v32062/m7592 v19109/m7596 v32637/m7599 v19100/m7602 \
    v32617/m7604 v27937/m7608 v41137/m7613;v01215/m6640;v04016/m7400 v06129/m7402 v05608/m7406 v09\
    705/m7541"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963 v02454;v04034 v06174 v05558 v0963\
      5;v00441;v00979 v02483;v01230 v02691;v04040 v06120 v05569 v09661;v00356;v00917 v02442;v0\
      1201 v02657;v04008 v06177 v05548 v09626;v00356;v00917 v02442;v01159 v02581;v03983 v0608\
      9 v05499 v09620;v01269 v02670;v04047 v06145 v05562 v09654;v00964 v02455;v04033 v06171 v0\
      5555 v09633;v00444;v00983 v02490"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963/m6656 v02454/m7164;v04034/m7141 v\
      06174/m7149 v05558/m7156 v09635/m7180;v00441/m6479;v00979/m6654 v02483/m6777;v01230/m664\
      2 v02691/m6677;v04040/m7477 v06120/m7482 v05569/m7485 v09661/m7487;v00356/m6479;v00917/m\
      6654 v02442/m6777;v01201/m6643 v02657/m6677;v04008/m7477 v06177/m7482 v05548/m7485 v0962\
      6/m7487;v00356/m6480;v00917/m6656 v02442/m7164;v01159/m6643 v02581/m6677;v03983/m7477 v0\
      6089/m7482 v05499/m7485 v09620/m7488;v01269/m6642 v02670/m6676;v04047/m7477 v06145/m748\
      2 v05562/m7485 v09654/m7487;v00964/m6654 v02455/m6777;v04033/m7477 v06171/m7482 v05555/m\
      7485 v09633/m7487;v00444/m6480;v00983/m6656 v02490/m7164"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows048From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030 v16544 v16919 v18664 v16919 v18664 v2\
    4874 v27324 v16539 v25143 v18644 v28288 v18644 v28288 v27310 v37231;v01230;v04040 v06120 v0563\
    2 v09686;v04924 v08263 v08283 v10396;v16238 v21769 v18100 v25749 v18105 v25753 v27625 v37041 v\
    17688 v32068 v19120 v32623 v19126 v32624 v27951 v41140;v01159;v03983 v06089 v05513 v09625;v049\
    20 v08258 v08245 v10371;v16232 v21775 v18085 v25741 v18093 v25778 v27613 v37047 v17681 v32062 \
    v19100 v32617 v19109 v32637 v27937 v41137;v01201;v04008 v06177 v05590 v09674;v04920 v08306 v08\
    245 v10385;v16232 v21775 v18092 v25765 v18086 v25745 v27612 v37045 v17681 v32062 v19108 v3263\
    4 v19101 v32618 v27936 v41136;v04935 v08323 v08290 v10305;v16239 v21779 v18102 v25767 v18106 v\
    25760 v27623 v37046 v17689 v32073 v19117 v32602 v19127 v32629 v27949 v41130;v04033 v06171 v055\
    55 v09633;v16237 v21782 v18099 v25766 v18099 v25766 v27620 v37049 v17687 v32079 v19116 v32633 \
    v19116 v32633 v27945 v41138;v01231;v04042 v06123 v05636 v09691"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030/m7449 v16544/m7416 v16919/m7450 v1866\
    4/m7421 v16919/m7451 v18664/m7424 v24874/m7452 v27324/m7429 v16539/m7432 v25143/m7588 v18644/m\
    7438 v28288/m7598 v18644/m7441 v28288/m7453 v27310/m7444 v37231/m7454;v01230/m6640;v04040/m740\
    0 v06120/m7402 v05632/m7406 v09686/m7409;v04924/m7519 v08263/m7527 v08283/m7532 v10396/m7537;v\
    16238/m7545 v21769/m7553 v18100/m7559 v25749/m7562 v18105/m7564 v25753/m7567 v27625/m7571 v370\
    41/m7579 v17688/m7582 v32068/m7591 v19120/m7596 v32623/m7599 v19126/m7602 v32624/m7604 v27951/\
    m7608 v41140/m7614;v01159/m6641;v03983/m7400 v06089/m7402 v05513/m7406 v09625/m7409;v04920/m75\
    20 v08258/m7528 v08245/m7532 v10371/m7538;v16232/m7545 v21775/m7553 v18085/m7559 v25741/m7562 \
    v18093/m7564 v25778/m7567 v27613/m7570 v37047/m7576 v17681/m7582 v32062/m7590 v19100/m7596 v32\
    617/m7599 v19109/m7602 v32637/m7604 v27937/m7607 v41137/m7612;v01201/m6641;v04008/m7400 v06177\
    /m7402 v05590/m7406 v09674/m7409;v04920/m7522 v08306/m7528 v08245/m7533 v10385/m7538;v16232/m7\
    546 v21775/m7554 v18092/m7559 v25765/m7562 v18086/m7564 v25745/m7567 v27612/m7571 v37045/m757\
    8 v17681/m7583 v32062/m7591 v19108/m7596 v32634/m7599 v19101/m7602 v32618/m7604 v27936/m7608 v\
    41136/m7614;v04935/m7521 v08323/m7527 v08290/m7533 v10305/m7538;v16239/m7546 v21779/m7554 v181\
    02/m7559 v25767/m7562 v18106/m7564 v25760/m7567 v27623/m7571 v37046/m7578 v17689/m7583 v32073/\
    m7591 v19117/m7596 v32602/m7599 v19127/m7602 v32629/m7604 v27949/m7608 v41130/m7613;v04033/m74\
    00 v06171/m7402 v05555/m7406 v09633/m7541;v16237/m7545 v21782/m7553 v18099/m7559 v25766/m7562 \
    v18099/m7564 v25766/m7567 v27620/m7571 v37049/m7577 v17687/m7582 v32079/m7591 v19116/m7596 v32\
    633/m7599 v19116/m7602 v32633/m7604 v27945/m7608 v41138/m7613;v01231/m6640;v04042/m7400 v06123\
    /m7402 v05636/m7406 v09691/m7409"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080;v00464;v00294;v01181;v00099;v00388;v\
    00388;v01216;v00108;v00392;v00322;v01139;v00353;v01202;v00440;v01236;v00077;v00468"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080/m6465;v00464/m6479;v00294/m6473;v011\
    81/m6642;v00099/m6465;v00388/m6479;v00388/m6473;v01216/m6643;v00108/m6467;v00392/m6480;v00322/\
    m6473;v01139/m6642;v00353/m6473;v01202/m6642;v00440/m6479;v01236/m6642;v00077/m6465;v00468/m64\
    79"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows048From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991 v02495;v01181 v02736;v04054 v06111 \
    v05670 v09737;v00388;v00931 v02463;v01216 v02750;v04015 v06130 v05607 v09703;v00392;v00935 v02\
    471;v01139 v02605;v03990 v06080 v05530 v09650;v01202 v02660;v04060 v06117 v05656 v09718;v0097\
    8 v02482;v04041 v06124 v05635 v09690;v00468;v00995 v02502"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991/m6654 v02495/m6708;v01181/m6642 v02\
    736/m6676;v04054/m7477 v06111/m7482 v05670/m7485 v09737/m7488;v00388/m6479;v00931/m6654 v02463\
    /m6708;v01216/m6643 v02750/m6677;v04015/m7477 v06130/m7482 v05607/m7485 v09703/m7487;v00392/m6\
    480;v00935/m6656 v02471/m6710;v01139/m6642 v02605/m6676;v03990/m7477 v06080/m7482 v05530/m748\
    5 v09650/m7488;v01202/m6642 v02660/m6676;v04060/m7477 v06117/m7482 v05656/m7485 v09718/m7488;v\
    00978/m6655 v02482/m6709;v04041/m7478 v06124/m7483 v05635/m7485 v09690/m7488;v00468/m6479;v009\
    95/m6654 v02502/m6708"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882 v02422;v04002 v05586 v06194 v\
      09670;v00388;v01216 v02750;v00931 v02463;v04015 v05607 v06130 v09703;v00322;v01139 v0260\
      5;v00898 v02451;v03977 v05509 v06099 v09636;v00913 v02438;v04009 v05593 v06181 v09676;v0\
      1236 v02694;v04021 v05600 v06155 v09696;v00278;v01176 v02731"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882/m6576 v02422/m6597;v04002/m7467 v0\
    5586/m7469 v06194/m7470 v09670/m7472;v00388/m6473;v01216/m6582 v02750/m6604;v00931/m6576 v0246\
    3/m6597;v04015/m7467 v05607/m7469 v06130/m7470 v09703/m7472;v00322/m6473;v01139/m6582 v02605/m\
    6604;v00898/m6576 v02451/m6597;v03977/m7467 v05509/m7469 v06099/m7470 v09636/m7473;v00913/m657\
    7 v02438/m6598;v04009/m7468 v05593/m7469 v06181/m7471 v09676/m7472;v01236/m6582 v02694/m6605;v\
    04021/m7467 v05600/m7469 v06155/m7470 v09696/m7472;v00278/m6473;v01176/m6582 v02731/m6604"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows048From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025 v16533 v16924 v18650 v16924 v1865\
    0 v24881 v27318 v16547 v25149 v18672 v28303 v18672 v28303 v27329 v37240;v01216;v04015 v06130 v\
    05607 v09703;v04015 v05607 v06130 v09703;v16027 v16536 v16926 v18654 v16926 v18654 v24882 v273\
    20 v16536 v25150 v18654 v28304 v18654 v28304 v27320 v37241;v01139;v03990 v06080 v05530 v09650;\
    v03977 v05509 v06099 v09636;v16023 v16528 v16914 v18635 v16914 v18635 v24871 v27304 v16531 v25\
    140 v18639 v28284 v18639 v28284 v27306 v37227;v04009 v05551 v06181 v09628;v16026 v16534 v1691\
    8 v18643 v16925 v18651 v24875 v27311 v16545 v25144 v18665 v28289 v18669 v28297 v27325 v37232;v\
    04041 v06124 v05572 v09663;v16028 v16535 v16927 v18653 v16921 v18652 v24878 v27319 v16541 v251\
    46 v18660 v28299 v18647 v28292 v27314 v37235;v01176;v04055 v06110 v05671 v09738"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025/m7548 v16533/m7556 v16924/m7560 v\
    18650/m7563 v16924/m7565 v18650/m7568 v24881/m7572 v27318/m7580 v16547/m7585 v25149/m7593 v186\
    72/m7597 v28303/m7600 v18672/m7603 v28303/m7605 v27329/m7609 v37240/m7616;v01216/m6643;v04015/\
    m7525 v06130/m7530 v05607/m7536 v09703/m7542;v04015/m7139 v05607/m7154 v06130/m7534 v09703/m75\
    39;v16027/m7551 v16536/m7556 v16926/m7561 v18654/m7563 v16926/m7566 v18654/m7568 v24882/m7574 \
    v27320/m7580 v16536/m7585 v25150/m7593 v18654/m7597 v28304/m7600 v18654/m7603 v28304/m7606 v27\
    320/m7609 v37241/m7618;v01139/m6642;v03990/m7525 v06080/m7530 v05530/m7536 v09650/m7543;v03977\
    /m7139 v05509/m7154 v06099/m7534 v09636/m7540;v16023/m7548 v16528/m7556 v16914/m7560 v18635/m7\
    563 v16914/m7565 v18635/m7568 v24871/m7572 v27304/m7580 v16531/m7585 v25140/m7593 v18639/m759\
    7 v28284/m7600 v18639/m7603 v28284/m7605 v27306/m7609 v37227/m7616;v04009/m7523 v05551/m7154 v\
    06181/m7535 v09628/m7539;v16026/m7550 v16534/m7557 v16918/m7560 v18643/m7563 v16925/m7565 v186\
    51/m7568 v24875/m7573 v27311/m7580 v16545/m7586 v25144/m7594 v18665/m7597 v28289/m7600 v18669/\
    m7603 v28297/m7605 v27325/m7610 v37232/m7617;v04041/m7526 v06124/m7531 v05572/m7536 v09663/m75\
    42;v16028/m7549 v16535/m7558 v16927/m7560 v18653/m7563 v16921/m7566 v18652/m7568 v24878/m7575 \
    v27319/m7580 v16541/m7587 v25146/m7595 v18660/m7597 v28299/m7601 v18647/m7603 v28292/m7606 v27\
    314/m7610 v37235/m7619;v01176/m6642;v04055/m7525 v06110/m7530 v05671/m7536 v09738/m7543"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080;v00294;v00464;v01181;v00108;v003\
    22;v00392;v01139;v00440;v01236;v00353;v01202;v00098;v00395"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080/m6466;v00294/m6479;v00464/m6473;\
    v01181/m6643;v00108/m6468;v00322/m6479;v00392/m6474;v01139/m6643;v00440/m6473;v01236/m6643;v00\
    353/m6479;v01202/m6643;v00098/m6465;v00395/m6479"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows056From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882 v02422;v01181 v02736;v0400\
      2 v06194 v05586 v09670;v00322;v00898 v02451;v01139 v02605;v03977 v06099 v05509 v09636;v0\
      1236 v02694;v04021 v06155 v05600 v09696;v00913 v02438;v04009 v06181 v05593 v09676;v00395\
      \x3bv00938 v02473"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882/m6654 v02422/m6708;v01181/m664\
    3 v02736/m6677;v04002/m7477 v06194/m7482 v05586/m7485 v09670/m7487;v00322/m6479;v00898/m6654 v\
    02451/m6708;v01139/m6643 v02605/m6677;v03977/m7477 v06099/m7482 v05509/m7485 v09636/m7488;v012\
    36/m6643 v02694/m6676;v04021/m7477 v06155/m7482 v05600/m7485 v09696/m7487;v00913/m6655 v02438/\
    m6776;v04009/m7478 v06181/m7483 v05593/m7485 v09676/m7487;v00395/m6479;v00938/m6654 v02473/m67\
    08"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991 v02495;v04054 v05670 v06111 v0\
    9737;v00392;v01139 v02605;v00935 v02471;v03990 v05530 v06080 v09650;v00978 v02482;v04041 v0563\
    5 v06124 v09690;v01202 v02660;v04060 v05656 v06117 v09718;v00372;v01215 v02749"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991/m6576 v02495/m6597;v04054/m746\
    7 v05670/m7469 v06111/m7470 v09737/m7473;v00392/m6474;v01139/m6583 v02605/m6605;v00935/m6578 v\
    02471/m6600;v03990/m7467 v05530/m7469 v06080/m7470 v09650/m7473;v00978/m6577 v02482/m6599;v040\
    41/m7468 v05635/m7469 v06124/m7471 v09690/m7473;v01202/m6583 v02660/m6605;v04060/m7467 v05656/\
    m7469 v06117/m7470 v09718/m7473;v00372/m6473;v01215/m6582 v02749/m6604"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows056From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 058 starting at column 000. -/
noncomputable def Row058From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025 v16547 v16924 v18672 v16924 v\
    18672 v24881 v27329 v16533 v25149 v18650 v28303 v18650 v28303 v27318 v37240;v01139;v03977 v060\
    99 v05509 v09636;v03990 v05530 v06080 v09650;v16023 v16531 v16914 v18639 v16914 v18639 v24871 \
    v27306 v16528 v25140 v18635 v28284 v18635 v28284 v27304 v37227;v04041 v05572 v06124 v09663;v16\
    028 v16541 v16921 v18647 v16927 v18660 v24878 v27314 v16535 v25146 v18652 v28292 v18653 v2829\
    9 v27319 v37235;v04009 v06181 v05551 v09628;v16026 v16545 v16925 v18669 v16918 v18665 v24875 v\
    27325 v16534 v25144 v18651 v28297 v18643 v28289 v27311 v37232;v01215;v04016 v06129 v05608 v097\
    05"

/-- The serialization and relabeling witnesses for row 058 from column 000. -/
noncomputable def Row058From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025/m7551 v16547/m7556 v16924/m75\
    61 v18672/m7563 v16924/m7566 v18672/m7568 v24881/m7574 v27329/m7580 v16533/m7585 v25149/m7622 \
    v18650/m7597 v28303/m7601 v18650/m7603 v28303/m7606 v27318/m7609 v37240/m7618;v01139/m6643;v03\
    977/m7525 v06099/m7530 v05509/m7536 v09636/m7543;v03990/m7139 v05530/m7154 v06080/m7534 v09650\
    /m7540;v16023/m7551 v16531/m7556 v16914/m7561 v18639/m7563 v16914/m7566 v18639/m7568 v24871/m7\
    574 v27306/m7580 v16528/m7585 v25140/m7622 v18635/m7597 v28284/m7601 v18635/m7603 v28284/m760\
    6 v27304/m7609 v37227/m7618;v04041/m7523 v05572/m7154 v06124/m7535 v09663/m7539;v16028/m7620 v\
    16541/m7557 v16921/m7560 v18647/m7563 v16927/m7566 v18660/m7568 v24878/m7573 v27314/m7580 v165\
    35/m7586 v25146/m7594 v18652/m7597 v28292/m7600 v18653/m7603 v28299/m7605 v27319/m7610 v37235/\
    m7617;v04009/m7526 v06181/m7531 v05551/m7536 v09628/m7542;v16026/m7621 v16545/m7558 v16925/m75\
    61 v18669/m7563 v16918/m7566 v18665/m7568 v24875/m7575 v27325/m7580 v16534/m7587 v25144/m7595 \
    v18651/m7597 v28297/m7601 v18643/m7603 v28289/m7606 v27311/m7610 v37232/m7619;v01215/m6642;v04\
    016/m7525 v06129/m7530 v05608/m7536 v09705/m7542"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00090;v00298;v00298;v01119;v00357;\
    v01160;v00357;v01160;v00103;v00396"

/-- The serialization and relabeling witnesses for row 059 from column 000. -/
noncomputable def Row059From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00090/m6470;v00298/m6480;v00298/m6\
    474;v01119/m6643;v00357/m6474;v01160/m6642;v00357/m6480;v01160/m6643;v00103/m6467;v00396/m6480"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows056From000
end
end
end

/- ENReplay.Batches.GluingBlock030.B0005 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows056From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 060 starting at column 000. -/
noncomputable def Row060From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886 v02430;v01119 v02564;v0397\
    1 v06074 v05495 v09617;v01160 v02584;v03996 v06086 v05523 v09643;v00918 v02443;v03984 v06093 v\
    05516 v09629;v00396;v00939 v02475"

/-- The serialization and relabeling witnesses for row 060 from column 000. -/
noncomputable def Row060From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886/m6656 v02430/m6710;v01119/m\
    6643 v02564/m6677;v03971/m7477 v06074/m7482 v05495/m7485 v09617/m7488;v01160/m6642 v02584/m667\
    6;v03996/m7477 v06086/m7482 v05523/m7485 v09643/m7488;v00918/m6753 v02443/m7474;v03984/m7478 v\
    06093/m7483 v05516/m7485 v09629/m7488;v00396/m6480;v00939/m6656 v02475/m6710"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886 v02430;v03971 v05495 v0607\
    4 v09617;v00918 v02443;v03984 v05516 v06093 v09629;v01160 v02584;v03996 v05523 v06086 v09643;v\
    00313;v01134 v02600"

/-- The serialization and relabeling witnesses for row 061 from column 000. -/
noncomputable def Row061From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886/m6578 v02430/m6600;v03971/\
    m7467 v05495/m7469 v06074/m7470 v09617/m7473;v00918/m6579 v02443/m7109;v03984/m7468 v05516/m74\
    69 v06093/m7471 v09629/m7473;v01160/m6583 v02584/m6605;v03996/m7467 v05523/m7469 v06086/m7470 \
    v09643/m7473;v00313/m6473;v01134/m6582 v02600/m6604"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows056From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 062 starting at column 000. -/
noncomputable def Row062From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16022 v16527 v16912 v18633 v169\
    12 v18633 v24869 v27302 v16527 v25138 v18633 v28281 v18633 v28281 v27302 v37225;v03984 v05502 \
    v06093 v09622;v16024 v16529 v16913 v18634 v16915 v18636 v24870 v27303 v16530 v25139 v18637 v28\
    282 v18638 v28283 v27305 v37226;v03984 v06093 v05502 v09622;v16024 v16530 v16915 v18638 v1691\
    3 v18637 v24870 v27305 v16529 v25139 v18636 v28283 v18634 v28282 v27303 v37226;v01134;v03991 v\
    06079 v05531 v09651"

/-- The serialization and relabeling witnesses for row 062 from column 000. -/
noncomputable def Row062From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16022/m7551 v16527/m7556 v16912\
    /m7561 v18633/m7563 v16912/m7566 v18633/m7568 v24869/m7574 v27302/m7580 v16527/m7585 v25138/m7\
    593 v18633/m7597 v28281/m7600 v18633/m7603 v28281/m7606 v27302/m7609 v37225/m7618;v03984/m752\
    3 v05502/m7154 v06093/m7535 v09622/m7539;v16024/m7550 v16529/m7557 v16913/m7560 v18634/m7563 v\
    16915/m7565 v18636/m7568 v24870/m7573 v27303/m7580 v16530/m7586 v25139/m7594 v18637/m7597 v282\
    82/m7600 v18638/m7603 v28283/m7605 v27305/m7610 v37226/m7617;v03984/m7526 v06093/m7531 v05502/\
    m7536 v09622/m7542;v16024/m7621 v16530/m7558 v16915/m7561 v18638/m7563 v16913/m7566 v18637/m75\
    68 v24870/m7575 v27305/m7580 v16529/m7587 v25139/m7595 v18636/m7597 v28283/m7601 v18634/m7603 \
    v28282/m7606 v27303/m7610 v37226/m7619;v01134/m6642;v03991/m7525 v06079/m7530 v05531/m7536 v09\
    651/m7543"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963 v02454;v04034 v05558 v06\
    174 v09635;v01271 v02674;v04048 v05565 v06149 v09656;v00337;v01197 v02655"

/-- The serialization and relabeling witnesses for row 063 from column 000. -/
noncomputable def Row063From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963/m6576 v02454/m6666;v0403\
    4/m7467 v05558/m7469 v06174/m7470 v09635/m7472;v01271/m6582 v02674/m6604;v04048/m7467 v05565/m\
    7469 v06149/m7470 v09656/m7472;v00337/m6473;v01197/m6582 v02655/m6604"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows064From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 064 starting at column 000. -/
noncomputable def Row064From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030 v16539 v16919 v18644 v1\
    6919 v18644 v24874 v27310 v16544 v25143 v18664 v28288 v18664 v28288 v27324 v37231;v04048 v0614\
    9 v05565 v09656;v16031 v16540 v16930 v18659 v16920 v18645 v24877 v27313 v16540 v25145 v18659 v\
    28298 v18645 v28290 v27313 v37234;v01197;v04061 v06116 v05657 v09719"

/-- The serialization and relabeling witnesses for row 064 from column 000. -/
noncomputable def Row064From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030/m7548 v16539/m7556 v169\
    19/m7560 v18644/m7563 v16919/m7565 v18644/m7568 v24874/m7572 v27310/m7580 v16544/m7585 v25143/\
    m7593 v18664/m7597 v28288/m7600 v18664/m7603 v28288/m7605 v27324/m7609 v37231/m7616;v04048/m75\
    26 v06149/m7531 v05565/m7536 v09656/m7542;v16031/m7621 v16540/m7558 v16930/m7561 v18659/m7563 \
    v16920/m7566 v18645/m7568 v24877/m7575 v27313/m7623 v16540/m7587 v25145/m7624 v18659/m7597 v28\
    298/m7600 v18645/m7603 v28290/m7606 v27313/m7610 v37234/m7619;v01197/m6642;v04061/m7525 v06116\
    /m7530 v05657/m7536 v09719/m7543"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963 v02454;v04034 v06174 v\
    05558 v09635;v00444;v00983 v02490"

/-- The serialization and relabeling witnesses for row 065 from column 000. -/
noncomputable def Row065From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963/m6654 v02454/m6777;v04\
    034/m7477 v06174/m7482 v05558/m7485 v09635/m7487;v00444/m6479;v00983/m6654 v02490/m6777"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows064From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 066 starting at column 000. -/
noncomputable def Row066From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030 v16544 v16919 v18664 \
    v16919 v18664 v24874 v27324 v16539 v25143 v18644 v28288 v18644 v28288 v27310 v37231;v01231;v04\
    042 v06123 v05636 v09691"

/-- The serialization and relabeling witnesses for row 066 from column 000. -/
noncomputable def Row066From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030/m7551 v16544/m7556 v1\
    6919/m7561 v18664/m7563 v16919/m7566 v18664/m7568 v24874/m7574 v27324/m7580 v16539/m7585 v2514\
    3/m7622 v18644/m7597 v28288/m7601 v18644/m7603 v28288/m7606 v27310/m7609 v37231/m7618;v01231/m\
    6642;v04042/m7525 v06123/m7530 v05636/m7536 v09691/m7543"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00073;v00469"

/-- The serialization and relabeling witnesses for row 067 from column 000. -/
noncomputable def Row067From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00073/m6465;v00469/m6479"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block030.Rows064From000

open EN.Certificate.ReplayGluingRows.Block030



/-- The pattern keys and flag relabelings for row 068 starting at column 000. -/
noncomputable def Row068From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00996 v02504"

/-- The serialization and relabeling witnesses for row 068 from column 000. -/
noncomputable def Row068From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00996/m6654 v02504/m6708"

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

end EN.Certificate.ReplayGluingRows.Block030.Rows064From000
end
end
end
