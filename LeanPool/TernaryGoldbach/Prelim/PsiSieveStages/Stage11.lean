/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1320
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1325
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1330
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1335
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1340
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1345
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1350
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1355
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1360
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1365
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1370
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1375
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1380
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1385
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1390
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1395
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1400
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1405
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1410
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1415
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1420
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1425
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1430
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1435
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage10

/-! Sieve estimates for checkpoints 1320 through 1439. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg1320 : (∀ t : ℝ, 1000000 ≤ t → t < 388020090 → RtT 2 1 1 10 t) ∧ InvT 388020090
  388004057091435691 388005775840041375 ∧
    ((19776567638 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((388020090 : ℕ) : ℝ) ∧ Real.log
      ((388020090 : ℕ) : ℝ) ≤ ((19776567707 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1319
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1320 387613768 387597521393569405 387599239278295179 19775519921 19775519994 388020090
      388004057091435691 388005775840041375 19776567638 19776567707 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1320)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 387613768 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1321 : (∀ t : ℝ, 1000000 ≤ t → t < 388436752 → RtT 2 1 1 10 t) ∧ InvT 388436752
  388419632907952158 388421352524988046 ∧
    ((19777640878 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((388436752 : ℕ) : ℝ) ∧ Real.log
      ((388436752 : ℕ) : ℝ) ≤ ((19777640948 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1320
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1321 388020090 388004057091435691 388005775840041375 19776567638 19776567707 388436752
      388419632907952158 388421352524988046 19777640878 19777640948 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1321)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 388020090 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1322 : (∀ t : ℝ, 1000000 ≤ t → t < 388839706 → RtT 2 1 1 10 t) ∧ InvT 388839706
  388821465275631563 388823185775921563 ∧
    ((19778677714 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((388839706 : ℕ) : ℝ) ∧ Real.log
      ((388839706 : ℕ) : ℝ) ≤ ((19778677783 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1321
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1322 388436752 388419632907952158 388421352524988046 19777640878 19777640948 388839706
      388821465275631563 388823185775921563 19778677714 19778677783 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1322)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 388436752 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1323 : (∀ t : ℝ, 1000000 ≤ t → t < 389255566 → RtT 2 1 1 10 t) ∧ InvT 389255566
  389239735813573392 389241457258721193 ∧
    ((19779746633 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((389255566 : ℕ) : ℝ) ∧ Real.log
      ((389255566 : ℕ) : ℝ) ≤ ((19779746704 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1322
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1323 388839706 388821465275631563 388823185775921563 19778677714 19778677783 389255566
      389239735813573392 389241457258721193 19779746633 19779746704 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1323)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 388839706 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1324 : (∀ t : ℝ, 1000000 ≤ t → t < 389670240 → RtT 2 1 1 10 t) ∧ InvT 389670240
  389653954207526001 389655676545436593 ∧
    ((19780811366 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((389670240 : ℕ) : ℝ) ∧ Real.log
      ((389670240 : ℕ) : ℝ) ≤ ((19780811438 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1323
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1324 389255566 389239735813573392 389241457258721193 19779746633 19779746704 389670240
      389653954207526001 389655676545436593 19780811366 19780811438 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1324)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 389255566 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1325 : (∀ t : ℝ, 1000000 ≤ t → t < 390075900 → RtT 2 1 1 10 t) ∧ InvT 390075900
  390057611586039665 390059334811057722 ∧
    ((19781851860 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((390075900 : ℕ) : ℝ) ∧ Real.log
      ((390075900 : ℕ) : ℝ) ≤ ((19781851929 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1324
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1325 389670240 389653954207526001 389655676545436593 19780811366 19780811438 390075900
      390057611586039665 390059334811057722 19781851860 19781851929 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1325)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 389670240 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1326 : (∀ t : ℝ, 1000000 ≤ t → t < 390482016 → RtT 2 1 1 10 t) ∧ InvT 390482016
  390461428659793853 390463152897696607 ∧
    ((19782892434 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((390482016 : ℕ) : ℝ) ∧ Real.log
      ((390482016 : ℕ) : ℝ) ≤ ((19782892510 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1325
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1326 390075900 390057611586039665 390059334811057722 19781851860 19781851929 390482016
      390461428659793853 390463152897696607 19782892434 19782892510 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1326)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 390075900 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1327 : (∀ t : ℝ, 1000000 ≤ t → t < 390888505 → RtT 2 1 1 10 t) ∧ InvT 390888505
  390868036613525673 390869761870831959 ∧
    ((19783932886 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((390888505 : ℕ) : ℝ) ∧ Real.log
      ((390888505 : ℕ) : ℝ) ≤ ((19783932962 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1326
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1327 390482016 390461428659793853 390463152897696607 19782892434 19782892510 390888505
      390868036613525673 390869761870831959 19783932886 19783932962 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1327)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 390482016 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1328 : (∀ t : ℝ, 1000000 ≤ t → t < 391302989 → RtT 2 1 1 10 t) ∧ InvT 391302989
  391282698683336044 391284424951536622 ∧
    ((19784992689 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((391302989 : ℕ) : ℝ) ∧ Real.log
      ((391302989 : ℕ) : ℝ) ≤ ((19784992764 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1327
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1328 390888505 390868036613525673 390869761870831959 19783932886 19783932962 391302989
      391282698683336044 391284424951536622 19784992689 19784992764 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1328)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 390888505 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1329 : (∀ t : ℝ, 1000000 ≤ t → t < 391706178 → RtT 2 1 1 10 t) ∧ InvT 391706178
  391685531083258557 391687258350747488 ∧
    ((19786022536 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((391706178 : ℕ) : ℝ) ∧ Real.log
      ((391706178 : ℕ) : ℝ) ≤ ((19786022607 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1328
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1329 391302989 391282698683336044 391284424951536622 19784992689 19784992764 391706178
      391685531083258557 391687258350747488 19786022536 19786022607 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1329)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 391302989 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1330 : (∀ t : ℝ, 1000000 ≤ t → t < 392110026 → RtT 2 1 1 10 t) ∧ InvT 392110026
  392091115055993198 392092843330365914 ∧
    ((19787053001 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((392110026 : ℕ) : ℝ) ∧ Real.log
      ((392110026 : ℕ) : ℝ) ≤ ((19787053073 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1329
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1330 391706178 391685531083258557 391687258350747488 19786022536 19786022607 392110026
      392091115055993198 392092843330365914 19787053001 19787053073 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1330)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 391706178 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1331 : (∀ t : ℝ, 1000000 ≤ t → t < 392526828 → RtT 2 1 1 10 t) ∧ InvT 392526828
  392510195804123849 392511925018555563 ∧
    ((19788115409 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((392526828 : ℕ) : ℝ) ∧ Real.log
      ((392526828 : ℕ) : ℝ) ≤ ((19788115479 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1330
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1331 392110026 392091115055993198 392092843330365914 19787053001 19787053073 392526828
      392510195804123849 392511925018555563 19788115409 19788115479 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1331)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 392110026 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1332 : (∀ t : ℝ, 1000000 ≤ t → t < 392938320 → RtT 2 1 1 10 t) ∧ InvT 392938320
  392920849187383521 392922579308975962 ∧
    ((19789163176 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((392938320 : ℕ) : ℝ) ∧ Real.log
      ((392938320 : ℕ) : ℝ) ≤ ((19789163245 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1331
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1332 392526828 392510195804123849 392511925018555563 19788115409 19788115479 392938320
      392920849187383521 392922579308975962 19789163176 19789163245 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1332)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 392526828 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1333 : (∀ t : ℝ, 1000000 ≤ t → t < 393347995 → RtT 2 1 1 10 t) ∧ InvT 393347995
  393327744408584375 393329475506437671 ∧
    ((19790205223 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((393347995 : ℕ) : ℝ) ∧ Real.log
      ((393347995 : ℕ) : ℝ) ≤ ((19790205298 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1332
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1333 392938320 392920849187383521 392922579308975962 19789163176 19789163245 393347995
      393327744408584375 393329475506437671 19790205223 19790205298 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1333)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 392938320 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1334 : (∀ t : ℝ, 1000000 ≤ t → t < 393754654 → RtT 2 1 1 10 t) ∧ InvT 393754654
  393733334936850821 393735067044085627 ∧
    ((19791238531 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((393754654 : ℕ) : ℝ) ∧ Real.log
      ((393754654 : ℕ) : ℝ) ≤ ((19791238605 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1333
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1334 393347995 393327744408584375 393329475506437671 19790205223 19790205298 393754654
      393733334936850821 393735067044085627 19791238531 19791238605 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1334)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 393347995 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1335 : (∀ t : ℝ, 1000000 ≤ t → t < 394172122 → RtT 2 1 1 10 t) ∧ InvT 394172122
  394152801181369283 394154534310782346 ∧
    ((19792298193 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((394172122 : ℕ) : ℝ) ∧ Real.log
      ((394172122 : ℕ) : ℝ) ≤ ((19792298265 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1334
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1335 393754654 393733334936850821 393735067044085627 19791238531 19791238605 394172122
      394152801181369283 394154534310782346 19792298193 19792298265 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1335)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 393754654 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1336 : (∀ t : ℝ, 1000000 ≤ t → t < 394576962 → RtT 2 1 1 10 t) ∧ InvT 394576962
  394556257331856471 394557991458581326 ∧
    ((19793324730 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((394576962 : ℕ) : ℝ) ∧ Real.log
      ((394576962 : ℕ) : ℝ) ≤ ((19793324802 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1335
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1336 394172122 394152801181369283 394154534310782346 19792298193 19792298265 394576962
      394556257331856471 394557991458581326 19793324730 19793324802 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1336)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 394172122 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1337 : (∀ t : ℝ, 1000000 ≤ t → t < 394987692 → RtT 2 1 1 10 t) ∧ InvT 394987692
  394968641832517945 394970376945771713 ∧
    ((19794365128 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((394987692 : ℕ) : ℝ) ∧ Real.log
      ((394987692 : ℕ) : ℝ) ≤ ((19794365200 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1336
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1337 394576962 394556257331856471 394557991458581326 19793324730 19793324802 394987692
      394968641832517945 394970376945771713 19794365128 19794365200 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1337)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 394576962 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1338 : (∀ t : ℝ, 1000000 ≤ t → t < 395394990 → RtT 2 1 1 10 t) ∧ InvT 395394990
  395377128497029325 395378864580000857 ∧
    ((19795395762 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((395394990 : ℕ) : ℝ) ∧ Real.log
      ((395394990 : ℕ) : ℝ) ≤ ((19795395835 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1337
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1338 394987692 394968641832517945 394970376945771713 19794365128 19794365200 395394990
      395377128497029325 395378864580000857 19795395762 19795395835 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1338)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 394987692 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1339 : (∀ t : ℝ, 1000000 ≤ t → t < 395810286 → RtT 2 1 1 10 t) ∧ InvT 395810286
  395791456633936064 395793193717417331 ∧
    ((19796445544 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((395810286 : ℕ) : ℝ) ∧ Real.log
      ((395810286 : ℕ) : ℝ) ≤ ((19796445616 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1338
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1339 395394990 395377128497029325 395378864580000857 19795395762 19795395835 395810286
      395791456633936064 395793193717417331 19796445544 19796445616 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1339)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 395394990 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1340 : (∀ t : ℝ, 1000000 ≤ t → t < 396214989 → RtT 2 1 1 10 t) ∧ InvT 396214989
  396192225688287366 396193963758852403 ∧
    ((19797467487 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((396214989 : ℕ) : ℝ) ∧ Real.log
      ((396214989 : ℕ) : ℝ) ≤ ((19797467560 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1339
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1340 395810286 395791456633936064 395793193717417331 19796445544 19796445616 396214989
      396192225688287366 396193963758852403 19797467487 19797467560 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1340)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 395810286 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1341 : (∀ t : ℝ, 1000000 ≤ t → t < 396632449 → RtT 2 1 1 10 t) ∧ InvT 396632449
  396610754829151106 396612493828332801 ∧
    ((19798520551 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((396632449 : ℕ) : ℝ) ∧ Real.log
      ((396632449 : ℕ) : ℝ) ≤ ((19798520624 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1340
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1341 396214989 396192225688287366 396193963758852403 19797467487 19797467560 396632449
      396610754829151106 396612493828332801 19798520551 19798520624 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1341)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 396214989 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1342 : (∀ t : ℝ, 1000000 ≤ t → t < 397040230 → RtT 2 1 1 10 t) ∧ InvT 397040230
  397017446330720415 397019186248700512 ∧
    ((19799548134 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((397040230 : ℕ) : ℝ) ∧ Real.log
      ((397040230 : ℕ) : ℝ) ≤ ((19799548202 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1341
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1342 396632449 396610754829151106 396612493828332801 19798520551 19798520624 397040230
      397017446330720415 397019186248700512 19799548134 19799548202 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1342)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 396632449 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1343 : (∀ t : ℝ, 1000000 ≤ t → t < 397446348 → RtT 2 1 1 10 t) ∧ InvT 397446348
  397425445912922613 397427186747778766 ∧
    ((19800570474 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((397446348 : ℕ) : ℝ) ∧ Real.log
      ((397446348 : ℕ) : ℝ) ≤ ((19800570542 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1342
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1343 397040230 397017446330720415 397019186248700512 19799548134 19799548202 397446348
      397425445912922613 397427186747778766 19800570474 19800570542 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1343)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 397040230 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1344 : (∀ t : ℝ, 1000000 ≤ t → t < 397854824 → RtT 2 1 1 10 t) ∧ InvT 397854824
  397834357713754359 397836099472687070 ∧
    ((19801597698 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((397854824 : ℕ) : ℝ) ∧ Real.log
      ((397854824 : ℕ) : ℝ) ≤ ((19801597768 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1343
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1344 397446348 397425445912922613 397427186747778766 19800570474 19800570542 397854824
      397834357713754359 397836099472687070 19801597698 19801597768 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1344)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 397446348 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1345 : (∀ t : ℝ, 1000000 ≤ t → t < 398263419 → RtT 2 1 1 10 t) ∧ InvT 398263419
  398243607452112727 398245350222177625 ∧
    ((19802624166 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((398263419 : ℕ) : ℝ) ∧ Real.log
      ((398263419 : ℕ) : ℝ) ≤ ((19802624237 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1344
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1345 397854824 397834357713754359 397836099472687070 19801597698 19801597768 398263419
      398243607452112727 398245350222177625 19802624166 19802624237 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1345)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 397854824 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1346 : (∀ t : ℝ, 1000000 ≤ t → t < 398675027 → RtT 2 1 1 10 t) ∧ InvT 398675027
  398653987417106337 398655731207891143 ∧
    ((19803657138 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((398675027 : ℕ) : ℝ) ∧ Real.log
      ((398675027 : ℕ) : ℝ) ≤ ((19803657212 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1345
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1346 398263419 398243607452112727 398245350222177625 19802624166 19802624237 398675027
      398653987417106337 398655731207891143 19803657138 19803657212 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1346)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 398263419 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1347 : (∀ t : ℝ, 1000000 ≤ t → t < 399075941 → RtT 2 1 1 10 t) ∧ InvT 399075941
  399053238871220635 399054983544424017 ∧
    ((19804662252 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((399075941 : ℕ) : ℝ) ∧ Real.log
      ((399075941 : ℕ) : ℝ) ≤ ((19804662321 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1346
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1347 398675027 398653987417106337 398655731207891143 19803657138 19803657212 399075941
      399053238871220635 399054983544424017 19804662252 19804662321 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1347)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 398675027 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1348 : (∀ t : ℝ, 1000000 ≤ t → t < 399485670 → RtT 2 1 1 10 t) ∧ InvT 399485670
  399462452961041476 399464198518598345 ∧
    ((19805688419 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((399485670 : ℕ) : ℝ) ∧ Real.log
      ((399485670 : ℕ) : ℝ) ≤ ((19805688489 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1347
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1348 399075941 399053238871220635 399054983544424017 19804662252 19804662321 399485670
      399462452961041476 399464198518598345 19805688419 19805688489 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1348)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 399075941 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1349 : (∀ t : ℝ, 1000000 ≤ t → t < 399892680 → RtT 2 1 1 10 t) ∧ InvT 399892680
  399873431070820768 399875177591725549 ∧
    ((19806706733 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((399892680 : ℕ) : ℝ) ∧ Real.log
      ((399892680 : ℕ) : ℝ) ≤ ((19806706804 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1348
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1349 399485670 399462452961041476 399464198518598345 19805688419 19805688489 399892680
      399873431070820768 399875177591725549 19806706733 19806706804 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1349)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 399485670 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1350 : (∀ t : ℝ, 1000000 ≤ t → t < 400300708 → RtT 2 1 1 10 t) ∧ InvT 400300708
  400281558271965044 400283305794454374 ∧
    ((19807726557 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((400300708 : ℕ) : ℝ) ∧ Real.log
      ((400300708 : ℕ) : ℝ) ≤ ((19807726628 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1349
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1350 399892680 399873431070820768 399875177591725549 19806706733 19806706804 400300708
      400281558271965044 400283305794454374 19807726557 19807726628 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1350)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 399892680 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1351 : (∀ t : ℝ, 1000000 ≤ t → t < 400708605 → RtT 2 1 1 10 t) ∧ InvT 400708605
  400688656649210300 400690405169381582 ∧
    ((19808745014 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((400708605 : ℕ) : ℝ) ∧ Real.log
      ((400708605 : ℕ) : ℝ) ≤ ((19808745086 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1350
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1351 400300708 400281558271965044 400283305794454374 19807726557 19807726628 400708605
      400688656649210300 400690405169381582 19808745014 19808745086 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1351)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 400300708 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1352 : (∀ t : ℝ, 1000000 ≤ t → t < 401120815 → RtT 2 1 1 10 t) ∧ InvT 401120815
  401099024709495493 401100774245282982 ∧
    ((19809773186 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((401120815 : ℕ) : ℝ) ∧ Real.log
      ((401120815 : ℕ) : ℝ) ≤ ((19809773262 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1351
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1352 400708605 400688656649210300 400690405169381582 19808745014 19808745086 401120815
      401099024709495493 401100774245282982 19809773186 19809773262 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1352)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 400708605 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1353 : (∀ t : ℝ, 1000000 ≤ t → t < 401523636 → RtT 2 1 1 10 t) ∧ InvT 401523636
  401500994630489576 401502745017356493 ∧
    ((19810776924 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((401523636 : ℕ) : ℝ) ∧ Real.log
      ((401523636 : ℕ) : ℝ) ≤ ((19810776993 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1352
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1353 401120815 401099024709495493 401100774245282982 19809773186 19809773262 401523636
      401500994630489576 401502745017356493 19810776924 19810776993 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1353)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 401120815 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1354 : (∀ t : ℝ, 1000000 ≤ t → t < 401927943 → RtT 2 1 1 10 t) ∧ InvT 401927943
  401906689543565072 401908440868792116 ∧
    ((19811783351 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((401927943 : ℕ) : ℝ) ∧ Real.log
      ((401927943 : ℕ) : ℝ) ≤ ((19811783423 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1353
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1354 401523636 401500994630489576 401502745017356493 19810776924 19810776993 401927943
      401906689543565072 401908440868792116 19811783351 19811783423 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1354)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 401523636 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1355 : (∀ t : ℝ, 1000000 ≤ t → t < 402330013 → RtT 2 1 1 10 t) ∧ InvT 402330013
  402308442520056941 402310194811794713 ∧
    ((19812783203 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((402330013 : ℕ) : ℝ) ∧ Real.log
      ((402330013 : ℕ) : ℝ) ≤ ((19812783272 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1354
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1355 401927943 401906689543565072 401908440868792116 19811783351 19811783423 402330013
      402308442520056941 402310194811794713 19812783203 19812783272 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1355)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 401927943 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1356 : (∀ t : ℝ, 1000000 ≤ t → t < 402745576 → RtT 2 1 1 10 t) ∧ InvT 402745576
  402723352299327307 402725105574573935 ∧
    ((19813815557 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((402745576 : ℕ) : ℝ) ∧ Real.log
      ((402745576 : ℕ) : ℝ) ≤ ((19813815630 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1355
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1356 402330013 402308442520056941 402310194811794713 19812783203 19812783272 402745576
      402723352299327307 402725105574573935 19813815557 19813815630 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1356)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 402330013 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1357 : (∀ t : ℝ, 1000000 ≤ t → t < 403146696 → RtT 2 1 1 10 t) ∧ InvT 403146696
  403125641855494030 403127396051160601 ∧
    ((19814811030 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((403146696 : ℕ) : ℝ) ∧ Real.log
      ((403146696 : ℕ) : ℝ) ≤ ((19814811099 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1356
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1357 402745576 402723352299327307 402725105574573935 19813815557 19813815630 403146696
      403125641855494030 403127396051160601 19814811030 19814811099 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1357)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 402745576 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1358 : (∀ t : ℝ, 1000000 ≤ t → t < 403551850 → RtT 2 1 1 10 t) ∧ InvT 403551850
  403532291244253555 403534046423228225 ∧
    ((19815815506 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((403551850 : ℕ) : ℝ) ∧ Real.log
      ((403551850 : ℕ) : ℝ) ≤ ((19815815572 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1357
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1358 403146696 403125641855494030 403127396051160601 19814811030 19814811099 403551850
      403532291244253555 403534046423228225 19815815506 19815815572 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1358)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 403146696 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1359 : (∀ t : ℝ, 1000000 ≤ t → t < 403962789 → RtT 2 1 1 10 t) ∧ InvT 403962789
  403942389608280014 403944145791406856 ∧
    ((19816833290 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((403962789 : ℕ) : ℝ) ∧ Real.log
      ((403962789 : ℕ) : ℝ) ≤ ((19816833360 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1358
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1359 403551850 403532291244253555 403534046423228225 19815815506 19815815572 403962789
      403942389608280014 403944145791406856 19816833290 19816833360 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1359)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 403551850 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1360 : (∀ t : ℝ, 1000000 ≤ t → t < 404377327 → RtT 2 1 1 10 t) ∧ InvT 404377327
  404357602143939460 404359359351483805 ∧
    ((19817858942 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((404377327 : ℕ) : ℝ) ∧ Real.log
      ((404377327 : ℕ) : ℝ) ≤ ((19817859017 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1359
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1360 403962789 403942389608280014 403944145791406856 19816833290 19816833360 404377327
      404357602143939460 404359359351483805 19817858942 19817859017 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1360)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 403962789 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1361 : (∀ t : ℝ, 1000000 ≤ t → t < 404780154 → RtT 2 1 1 10 t) ∧ InvT 404780154
  404758804506409351 404760562675068858 ∧
    ((19818854611 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((404780154 : ℕ) : ℝ) ∧ Real.log
      ((404780154 : ℕ) : ℝ) ≤ ((19818854682 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1360
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1361 404377327 404357602143939460 404359359351483805 19817858942 19817859017 404780154
      404758804506409351 404760562675068858 19818854611 19818854682 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1361)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 404377327 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1362 : (∀ t : ℝ, 1000000 ≤ t → t < 405186430 → RtT 2 1 1 10 t) ∧ InvT 405186430
  405165774671891923 405167533822482547 ∧
    ((19819857806 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((405186430 : ℕ) : ℝ) ∧ Real.log
      ((405186430 : ℕ) : ℝ) ≤ ((19819857877 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1361
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1362 404780154 404758804506409351 404760562675068858 19818854611 19818854682 405186430
      405165774671891923 405167533822482547 19819857806 19819857877 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1362)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 404780154 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1363 : (∀ t : ℝ, 1000000 ≤ t → t < 405603311 → RtT 2 1 1 10 t) ∧ InvT 405603311
  405582973160379793 405584733342654911 ∧
    ((19820886139 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((405603311 : ℕ) : ℝ) ∧ Real.log
      ((405603311 : ℕ) : ℝ) ≤ ((19820886209 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1362
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1363 405186430 405165774671891923 405167533822482547 19819857806 19819857877 405603311
      405582973160379793 405584733342654911 19820886139 19820886209 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1363)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 405186430 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1364 : (∀ t : ℝ, 1000000 ≤ t → t < 406010206 → RtT 2 1 1 10 t) ∧ InvT 406010206
  405991868080178638 405993629249941933 ∧
    ((19821888819 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((406010206 : ℕ) : ℝ) ∧ Real.log
      ((406010206 : ℕ) : ℝ) ≤ ((19821888891 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1363
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1364 405603311 405582973160379793 405584733342654911 19820886139 19820886209 406010206
      405991868080178638 405993629249941933 19821888819 19821888891 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1364)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 405603311 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1365 : (∀ t : ℝ, 1000000 ≤ t → t < 406411798 → RtT 2 1 1 10 t) ∧ InvT 406411798
  406393944842293712 406395706924612144 ∧
    ((19822877452 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((406411798 : ℕ) : ℝ) ∧ Real.log
      ((406411798 : ℕ) : ℝ) ≤ ((19822877521 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1364
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1365 406010206 405991868080178638 405993629249941933 19821888819 19821888891 406411798
      406393944842293712 406395706924612144 19822877452 19822877521 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1365)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 406010206 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1366 : (∀ t : ℝ, 1000000 ≤ t → t < 406817369 → RtT 2 1 1 10 t) ∧ InvT 406817369
  406796656288463739 406798419337477279 ∧
    ((19823874880 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((406817369 : ℕ) : ℝ) ∧ Real.log
      ((406817369 : ℕ) : ℝ) ≤ ((19823874953 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1365
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1366 406411798 406393944842293712 406395706924612144 19822877452 19822877521 406817369
      406796656288463739 406798419337477279 19823874880 19823874953 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1366)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 406411798 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1367 : (∀ t : ℝ, 1000000 ≤ t → t < 407234556 → RtT 2 1 1 10 t) ∧ InvT 407234556
  407217170711445193 407218934750643203 ∧
    ((19824899846 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((407234556 : ℕ) : ℝ) ∧ Real.log
      ((407234556 : ℕ) : ℝ) ≤ ((19824899919 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1366
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1367 406817369 406796656288463739 406798419337477279 19823874880 19823874953 407234556
      407217170711445193 407218934750643203 19824899846 19824899919 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1367)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 406817369 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1368 : (∀ t : ℝ, 1000000 ≤ t → t < 407640996 → RtT 2 1 1 10 t) ∧ InvT 407640996
  407621410140914409 407623175150657970 ∧
    ((19825897399 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((407640996 : ℕ) : ℝ) ∧ Real.log
      ((407640996 : ℕ) : ℝ) ≤ ((19825897470 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1367
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1368 407234556 407217170711445193 407218934750643203 19824899846 19824899919 407640996
      407621410140914409 407623175150657970 19825897399 19825897470 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1368)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 407234556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1369 : (∀ t : ℝ, 1000000 ≤ t → t < 408060070 → RtT 2 1 1 10 t) ∧ InvT 408060070
  408041114951996069 408042880998409771 ∧
    ((19826924916 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((408060070 : ℕ) : ℝ) ∧ Real.log
      ((408060070 : ℕ) : ℝ) ≤ ((19826924989 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1368
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1369 407640996 407621410140914409 407623175150657970 19825897399 19825897470 408060070
      408041114951996069 408042880998409771 19826924916 19826924989 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1369)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 407640996 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1370 : (∀ t : ℝ, 1000000 ≤ t → t < 408464243 → RtT 2 1 1 10 t) ∧ InvT 408464243
  408443174942580970 408444941946033209 ∧
    ((19827914900 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((408464243 : ℕ) : ℝ) ∧ Real.log
      ((408464243 : ℕ) : ℝ) ≤ ((19827914970 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1369
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1370 408060070 408041114951996069 408042880998409771 19826924916 19826924989 408464243
      408443174942580970 408444941946033209 19827914900 19827914970 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1370)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 408060070 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1371 : (∀ t : ℝ, 1000000 ≤ t → t < 408869514 → RtT 2 1 1 10 t) ∧ InvT 408869514
  408847693920276652 408849461844793655 ∧
    ((19828906592 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((408869514 : ℕ) : ℝ) ∧ Real.log
      ((408869514 : ℕ) : ℝ) ≤ ((19828906662 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1370
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1371 408464243 408443174942580970 408444941946033209 19827914900 19827914970 408869514
      408847693920276652 408849461844793655 19828906592 19828906662 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1371)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 408464243 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1372 : (∀ t : ℝ, 1000000 ≤ t → t < 409282124 → RtT 2 1 1 10 t) ∧ InvT 409282124
  409259589943690024 409261358822684895 ∧
    ((19829915231 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((409282124 : ℕ) : ℝ) ∧ Real.log
      ((409282124 : ℕ) : ℝ) ≤ ((19829915300 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1371
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1372 408869514 408847693920276652 408849461844793655 19828906592 19828906662 409282124
      409259589943690024 409261358822684895 19829915231 19829915300 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1372)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 408869514 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1373 : (∀ t : ℝ, 1000000 ≤ t → t < 409698641 → RtT 2 1 1 10 t) ∧ InvT 409698641
  409675334346832964 409677104115533680 ∧
    ((19830932392 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((409698641 : ℕ) : ℝ) ∧ Real.log
      ((409698641 : ℕ) : ℝ) ≤ ((19830932460 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1372
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1373 409282124 409259589943690024 409261358822684895 19829915231 19829915300 409698641
      409675334346832964 409677104115533680 19830932392 19830932460 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1373)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 409282124 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1374 : (∀ t : ℝ, 1000000 ≤ t → t < 410103241 → RtT 2 1 1 10 t) ∧ InvT 410103241
  410081659954842472 410083430644131145 ∧
    ((19831919459 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((410103241 : ℕ) : ℝ) ∧ Real.log
      ((410103241 : ℕ) : ℝ) ≤ ((19831919529 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1373
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1374 409698641 409675334346832964 409677104115533680 19830932392 19830932460 410103241
      410081659954842472 410083430644131145 19831919459 19831919529 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1374)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 409698641 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1375 : (∀ t : ℝ, 1000000 ≤ t → t < 410507682 → RtT 2 1 1 10 t) ∧ InvT 410507682
  410484911997475777 410486683559911604 ∧
    ((19832905166 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((410507682 : ℕ) : ℝ) ∧ Real.log
      ((410507682 : ℕ) : ℝ) ≤ ((19832905233 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1374
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1375 410103241 410081659954842472 410083430644131145 19831919459 19831919529 410507682
      410484911997475777 410486683559911604 19832905166 19832905233 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1375)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 410103241 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1376 : (∀ t : ℝ, 1000000 ≤ t → t < 410924481 → RtT 2 1 1 10 t) ∧ InvT 410924481
  410904110511308253 410905883050835584 ∧
    ((19833919977 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((410924481 : ℕ) : ℝ) ∧ Real.log
      ((410924481 : ℕ) : ℝ) ≤ ((19833920044 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1375
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1376 410507682 410484911997475777 410486683559911604 19832905166 19832905233 410924481
      410904110511308253 410905883050835584 19833919977 19833920044 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1376)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 410507682 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1377 : (∀ t : ℝ, 1000000 ≤ t → t < 411344112 → RtT 2 1 1 10 t) ∧ InvT 411344112
  411324123912384074 411325897482084826 ∧
    ((19834940641 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((411344112 : ℕ) : ℝ) ∧ Real.log
      ((411344112 : ℕ) : ℝ) ≤ ((19834940716 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1376
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1377 410924481 410904110511308253 410905883050835584 19833919977 19833920044 411344112
      411324123912384074 411325897482084826 19834940641 19834940716 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1377)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 410924481 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1378 : (∀ t : ℝ, 1000000 ≤ t → t < 411760522 → RtT 2 1 1 10 t) ∧ InvT 411760522
  411739933892922799 411741708473884284 ∧
    ((19835952444 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((411760522 : ℕ) : ℝ) ∧ Real.log
      ((411760522 : ℕ) : ℝ) ≤ ((19835952516 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1377
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1378 411344112 411324123912384074 411325897482084826 19834940641 19834940716 411760522
      411739933892922799 411741708473884284 19835952444 19835952516 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1378)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 411344112 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1379 : (∀ t : ℝ, 1000000 ≤ t → t < 412165898 → RtT 2 1 1 10 t) ∧ InvT 412165898
  412145013475767874 412146789014648235 ∧
    ((19836936456 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((412165898 : ℕ) : ℝ) ∧ Real.log
      ((412165898 : ℕ) : ℝ) ≤ ((19836936524 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1378
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1379 411760522 411739933892922799 411741708473884284 19835952444 19835952516 412165898
      412145013475767874 412146789014648235 19836936456 19836936524 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1379)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 411760522 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1380 : (∀ t : ℝ, 1000000 ≤ t → t < 412568934 → RtT 2 1 1 10 t) ∧ InvT 412568934
  412545689353742742 412547465791949421 ∧
    ((19837913827 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((412568934 : ℕ) : ℝ) ∧ Real.log
      ((412568934 : ℕ) : ℝ) ≤ ((19837913896 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1379
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1380 412165898 412145013475767874 412146789014648235 19836936456 19836936524 412568934
      412545689353742742 412547465791949421 19837913827 19837913896 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1380)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 412165898 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1381 : (∀ t : ℝ, 1000000 ≤ t → t < 412984528 → RtT 2 1 1 10 t) ∧ InvT 412984528
  412962474197627237 412964251556527613 ∧
    ((19838920653 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((412984528 : ℕ) : ℝ) ∧ Real.log
      ((412984528 : ℕ) : ℝ) ≤ ((19838920722 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1380
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1381 412568934 412545689353742742 412547465791949421 19837913827 19837913896 412984528
      412962474197627237 412964251556527613 19838920653 19838920722 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1381)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 412568934 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1382 : (∀ t : ℝ, 1000000 ≤ t → t < 413396909 → RtT 2 1 1 10 t) ∧ InvT 413396909
  413374756697475329 413376535000717406 ∧
    ((19839918694 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((413396909 : ℕ) : ℝ) ∧ Real.log
      ((413396909 : ℕ) : ℝ) ≤ ((19839918763 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1381
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1382 412984528 412962474197627237 412964251556527613 19838920653 19838920722 413396909
      413374756697475329 413376535000717406 19839918694 19839918763 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1382)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 412984528 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1383 : (∀ t : ℝ, 1000000 ≤ t → t < 413809926 → RtT 2 1 1 10 t) ∧ InvT 413809926
  413790095574465485 413791874829988562 ∧
    ((19840917275 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((413809926 : ℕ) : ℝ) ∧ Real.log
      ((413809926 : ℕ) : ℝ) ≤ ((19840917346 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1382
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1383 413396909 413374756697475329 413376535000717406 19839918694 19839918763 413809926
      413790095574465485 413791874829988562 19840917275 19840917346 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1383)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 413396909 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1384 : (∀ t : ℝ, 1000000 ≤ t → t < 414218817 → RtT 2 1 1 10 t) ∧ InvT 414218817
  414198312336071876 414200092560475022 ∧
    ((19841904900 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((414218817 : ℕ) : ℝ) ∧ Real.log
      ((414218817 : ℕ) : ℝ) ≤ ((19841904969 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1383
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1384 413809926 413790095574465485 413791874829988562 19840917275 19840917346 414218817
      414198312336071876 414200092560475022 19841904900 19841904969 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1384)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 413809926 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1385 : (∀ t : ℝ, 1000000 ≤ t → t < 414632790 → RtT 2 1 1 10 t) ∧ InvT 414632790
  414613791938002391 414615573159729423 ∧
    ((19842903807 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((414632790 : ℕ) : ℝ) ∧ Real.log
      ((414632790 : ℕ) : ℝ) ≤ ((19842903877 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1384
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1385 414218817 414198312336071876 414200092560475022 19841904900 19841904969 414632790
      414613791938002391 414615573159729423 19842903807 19842903877 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1385)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 414218817 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1386 : (∀ t : ℝ, 1000000 ≤ t → t < 415033444 → RtT 2 1 1 10 t) ∧ InvT 415033444
  415013020573114299 415014802767303215 ∧
    ((19843869631 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((415033444 : ℕ) : ℝ) ∧ Real.log
      ((415033444 : ℕ) : ℝ) ≤ ((19843869698 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1385
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1386 414632790 414613791938002391 414615573159729423 19842903807 19842903877 415033444
      415013020573114299 415014802767303215 19843869631 19843869698 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1386)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 414632790 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1387 : (∀ t : ℝ, 1000000 ≤ t → t < 415451040 → RtT 2 1 1 10 t) ∧ InvT 415451040
  415431498217736160 415433281422867998 ∧
    ((19844875298 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((415451040 : ℕ) : ℝ) ∧ Real.log
      ((415451040 : ℕ) : ℝ) ≤ ((19844875366 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1386
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1387 415033444 415013020573114299 415014802767303215 19843869631 19843869698 415451040
      415431498217736160 415433281422867998 19844875298 19844875366 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1387)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 415033444 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1388 : (∀ t : ℝ, 1000000 ≤ t → t < 415866073 → RtT 2 1 1 10 t) ∧ InvT 415866073
  415845710382625160 415847494581384751 ∧
    ((19845873792 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((415866073 : ℕ) : ℝ) ∧ Real.log
      ((415866073 : ℕ) : ℝ) ≤ ((19845873858 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1387
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1388 415451040 415431498217736160 415433281422867998 19844875298 19844875366 415866073
      415845710382625160 415847494581384751 19845873792 19845873858 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1388)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 415451040 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1389 : (∀ t : ℝ, 1000000 ≤ t → t < 416283184 → RtT 2 1 1 10 t) ∧ InvT 416283184
  416262047149024117 416263832350316542 ∧
    ((19846876282 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((416283184 : ℕ) : ℝ) ∧ Real.log
      ((416283184 : ℕ) : ℝ) ≤ ((19846876352 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1388
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1389 415866073 415845710382625160 415847494581384751 19845873792 19845873858 416283184
      416262047149024117 416263832350316542 19846876282 19846876352 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1389)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 415866073 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1390 : (∀ t : ℝ, 1000000 ≤ t → t < 416684206 → RtT 2 1 1 10 t) ∧ InvT 416684206
  416663856418069398 416665642594901189 ∧
    ((19847839160 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((416684206 : ℕ) : ℝ) ∧ Real.log
      ((416684206 : ℕ) : ℝ) ≤ ((19847839229 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1389
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1390 416283184 416262047149024117 416263832350316542 19846876282 19846876352 416684206
      416663856418069398 416665642594901189 19847839160 19847839229 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1390)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 416283184 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1391 : (∀ t : ℝ, 1000000 ≤ t → t < 417101686 → RtT 2 1 1 10 t) ∧ InvT 417101686
  417081981026825901 417083768209271167 ∧
    ((19848840564 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((417101686 : ℕ) : ℝ) ∧ Real.log
      ((417101686 : ℕ) : ℝ) ≤ ((19848840637 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1390
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1391 416684206 416663856418069398 416665642594901189 19847839160 19847839229 417101686
      417081981026825901 417083768209271167 19848840564 19848840637 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1391)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 416684206 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1392 : (∀ t : ℝ, 1000000 ≤ t → t < 417518110 → RtT 2 1 1 10 t) ∧ InvT 417518110
  417499967932768507 417501756072100518 ∧
    ((19849838442 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((417518110 : ℕ) : ℝ) ∧ Real.log
      ((417518110 : ℕ) : ℝ) ≤ ((19849838511 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1391
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1392 417101686 417081981026825901 417083768209271167 19848840564 19848840637 417518110
      417499967932768507 417501756072100518 19849838442 19849838511 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1392)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 417101686 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1393 : (∀ t : ℝ, 1000000 ≤ t → t < 417927022 → RtT 2 1 1 10 t) ∧ InvT 417927022
  417907772595723980 417909561650462687 ∧
    ((19850817354 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((417927022 : ℕ) : ℝ) ∧ Real.log
      ((417927022 : ℕ) : ℝ) ≤ ((19850817421 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1392
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1393 417518110 417499967932768507 417501756072100518 19849838442 19849838511 417927022
      417907772595723980 417909561650462687 19850817354 19850817421 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1393)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 417518110 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1394 : (∀ t : ℝ, 1000000 ≤ t → t < 418345678 → RtT 2 1 1 10 t) ∧ InvT 418345678
  418325642365725545 418327432425115301 ∧
    ((19851818595 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((418345678 : ℕ) : ℝ) ∧ Real.log
      ((418345678 : ℕ) : ℝ) ≤ ((19851818666 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1393
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1394 417927022 417907772595723980 417909561650462687 19850817354 19850817421 418345678
      418325642365725545 418327432425115301 19851818595 19851818666 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1394)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 417927022 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1395 : (∀ t : ℝ, 1000000 ≤ t → t < 418748426 → RtT 2 1 1 10 t) ∧ InvT 418748426
  418727650962242132 418729441996789790 ∧
    ((19852780846 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((418748426 : ℕ) : ℝ) ∧ Real.log
      ((418748426 : ℕ) : ℝ) ≤ ((19852780915 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1394
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1395 418345678 418325642365725545 418327432425115301 19851818595 19851818666 418748426
      418727650962242132 418729441996789790 19852780846 19852780915 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1395)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 418345678 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1396 : (∀ t : ℝ, 1000000 ≤ t → t < 419161968 → RtT 2 1 1 10 t) ∧ InvT 419161968
  419139605904569663 419141397916021560 ∧
    ((19853767927 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((419161968 : ℕ) : ℝ) ∧ Real.log
      ((419161968 : ℕ) : ℝ) ≤ ((19853767999 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1395
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1396 418748426 418727650962242132 418729441996789790 19852780846 19852780915 419161968
      419139605904569663 419141397916021560 19853767927 19853767999 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1396)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 418748426 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1397 : (∀ t : ℝ, 1000000 ≤ t → t < 419576505 → RtT 2 1 1 10 t) ∧ InvT 419576505
  419552494684031867 419554287590445295 ∧
    ((19854756406 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((419576505 : ℕ) : ℝ) ∧ Real.log
      ((419576505 : ℕ) : ℝ) ≤ ((19854756472 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1396
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1397 419161968 419139605904569663 419141397916021560 19853767927 19853767999 419576505
      419552494684031867 419554287590445295 19854756406 19854756472 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1397)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 419161968 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1398 : (∀ t : ℝ, 1000000 ≤ t → t < 419991558 → RtT 2 1 1 10 t) ∧ InvT 419991558
  419966138644606371 419967932411099136 ∧
    ((19855745135 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((419991558 : ℕ) : ℝ) ∧ Real.log
      ((419991558 : ℕ) : ℝ) ≤ ((19855745205 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1397
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1398 419576505 419552494684031867 419554287590445295 19854756406 19854756472 419991558
      419966138644606371 419967932411099136 19855745135 19855745205 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1398)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 419576505 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1399 : (∀ t : ℝ, 1000000 ≤ t → t < 420405441 → RtT 2 1 1 10 t) ∧ InvT 420405441
  420379148041447483 420380942540500912 ∧
    ((19856730104 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((420405441 : ℕ) : ℝ) ∧ Real.log
      ((420405441 : ℕ) : ℝ) ≤ ((19856730170 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1398
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1399 419991558 419966138644606371 419967932411099136 19855745135 19855745205 420405441
      420379148041447483 420380942540500912 19856730104 19856730170 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1399)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 419991558 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1400 : (∀ t : ℝ, 1000000 ≤ t → t < 420818847 → RtT 2 1 1 10 t) ∧ InvT 420818847
  420795652880253810 420797448175604636 ∧
    ((19857712975 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((420818847 : ℕ) : ℝ) ∧ Real.log
      ((420818847 : ℕ) : ℝ) ≤ ((19857713041 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1399
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1400 420405441 420379148041447483 420380942540500912 19856730104 19856730170 420818847
      420795652880253810 420797448175604636 19857712975 19857713041 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1400)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 420405441 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1401 : (∀ t : ℝ, 1000000 ≤ t → t < 421227150 → RtT 2 1 1 10 t) ∧ InvT 421227150
  421202785302651793 421204581394416727 ∧
    ((19858682762 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((421227150 : ℕ) : ℝ) ∧ Real.log
      ((421227150 : ℕ) : ℝ) ≤ ((19858682824 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1400
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1401 420818847 420795652880253810 420797448175604636 19857712975 19857713041 421227150
      421202785302651793 421204581394416727 19858682762 19858682824 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1401)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 420818847 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1402 : (∀ t : ℝ, 1000000 ≤ t → t < 421635771 → RtT 2 1 1 10 t) ∧ InvT 421635771
  421611089399794362 421612886290048120 ∧
    ((19859652367 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((421635771 : ℕ) : ℝ) ∧ Real.log
      ((421635771 : ℕ) : ℝ) ≤ ((19859652430 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1401
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1402 421227150 421202785302651793 421204581394416727 19858682762 19858682824 421635771
      421611089399794362 421612886290048120 19859652367 19859652430 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1402)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 421227150 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1403 : (∀ t : ℝ, 1000000 ≤ t → t < 422043578 → RtT 2 1 1 10 t) ∧ InvT 422043578
  422020942624032952 422022740347372477 ∧
    ((19860619101 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((422043578 : ℕ) : ℝ) ∧ Real.log
      ((422043578 : ℕ) : ℝ) ≤ ((19860619164 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1402
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1403 421635771 421611089399794362 421612886290048120 19859652367 19859652430 422043578
      422020942624032952 422022740347372477 19860619101 19860619164 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1403)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 421635771 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1404 : (∀ t : ℝ, 1000000 ≤ t → t < 422445208 → RtT 2 1 1 10 t) ∧ InvT 422445208
  422419812553969025 422421611112378119 ∧
    ((19861570279 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((422445208 : ℕ) : ℝ) ∧ Real.log
      ((422445208 : ℕ) : ℝ) ≤ ((19861570345 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1403
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1404 422043578 422020942624032952 422022740347372477 19860619101 19860619164 422445208
      422419812553969025 422421611112378119 19861570279 19861570345 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1404)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 422043578 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1405 : (∀ t : ℝ, 1000000 ≤ t → t < 422847532 → RtT 2 1 1 10 t) ∧ InvT 422847532
  422821780234680215 422823579565254989 ∧
    ((19862522197 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((422847532 : ℕ) : ℝ) ∧ Real.log
      ((422847532 : ℕ) : ℝ) ≤ ((19862522259 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1404
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1405 422445208 422419812553969025 422421611112378119 19861570279 19861570345 422847532
      422821780234680215 422823579565254989 19862522197 19862522259 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1405)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 422445208 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1406 : (∀ t : ℝ, 1000000 ≤ t → t < 423249100 → RtT 2 1 1 10 t) ∧ InvT 423249100
  423225713723901376 423227513861583348 ∧
    ((19863471420 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((423249100 : ℕ) : ℝ) ∧ Real.log
      ((423249100 : ℕ) : ℝ) ≤ ((19863471487 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1405
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1406 422847532 422821780234680215 422823579565254989 19862522197 19862522259 423249100
      423225713723901376 423227513861583348 19863471420 19863471487 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1406)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 422847532 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1407 : (∀ t : ℝ, 1000000 ≤ t → t < 423661376 → RtT 2 1 1 10 t) ∧ InvT 423661376
  423638208237789044 423640009256739510 ∧
    ((19864445018 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((423661376 : ℕ) : ℝ) ∧ Real.log
      ((423661376 : ℕ) : ℝ) ≤ ((19864445087 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1406
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1407 423249100 423225713723901376 423227513861583348 19863471420 19863471487 423661376
      423638208237789044 423640009256739510 19864445018 19864445087 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1407)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 423249100 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1408 : (∀ t : ℝ, 1000000 ≤ t → t < 424074228 → RtT 2 1 1 10 t) ∧ InvT 424074228
  424050742838063743 424052544737584372 ∧
    ((19865419030 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((424074228 : ℕ) : ℝ) ∧ Real.log
      ((424074228 : ℕ) : ℝ) ≤ ((19865419100 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1407
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1408 423661376 423638208237789044 423640009256739510 19864445018 19864445087 424074228
      424050742838063743 424052544737584372 19865419030 19865419100 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1408)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 423661376 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1409 : (∀ t : ℝ, 1000000 ≤ t → t < 424490914 → RtT 2 1 1 10 t) ∧ InvT 424490914
  424469515801927876 424471318603375745 ∧
    ((19866401128 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((424490914 : ℕ) : ℝ) ∧ Real.log
      ((424490914 : ℕ) : ℝ) ≤ ((19866401193 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1408
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1409 424074228 424050742838063743 424052544737584372 19865419030 19865419100 424490914
      424469515801927876 424471318603375745 19866401128 19866401193 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1409)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 424074228 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1410 : (∀ t : ℝ, 1000000 ≤ t → t < 424901776 → RtT 2 1 1 10 t) ∧ InvT 424901776
  424881892230232424 424883695989035565 ∧
    ((19867368551 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((424901776 : ℕ) : ℝ) ∧ Real.log
      ((424901776 : ℕ) : ℝ) ≤ ((19867368618 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1409
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1410 424490914 424469515801927876 424471318603375745 19866401128 19866401193 424901776
      424881892230232424 424883695989035565 19867368551 19867368618 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1410)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 424490914 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1411 : (∀ t : ℝ, 1000000 ≤ t → t < 425307306 → RtT 2 1 1 10 t) ∧ InvT 425307306
  425286937507297264 425288742239231774 ∧
    ((19868322503 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((425307306 : ℕ) : ℝ) ∧ Real.log
      ((425307306 : ℕ) : ℝ) ≤ ((19868322572 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1410
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1411 424901776 424881892230232424 424883695989035565 19867368551 19867368618 425307306
      425286937507297264 425288742239231774 19868322503 19868322572 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1411)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 424901776 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1412 : (∀ t : ℝ, 1000000 ≤ t → t < 425713050 → RtT 2 1 1 10 t) ∧ InvT 425713050
  425695618387454419 425697424056243055 ∧
    ((19869276053 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((425713050 : ℕ) : ℝ) ∧ Real.log
      ((425713050 : ℕ) : ℝ) ≤ ((19869276119 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1411
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1412 425307306 425286937507297264 425288742239231774 19868322503 19868322572 425713050
      425695618387454419 425697424056243055 19869276053 19869276119 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1412)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 425307306 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1413 : (∀ t : ℝ, 1000000 ≤ t → t < 426121452 → RtT 2 1 1 10 t) ∧ InvT 426121452
  426102312098369341 426104118660328252 ∧
    ((19870234928 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((426121452 : ℕ) : ℝ) ∧ Real.log
      ((426121452 : ℕ) : ℝ) ≤ ((19870234994 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1412
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1413 425713050 425695618387454419 425697424056243055 19869276053 19869276119 426121452
      426102312098369341 426104118660328252 19870234928 19870234994 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1413)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 425713050 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1414 : (∀ t : ℝ, 1000000 ≤ t → t < 426521586 → RtT 2 1 1 10 t) ∧ InvT 426521586
  426501891612523304 426503699074166927 ∧
    ((19871173504 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((426521586 : ℕ) : ℝ) ∧ Real.log
      ((426521586 : ℕ) : ℝ) ≤ ((19871173568 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1413
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1414 426121452 426102312098369341 426104118660328252 19870234928 19870234994 426521586
      426501891612523304 426503699074166927 19871173504 19871173568 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1414)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 426121452 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1415 : (∀ t : ℝ, 1000000 ≤ t → t < 426939237 → RtT 2 1 1 10 t) ∧ InvT 426939237
  426918103083249993 426919911522055594 ∧
    ((19872152225 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((426939237 : ℕ) : ℝ) ∧ Real.log
      ((426939237 : ℕ) : ℝ) ≤ ((19872152294 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1414
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1415 426521586 426501891612523304 426503699074166927 19871173504 19871173568 426939237
      426918103083249993 426919911522055594 19872152225 19872152294 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1415)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 426521586 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1416 : (∀ t : ℝ, 1000000 ≤ t → t < 427357475 → RtT 2 1 1 10 t) ∧ InvT 427357475
  427335666542633427 427337475962043840 ∧
    ((19873131366 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((427357475 : ℕ) : ℝ) ∧ Real.log
      ((427357475 : ℕ) : ℝ) ≤ ((19873131434 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1415
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1416 426939237 426918103083249993 426919911522055594 19872152225 19872152294 427357475
      427335666542633427 427337475962043840 19873131366 19873131434 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1416)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 426939237 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1417 : (∀ t : ℝ, 1000000 ≤ t → t < 427772554 → RtT 2 1 1 10 t) ∧ InvT 427772554
  427751561246411640 427753371634388743 ∧
    ((19874102164 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((427772554 : ℕ) : ℝ) ∧ Real.log
      ((427772554 : ℕ) : ℝ) ≤ ((19874102232 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1416
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1417 427357475 427335666542633427 427337475962043840 19873131366 19873131434 427772554
      427751561246411640 427753371634388743 19874102164 19874102232 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1417)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 427357475 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1418 : (∀ t : ℝ, 1000000 ≤ t → t < 428176225 → RtT 2 1 1 10 t) ∧ InvT 428176225
  428154756246079379 428156567591656021 ∧
    ((19875045374 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((428176225 : ℕ) : ℝ) ∧ Real.log
      ((428176225 : ℕ) : ℝ) ≤ ((19875045443 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1417
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1418 427772554 427751561246411640 427753371634388743 19874102164 19874102232 428176225
      428154756246079379 428156567591656021 19875045374 19875045443 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1418)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 427772554 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1419 : (∀ t : ℝ, 1000000 ≤ t → t < 428586226 → RtT 2 1 1 10 t) ∧ InvT 428586226
  428567709524687022 428569521819120803 ∧
    ((19876002471 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((428586226 : ℕ) : ℝ) ∧ Real.log
      ((428586226 : ℕ) : ℝ) ≤ ((19876002538 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1418
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1419 428176225 428154756246079379 428156567591656021 19875045374 19875045443 428586226
      428567709524687022 428569521819120803 19876002471 19876002538 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1419)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 428176225 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1420 : (∀ t : ℝ, 1000000 ≤ t → t < 428995416 → RtT 2 1 1 10 t) ∧ InvT 428995416
  428975216638369029 428977029865839105 ∧
    ((19876956757 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((428995416 : ℕ) : ℝ) ∧ Real.log
      ((428995416 : ℕ) : ℝ) ≤ ((19876956823 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1419
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1420 428586226 428567709524687022 428569521819120803 19876002471 19876002538 428995416
      428975216638369029 428977029865839105 19876956757 19876956823 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1420)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 428586226 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1421 : (∀ t : ℝ, 1000000 ≤ t → t < 429397370 → RtT 2 1 1 10 t) ∧ InvT 429397370
  429375865524143618 429377679696394031 ∧
    ((19877893285 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((429397370 : ℕ) : ℝ) ∧ Real.log
      ((429397370 : ℕ) : ℝ) ≤ ((19877893352 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1420
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1421 428995416 428975216638369029 428977029865839105 19876956757 19876956823 429397370
      429375865524143618 429377679696394031 19877893285 19877893352 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1421)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 428995416 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1422 : (∀ t : ℝ, 1000000 ≤ t → t < 429803225 → RtT 2 1 1 10 t) ∧ InvT 429803225
  429781264403710621 429783079540365468 ∧
    ((19878838010 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((429803225 : ℕ) : ℝ) ∧ Real.log
      ((429803225 : ℕ) : ℝ) ≤ ((19878838078 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1421
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1422 429397370 429375865524143618 429377679696394031 19877893285 19877893352 429803225
      429781264403710621 429783079540365468 19878838010 19878838078 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1422)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 429397370 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1423 : (∀ t : ℝ, 1000000 ≤ t → t < 430209742 → RtT 2 1 1 10 t) ∧ InvT 430209742
  430190300624635288 430192116734743354 ∧
    ((19879783385 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((430209742 : ℕ) : ℝ) ∧ Real.log
      ((430209742 : ℕ) : ℝ) ≤ ((19879783455 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1422
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1423 429803225 429781264403710621 429783079540365468 19878838010 19878838078 430209742
      430190300624635288 430192116734743354 19879783385 19879783455 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1423)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 429803225 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1424 : (∀ t : ℝ, 1000000 ≤ t → t < 430625928 → RtT 2 1 1 10 t) ∧ InvT 430625928
  430603471749804860 430605288817985505 ∧
    ((19880750321 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((430625928 : ℕ) : ℝ) ∧ Real.log
      ((430625928 : ℕ) : ℝ) ≤ ((19880750390 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1423
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1424 430209742 430190300624635288 430192116734743354 19879783385 19879783455 430625928
      430603471749804860 430605288817985505 19880750321 19880750390 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1424)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 430209742 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1425 : (∀ t : ℝ, 1000000 ≤ t → t < 431042458 → RtT 2 1 1 10 t) ∧ InvT 431042458
  431022408636848076 431024226676969866 ∧
    ((19881717119 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((431042458 : ℕ) : ℝ) ∧ Real.log
      ((431042458 : ℕ) : ℝ) ≤ ((19881717186 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1424
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1425 430625928 430603471749804860 430605288817985505 19880750321 19880750390 431042458
      431022408636848076 431024226676969866 19881717119 19881717186 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1425)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 430625928 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1426 : (∀ t : ℝ, 1000000 ≤ t → t < 431452845 → RtT 2 1 1 10 t) ∧ InvT 431452845
  431431126382092031 431432945401345209 ∧
    ((19882668746 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((431452845 : ℕ) : ℝ) ∧ Real.log
      ((431452845 : ℕ) : ℝ) ≤ ((19882668814 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1425
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1426 431042458 431022408636848076 431024226676969866 19881717119 19881717186 431452845
      431431126382092031 431432945401345209 19882668746 19882668814 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1426)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 431042458 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1427 : (∀ t : ℝ, 1000000 ≤ t → t < 431865180 → RtT 2 1 1 10 t) ∧ InvT 431865180
  431843939815819953 431845759780910688 ∧
    ((19883623981 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((431865180 : ℕ) : ℝ) ∧ Real.log
      ((431865180 : ℕ) : ℝ) ≤ ((19883624047 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1426
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1427 431452845 431431126382092031 431432945401345209 19882668746 19882668814 431865180
      431843939815819953 431845759780910688 19883623981 19883624047 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1427)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 431452845 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1428 : (∀ t : ℝ, 1000000 ≤ t → t < 432278748 → RtT 2 1 1 10 t) ∧ InvT 432278748
  432254486436439752 432256307301909325 ∧
    ((19884581156 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((432278748 : ℕ) : ℝ) ∧ Real.log
      ((432278748 : ℕ) : ℝ) ≤ ((19884581219 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1427
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1428 431865180 431843939815819953 431845759780910688 19883623981 19883624047 432278748
      432254486436439752 432256307301909325 19884581156 19884581219 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1428)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 431865180 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1429 : (∀ t : ℝ, 1000000 ≤ t → t < 432694206 → RtT 2 1 1 10 t) ∧ InvT 432694206
  432671177456031149 432672999197869030 ∧
    ((19885541783 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((432694206 : ℕ) : ℝ) ∧ Real.log
      ((432694206 : ℕ) : ℝ) ≤ ((19885541844 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1428
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1429 432278748 432254486436439752 432256307301909325 19884581156 19884581219 432694206
      432671177456031149 432672999197869030 19885541783 19885541844 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1429)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 432278748 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1430 : (∀ t : ℝ, 1000000 ≤ t → t < 433107635 → RtT 2 1 1 10 t) ∧ InvT 433107635
  433082499431448250 433084322033373189 ∧
    ((19886496802 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((433107635 : ℕ) : ℝ) ∧ Real.log
      ((433107635 : ℕ) : ℝ) ≤ ((19886496868 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1429
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1430 432694206 432671177456031149 432672999197869030 19885541783 19885541844 433107635
      433082499431448250 433084322033373189 19886496802 19886496868 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1430)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 432694206 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1431 : (∀ t : ℝ, 1000000 ≤ t → t < 433512393 → RtT 2 1 1 10 t) ∧ InvT 433512393
  433486184474722155 433488007868189626 ∧
    ((19887430910 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((433512393 : ℕ) : ℝ) ∧ Real.log
      ((433512393 : ℕ) : ℝ) ≤ ((19887430974 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1430
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1431 433107635 433082499431448250 433084322033373189 19886496802 19886496868 433512393
      433486184474722155 433488007868189626 19887430910 19887430974 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1431)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 433107635 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1432 : (∀ t : ℝ, 1000000 ≤ t → t < 433918204 → RtT 2 1 1 10 t) ∧ InvT 433918204
  433893368967390153 433895193100186703 ∧
    ((19888366573 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((433918204 : ℕ) : ℝ) ∧ Real.log
      ((433918204 : ℕ) : ℝ) ≤ ((19888366638 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1431
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1432 433512393 433486184474722155 433488007868189626 19887430910 19887430974 433918204
      433893368967390153 433895193100186703 19888366573 19888366638 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1432)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 433512393 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1433 : (∀ t : ℝ, 1000000 ≤ t → t < 434331333 → RtT 2 1 1 10 t) ∧ InvT 434331333
  434306917296088340 434308742222147698 ∧
    ((19889318208 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((434331333 : ℕ) : ℝ) ∧ Real.log
      ((434331333 : ℕ) : ℝ) ≤ ((19889318273 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1432
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1433 433918204 433893368967390153 433895193100186703 19888366573 19888366638 434331333
      434306917296088340 434308742222147698 19889318208 19889318273 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1433)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 433918204 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1434 : (∀ t : ℝ, 1000000 ≤ t → t < 434742434 → RtT 2 1 1 10 t) ∧ InvT 434742434
  434719351521929019 434721177343201868 ∧
    ((19890264275 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((434742434 : ℕ) : ℝ) ∧ Real.log
      ((434742434 : ℕ) : ℝ) ≤ ((19890264339 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1433
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1434 434331333 434306917296088340 434308742222147698 19889318208 19889318273 434742434
      434719351521929019 434721177343201868 19890264275 19890264339 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1434)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 434331333 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1435 : (∀ t : ℝ, 1000000 ≤ t → t < 435159959 → RtT 2 1 1 10 t) ∧ InvT 435159959
  435136300816528940 435138127553547282 ∧
    ((19891224211 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((435159959 : ℕ) : ℝ) ∧ Real.log
      ((435159959 : ℕ) : ℝ) ≤ ((19891224278 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1434
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1435 434742434 434719351521929019 434721177343201868 19890264275 19890264339 435159959
      435136300816528940 435138127553547282 19891224211 19891224278 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1435)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 434742434 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1436 : (∀ t : ℝ, 1000000 ≤ t → t < 435571815 → RtT 2 1 1 10 t) ∧ InvT 435571815
  435547044083341810 435548871636011896 ∧
    ((19892170212 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((435571815 : ℕ) : ℝ) ∧ Real.log
      ((435571815 : ℕ) : ℝ) ≤ ((19892170275 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1435
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1436 435159959 435136300816528940 435138127553547282 19891224211 19891224278 435571815
      435547044083341810 435548871636011896 19892170212 19892170275 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1436)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 435159959 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1437 : (∀ t : ℝ, 1000000 ≤ t → t < 435977325 → RtT 2 1 1 10 t) ∧ InvT 435977325
  435953728705792899 435955557087101090 ∧
    ((19893100763 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((435977325 : ℕ) : ℝ) ∧ Real.log
      ((435977325 : ℕ) : ℝ) ≤ ((19893100825 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1436
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1437 435571815 435547044083341810 435548871636011896 19892170212 19892170275 435977325
      435953728705792899 435955557087101090 19893100763 19893100825 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1437)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 435571815 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1438 : (∀ t : ℝ, 1000000 ≤ t → t < 436390394 → RtT 2 1 1 10 t) ∧ InvT 436390394
  436366917881573013 436368747084582308 ∧
    ((19894047766 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((436390394 : ℕ) : ℝ) ∧ Real.log
      ((436390394 : ℕ) : ℝ) ≤ ((19894047833 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1437
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1438 435977325 435953728705792899 435955557087101090 19893100763 19893100825 436390394
      436366917881573013 436368747084582308 19894047766 19894047833 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1438)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 435977325 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1439 : (∀ t : ℝ, 1000000 ≤ t → t < 436792679 → RtT 2 1 1 10 t) ∧ InvT 436792679
  436769005367220617 436770835417673262 ∧
    ((19894969190 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((436792679 : ℕ) : ℝ) ∧ Real.log
      ((436792679 : ℕ) : ℝ) ≤ ((19894969252 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1438
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1439 436390394 436366917881573013 436368747084582308 19894047766 19894047833 436792679
      436769005367220617 436770835417673262 19894969190 19894969252 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1439)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 436390394 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
