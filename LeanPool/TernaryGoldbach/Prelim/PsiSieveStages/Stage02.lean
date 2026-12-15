/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0240
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0256
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0272
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0288
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0304
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0320
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0336
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0352
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage01

/-! Sieve estimates for checkpoints 240 through 359. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg240 : (∀ t : ℝ, 1000000 ≤ t → t < 22921225 → RtT 2 1 1 10 t) ∧ InvT 22921225
  22915854427105445 22916274327182014 ∧
    ((16947573369 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((22921225 : ℕ) : ℝ) ∧ Real.log ((22921225
      : ℕ) : ℝ) ≤ ((16947574421 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg239
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs240 22774916 22768998139699717 22769416640111565 16941169765 16941170858 22921225
      22915854427105445 22916274327182014 16947573369 16947574421 (by norm_num) I0 L0 H0
      (resEqT_spec chunk240)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 22774916 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg241 : (∀ t : ℝ, 1000000 ≤ t → t < 23090635 → RtT 2 1 1 10 t) ∧ InvT 23090635
  23085383056523061 23085804815619539 ∧
    ((16954936995 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((23090635 : ℕ) : ℝ) ∧ Real.log ((23090635
      : ℕ) : ℝ) ≤ ((16954938374 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg240
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs241 22921225 22915854427105445 22916274327182014 16947573369 16947574421 23090635
      23085383056523061 23085804815619539 16954936995 16954938374 (by norm_num) I0 L0 H0
      (resEqT_spec chunk241)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 22921225 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg242 : (∀ t : ℝ, 1000000 ≤ t → t < 23252331 → RtT 2 1 1 10 t) ∧ InvT 23252331
  23246249856391001 23246673284394743 ∧
    ((16961915326 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((23252331 : ℕ) : ℝ) ∧ Real.log ((23252331
      : ℕ) : ℝ) ≤ ((16961916557 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg241
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs242 23090635 23085383056523061 23085804815619539 16954936995 16954938374 23252331
      23246249856391001 23246673284394743 16961915326 16961916557 (by norm_num) I0 L0 H0
      (resEqT_spec chunk242)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 23090635 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg243 : (∀ t : ℝ, 1000000 ≤ t → t < 23424378 → RtT 2 1 1 10 t) ∧ InvT 23424378
  23418721018584331 23419146337268185 ∧
    ((16969287141 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((23424378 : ℕ) : ℝ) ∧ Real.log ((23424378
      : ℕ) : ℝ) ≤ ((16969288524 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg242
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs243 23252331 23246249856391001 23246673284394743 16961915326 16961916557 23424378
      23418721018584331 23419146337268185 16969287141 16969288524 (by norm_num) I0 L0 H0
      (resEqT_spec chunk243)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 23252331 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg244 : (∀ t : ℝ, 1000000 ≤ t → t < 23592985 → RtT 2 1 1 10 t) ∧ InvT 23592985
  23587209778507300 23587636888028221 ∧
    ((16976459326 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((23592985 : ℕ) : ℝ) ∧ Real.log ((23592985
      : ℕ) : ℝ) ≤ ((16976460633 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg243
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs244 23424378 23418721018584331 23419146337268185 16969287141 16969288524 23592985
      23587209778507300 23587636888028221 16976459326 16976460633 (by norm_num) I0 L0 H0
      (resEqT_spec chunk244)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 23424378 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg245 : (∀ t : ℝ, 1000000 ≤ t → t < 23757042 → RtT 2 1 1 10 t) ∧ InvT 23757042
  23750929274857715 23751358066898854 ∧
    ((16983388940 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((23757042 : ℕ) : ℝ) ∧ Real.log ((23757042
      : ℕ) : ℝ) ≤ ((16983390159 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg244
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs245 23592985 23587209778507300 23587636888028221 16976459326 16976460633 23757042
      23750929274857715 23751358066898854 16983388940 16983390159 (by norm_num) I0 L0 H0
      (resEqT_spec chunk245)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 23592985 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg246 : (∀ t : ℝ, 1000000 ≤ t → t < 23896034 → RtT 2 1 1 10 t) ∧ InvT 23896034
  23889621884905553 23890051881230858 ∧
    ((16989222622 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((23896034 : ℕ) : ℝ) ∧ Real.log ((23896034
      : ℕ) : ℝ) ≤ ((16989223499 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg245
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs246 23757042 23750929274857715 23751358066898854 16983388940 16983390159 23896034
      23889621884905553 23890051881230858 16989222622 16989223499 (by norm_num) I0 L0 H0
      (resEqT_spec chunk246)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 23757042 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg247 : (∀ t : ℝ, 1000000 ≤ t → t < 24042654 → RtT 2 1 1 10 t) ∧ InvT 24042654
  24036893354493938 24037324684173408 ∧
    ((16995339579 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((24042654 : ℕ) : ℝ) ∧ Real.log ((24042654
      : ℕ) : ℝ) ≤ ((16995340542 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg246
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs247 23896034 23889621884905553 23890051881230858 16989222622 16989223499 24042654
      24036893354493938 24037324684173408 16995339579 16995340542 (by norm_num) I0 L0 H0
      (resEqT_spec chunk247)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 23896034 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg248 : (∀ t : ℝ, 1000000 ≤ t → t < 24191656 → RtT 2 1 1 10 t) ∧ InvT 24191656
  24186054054697150 24186486751727280 ∧
    ((17001517851 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((24191656 : ℕ) : ℝ) ∧ Real.log ((24191656
      : ℕ) : ℝ) ≤ ((17001518825 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg247
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs248 24042654 24036893354493938 24037324684173408 16995339579 16995340542 24191656
      24186054054697150 24186486751727280 17001517851 17001518825 (by norm_num) I0 L0 H0
      (resEqT_spec chunk248)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 24042654 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg249 : (∀ t : ℝ, 1000000 ≤ t → t < 24369853 → RtT 2 1 1 10 t) ∧ InvT 24369853
  24364675601296942 24365110246688564 ∧
    ((17008856707 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((24369853 : ℕ) : ℝ) ∧ Real.log ((24369853
      : ℕ) : ℝ) ≤ ((17008858076 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg248
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs249 24191656 24186054054697150 24186486751727280 17001517851 17001518825 24369853
      24364675601296942 24365110246688564 17008856707 17008858076 (by norm_num) I0 L0 H0
      (resEqT_spec chunk249)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 24191656 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg250 : (∀ t : ℝ, 1000000 ≤ t → t < 24559012 → RtT 2 1 1 10 t) ∧ InvT 24559012
  24553941071198211 24554377877089141 ∧
    ((17016588681 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((24559012 : ℕ) : ℝ) ∧ Real.log ((24559012
      : ℕ) : ℝ) ≤ ((17016590184 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg249
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs250 24369853 24364675601296942 24365110246688564 17008856707 17008858076 24559012
      24553941071198211 24554377877089141 17016588681 17016590184 (by norm_num) I0 L0 H0
      (resEqT_spec chunk250)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 24369853 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg251 : (∀ t : ℝ, 1000000 ≤ t → t < 24742698 → RtT 2 1 1 10 t) ∧ InvT 24742698
  24738014873179656 24738453704315643 ∧
    ((17024040278 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((24742698 : ℕ) : ℝ) ∧ Real.log ((24742698
      : ℕ) : ℝ) ≤ ((17024041673 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg250
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs251 24559012 24553941071198211 24554377877089141 17016588681 17016590184 24742698
      24738014873179656 24738453704315643 17024040278 17024041673 (by norm_num) I0 L0 H0
      (resEqT_spec chunk251)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 24559012 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg252 : (∀ t : ℝ, 1000000 ≤ t → t < 24930842 → RtT 2 1 1 10 t) ∧ InvT 24930842
  24925439076550168 24925880005254299 ∧
    ((17031615505 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((24930842 : ℕ) : ℝ) ∧ Real.log ((24930842
      : ℕ) : ℝ) ≤ ((17031616952 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg251
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs252 24742698 24738014873179656 24738453704315643 17024040278 17024041673 24930842
      24925439076550168 24925880005254299 17031615505 17031616952 (by norm_num) I0 L0 H0
      (resEqT_spec chunk252)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 24742698 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg253 : (∀ t : ℝ, 1000000 ≤ t → t < 25115356 → RtT 2 1 1 10 t) ∧ InvT 25115356
  25110765327401345 25111208273558289 ∧
    ((17038989325 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((25115356 : ℕ) : ℝ) ∧ Real.log ((25115356
      : ℕ) : ℝ) ≤ ((17038990698 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg252
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs253 24930842 24925439076550168 24925880005254299 17031615505 17031616952 25115356
      25110765327401345 25111208273558289 17038989325 17038990698 (by norm_num) I0 L0 H0
      (resEqT_spec chunk253)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 24930842 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg254 : (∀ t : ℝ, 1000000 ≤ t → t < 25271435 → RtT 2 1 1 10 t) ∧ InvT 25271435
  25264450232762821 25264894623254836 ∧
    ((17045184764 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((25271435 : ℕ) : ℝ) ∧ Real.log ((25271435
      : ℕ) : ℝ) ≤ ((17045185767 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg253
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs254 25115356 25110765327401345 25111208273558289 17038989325 17038990698 25271435
      25264450232762821 25264894623254836 17045184764 17045185767 (by norm_num) I0 L0 H0
      (resEqT_spec chunk254)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 25115356 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg255 : (∀ t : ℝ, 1000000 ≤ t → t < 25394099 → RtT 2 1 1 10 t) ∧ InvT 25394099
  25387226679690855 25387671950200841 ∧
    ((17050027070 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((25394099 : ℕ) : ℝ) ∧ Real.log ((25394099
      : ℕ) : ℝ) ≤ ((17050027695 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg254
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs255 25271435 25264450232762821 25264894623254836 17045184764 17045185767 25394099
      25387226679690855 25387671950200841 17050027070 17050027695 (by norm_num) I0 L0 H0
      (resEqT_spec chunk255)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 25271435 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg256 : (∀ t : ℝ, 1000000 ≤ t → t < 25511339 → RtT 2 1 1 10 t) ∧ InvT 25511339
  25503881276248420 25504327344730806 ∧
    ((17054633296 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((25511339 : ℕ) : ℝ) ∧ Real.log ((25511339
      : ℕ) : ℝ) ≤ ((17054633861 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg255
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs256 25394099 25387226679690855 25387671950200841 17050027070 17050027695 25511339
      25503881276248420 25504327344730806 17054633296 17054633861 (by norm_num) I0 L0 H0
      (resEqT_spec chunk256)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 25394099 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg257 : (∀ t : ℝ, 1000000 ≤ t → t < 25630572 → RtT 2 1 1 10 t) ∧ InvT 25630572
  25623262501091465 25623709391701769 ∧
    ((17059296128 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((25630572 : ℕ) : ℝ) ∧ Real.log ((25630572
      : ℕ) : ℝ) ≤ ((17059296708 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg256
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs257 25511339 25503881276248420 25504327344730806 17054633296 17054633861 25630572
      25623262501091465 25623709391701769 17059296128 17059296708 (by norm_num) I0 L0 H0
      (resEqT_spec chunk257)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 25511339 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg258 : (∀ t : ℝ, 1000000 ≤ t → t < 25747449 → RtT 2 1 1 10 t) ∧ InvT 25747449
  25740185037346982 25740632717313419 ∧
    ((17063845831 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((25747449 : ℕ) : ℝ) ∧ Real.log ((25747449
      : ℕ) : ℝ) ≤ ((17063846389 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg257
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs258 25630572 25623262501091465 25623709391701769 17059296128 17059296708 25747449
      25740185037346982 25740632717313419 17063845831 17063846389 (by norm_num) I0 L0 H0
      (resEqT_spec chunk258)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 25630572 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg259 : (∀ t : ℝ, 1000000 ≤ t → t < 25888376 → RtT 2 1 1 10 t) ∧ InvT 25888376
  25882161278041825 25882610104809814 ∧
    ((17069304232 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((25888376 : ℕ) : ℝ) ∧ Real.log ((25888376
      : ℕ) : ℝ) ≤ ((17069305017 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg258
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs259 25747449 25740185037346982 25740632717313419 17063845831 17063846389 25888376
      25882161278041825 25882610104809814 17069304232 17069305017 (by norm_num) I0 L0 H0
      (resEqT_spec chunk259)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 25747449 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg260 : (∀ t : ℝ, 1000000 ≤ t → t < 26042208 → RtT 2 1 1 10 t) ∧ InvT 26042208
  26036067172722045 26036517341215839 ∧
    ((17075228718 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((26042208 : ℕ) : ℝ) ∧ Real.log ((26042208
      : ℕ) : ℝ) ≤ ((17075229614 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg259
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs260 25888376 25882161278041825 25882610104809814 17069304232 17069305017 26042208
      26036067172722045 26036517341215839 17075228718 17075229614 (by norm_num) I0 L0 H0
      (resEqT_spec chunk260)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 25888376 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg261 : (∀ t : ℝ, 1000000 ≤ t → t < 26198144 → RtT 2 1 1 10 t) ∧ InvT 26198144
  26191222020448529 26191673551118909 ∧
    ((17081198668 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((26198144 : ℕ) : ℝ) ∧ Real.log ((26198144
      : ℕ) : ℝ) ≤ ((17081199582 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg260
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs261 26042208 26036067172722045 26036517341215839 17075228718 17075229614 26198144
      26191222020448529 26191673551118909 17081198668 17081199582 (by norm_num) I0 L0 H0
      (resEqT_spec chunk261)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 26042208 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg262 : (∀ t : ℝ, 1000000 ≤ t → t < 26329183 → RtT 2 1 1 10 t) ∧ InvT 26329183
  26322304746643047 26322757245010172 ∧
    ((17086188172 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((26329183 : ℕ) : ℝ) ∧ Real.log ((26329183
      : ℕ) : ℝ) ≤ ((17086188831 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg261
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs262 26198144 26191222020448529 26191673551118909 17081198668 17081199582 26329183
      26322304746643047 26322757245010172 17086188172 17086188831 (by norm_num) I0 L0 H0
      (resEqT_spec chunk262)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 26198144 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg263 : (∀ t : ℝ, 1000000 ≤ t → t < 26471235 → RtT 2 1 1 10 t) ∧ InvT 26471235
  26464962182508261 26465415823373243 ∧
    ((17091568846 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((26471235 : ℕ) : ℝ) ∧ Real.log ((26471235
      : ℕ) : ℝ) ≤ ((17091569611 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg262
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs263 26329183 26322304746643047 26322757245010172 17086188172 17086188831 26471235
      26464962182508261 26465415823373243 17091568846 17091569611 (by norm_num) I0 L0 H0
      (resEqT_spec chunk263)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 26329183 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg264 : (∀ t : ℝ, 1000000 ≤ t → t < 26649002 → RtT 2 1 1 10 t) ∧ InvT 26649002
  26643363832332657 26643819232724672 ∧
    ((17098261685 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((26649002 : ℕ) : ℝ) ∧ Real.log ((26649002
      : ℕ) : ℝ) ≤ ((17098262831 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg263
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs264 26471235 26464962182508261 26465415823373243 17091568846 17091569611 26649002
      26643363832332657 26643819232724672 17098261685 17098262831 (by norm_num) I0 L0 H0
      (resEqT_spec chunk264)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 26471235 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg265 : (∀ t : ℝ, 1000000 ≤ t → t < 26821929 → RtT 2 1 1 10 t) ∧ InvT 26821929
  26815489578924220 26815946629033282 ∧
    ((17104729822 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((26821929 : ℕ) : ℝ) ∧ Real.log ((26821929
      : ℕ) : ℝ) ≤ ((17104730894 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg264
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs265 26649002 26643363832332657 26643819232724672 17098261685 17098262831 26821929
      26815489578924220 26815946629033282 17104729822 17104730894 (by norm_num) I0 L0 H0
      (resEqT_spec chunk265)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 26649002 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg266 : (∀ t : ℝ, 1000000 ≤ t → t < 26988401 → RtT 2 1 1 10 t) ∧ InvT 26988401
  26982529651361755 26982988223519272 ∧
    ((17110917247 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((26988401 : ℕ) : ℝ) ∧ Real.log ((26988401
      : ℕ) : ℝ) ≤ ((17110918234 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg265
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs266 26821929 26815489578924220 26815946629033282 17104729822 17104730894 26988401
      26982529651361755 26982988223519272 17110917247 17110918234 (by norm_num) I0 L0 H0
      (resEqT_spec chunk266)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 26821929 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg267 : (∀ t : ℝ, 1000000 ≤ t → t < 27180736 → RtT 2 1 1 10 t) ∧ InvT 27180736
  27175922219270640 27176382810360974 ∧
    ((17118018404 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((27180736 : ℕ) : ℝ) ∧ Real.log ((27180736
      : ℕ) : ℝ) ≤ ((17118019687 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg266
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs267 26988401 26982529651361755 26982988223519272 17110917247 17110918234 27180736
      27175922219270640 27176382810360974 17118018404 17118019687 (by norm_num) I0 L0 H0
      (resEqT_spec chunk267)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 26988401 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg268 : (∀ t : ℝ, 1000000 ≤ t → t < 27362183 → RtT 2 1 1 10 t) ∧ InvT 27362183
  27355866832194325 27356329191586612 ∧
    ((17124671872 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((27362183 : ℕ) : ℝ) ∧ Real.log ((27362183
      : ℕ) : ℝ) ≤ ((17124672996 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg267
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs268 27180736 27175922219270640 27176382810360974 17118018404 17118019687 27362183
      27355866832194325 27356329191586612 17124671872 17124672996 (by norm_num) I0 L0 H0
      (resEqT_spec chunk268)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 27180736 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg269 : (∀ t : ℝ, 1000000 ≤ t → t < 27528626 → RtT 2 1 1 10 t) ∧ InvT 27528626
  27522347408126687 27522811251402742 ∧
    ((17130736494 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((27528626 : ℕ) : ℝ) ∧ Real.log ((27528626
      : ℕ) : ℝ) ≤ ((17130737439 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg268
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs269 27362183 27355866832194325 27356329191586612 17124671872 17124672996 27528626
      27522347408126687 27522811251402742 17130736494 17130737439 (by norm_num) I0 L0 H0
      (resEqT_spec chunk269)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 27362183 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg270 : (∀ t : ℝ, 1000000 ≤ t → t < 27715729 → RtT 2 1 1 10 t) ∧ InvT 27715729
  27709605181682089 27710070891667226 ∧
    ((17137510057 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((27715729 : ℕ) : ℝ) ∧ Real.log ((27715729
      : ℕ) : ℝ) ≤ ((17137511232 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg269
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs270 27528626 27522347408126687 27522811251402742 17130736494 17130737439 27715729
      27709605181682089 27710070891667226 17137510057 17137511232 (by norm_num) I0 L0 H0
      (resEqT_spec chunk270)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 27528626 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg271 : (∀ t : ℝ, 1000000 ≤ t → t < 27898465 → RtT 2 1 1 10 t) ∧ InvT 27898465
  27892410847906351 27892878330125021 ∧
    ((17144081672 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((27898465 : ℕ) : ℝ) ∧ Real.log ((27898465
      : ℕ) : ℝ) ≤ ((17144082783 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg270
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs271 27715729 27709605181682089 27710070891667226 17137510057 17137511232 27898465
      27892410847906351 27892878330125021 17144081672 17144082783 (by norm_num) I0 L0 H0
      (resEqT_spec chunk271)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 27715729 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg272 : (∀ t : ℝ, 1000000 ≤ t → t < 28095782 → RtT 2 1 1 10 t) ∧ InvT 28095782
  28090258870078837 28090728394430180 ∧
    ((17151129384 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((28095782 : ℕ) : ℝ) ∧ Real.log ((28095782
      : ℕ) : ℝ) ≤ ((17151130647 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg271
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs272 27898465 27892410847906351 27892878330125021 17144081672 17144082783 28095782
      28090258870078837 28090728394430180 17151129384 17151130647 (by norm_num) I0 L0 H0
      (resEqT_spec chunk272)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 27898465 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg273 : (∀ t : ℝ, 1000000 ≤ t → t < 28288289 → RtT 2 1 1 10 t) ∧ InvT 28288289
  28282663400952067 28283134852918422 ∧
    ((17157957869 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((28288289 : ℕ) : ℝ) ∧ Real.log ((28288289
      : ℕ) : ℝ) ≤ ((17157959050 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg272
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs273 28095782 28090258870078837 28090728394430180 17151129384 17151130647 28288289
      28282663400952067 28283134852918422 17157957869 17157959050 (by norm_num) I0 L0 H0
      (resEqT_spec chunk273)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 28095782 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg274 : (∀ t : ℝ, 1000000 ≤ t → t < 28487809 → RtT 2 1 1 10 t) ∧ InvT 28487809
  28481803993034642 28482277493288903 ∧
    ((17164986173 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((28487809 : ℕ) : ℝ) ∧ Real.log ((28487809
      : ℕ) : ℝ) ≤ ((17164987422 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg273
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs274 28288289 28282663400952067 28283134852918422 17157957869 17157959050 28487809
      28481803993034642 28482277493288903 17164986173 17164987422 (by norm_num) I0 L0 H0
      (resEqT_spec chunk274)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 28288289 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg275 : (∀ t : ℝ, 1000000 ≤ t → t < 28692790 → RtT 2 1 1 10 t) ∧ InvT 28692790
  28687842852264045 28688318512507796 ∧
    ((17172155782 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((28692790 : ℕ) : ℝ) ∧ Real.log ((28692790
      : ℕ) : ℝ) ≤ ((17172157081 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg274
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs275 28487809 28481803993034642 28482277493288903 17164986173 17164987422 28692790
      28687842852264045 28688318512507796 17172155782 17172157081 (by norm_num) I0 L0 H0
      (resEqT_spec chunk275)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 28487809 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg276 : (∀ t : ℝ, 1000000 ≤ t → t < 28889651 → RtT 2 1 1 10 t) ∧ InvT 28889651
  28883609230401582 28884086853479027 ∧
    ((17178993399 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((28889651 : ℕ) : ℝ) ∧ Real.log ((28889651
      : ℕ) : ℝ) ≤ ((17178994585 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg275
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs276 28692790 28687842852264045 28688318512507796 17172155782 17172157081 28889651
      28883609230401582 28884086853479027 17178993399 17178994585 (by norm_num) I0 L0 H0
      (resEqT_spec chunk276)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 28692790 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg277 : (∀ t : ℝ, 1000000 ≤ t → t < 29075560 → RtT 2 1 1 10 t) ∧ InvT 29075560
  29068952722248405 29069432084332933 ∧
    ((17185407991 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((29075560 : ℕ) : ℝ) ∧ Real.log ((29075560
      : ℕ) : ℝ) ≤ ((17185409043 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg276
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs277 28889651 28883609230401582 28884086853479027 17178993399 17178994585 29075560
      29068952722248405 29069432084332933 17185407991 17185409043 (by norm_num) I0 L0 H0
      (resEqT_spec chunk277)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 28889651 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg278 : (∀ t : ℝ, 1000000 ≤ t → t < 29237277 → RtT 2 1 1 10 t) ∧ InvT 29237277
  29229644283076144 29230124951776902 ∧
    ((17190954661 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((29237277 : ℕ) : ℝ) ∧ Real.log ((29237277
      : ℕ) : ℝ) ≤ ((17190955461 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg277
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs278 29075560 29068952722248405 29069432084332933 17185407991 17185409043 29237277
      29229644283076144 29230124951776902 17190954661 17190955461 (by norm_num) I0 L0 H0
      (resEqT_spec chunk278)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 29075560 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg279 : (∀ t : ℝ, 1000000 ≤ t → t < 29398203 → RtT 2 1 1 10 t) ∧ InvT 29398203
  29392192823923911 29392674829665323 ∧
    ((17196443705 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((29398203 : ℕ) : ℝ) ∧ Real.log ((29398203
      : ℕ) : ℝ) ≤ ((17196444512 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg278
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs279 29237277 29229644283076144 29230124951776902 17190954661 17190955461 29398203
      29392192823923911 29392674829665323 17196443705 17196444512 (by norm_num) I0 L0 H0
      (resEqT_spec chunk279)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 29237277 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg280 : (∀ t : ℝ, 1000000 ≤ t → t < 29554243 → RtT 2 1 1 10 t) ∧ InvT 29554243
  29547276581781209 29547759793652456 ∧
    ((17201737517 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((29554243 : ℕ) : ℝ) ∧ Real.log ((29554243
      : ℕ) : ℝ) ≤ ((17201738242 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg279
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs280 29398203 29392192823923911 29392674829665323 17196443705 17196444512 29554243
      29547276581781209 29547759793652456 17201737517 17201738242 (by norm_num) I0 L0 H0
      (resEqT_spec chunk280)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 29398203 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg281 : (∀ t : ℝ, 1000000 ≤ t → t < 29707870 → RtT 2 1 1 10 t) ∧ InvT 29707870
  29701220431221085 29701704809063681 ∧
    ((17206922203 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((29707870 : ℕ) : ℝ) ∧ Real.log ((29707870
      : ℕ) : ℝ) ≤ ((17206922907 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg280
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs281 29554243 29547276581781209 29547759793652456 17201737517 17201738242 29707870
      29701220431221085 29701704809063681 17206922203 17206922907 (by norm_num) I0 L0 H0
      (resEqT_spec chunk281)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 29554243 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg282 : (∀ t : ℝ, 1000000 ≤ t → t < 29864917 → RtT 2 1 1 10 t) ∧ InvT 29864917
  29858085015089866 29858570623001767 ∧
    ((17212194637 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((29864917 : ℕ) : ℝ) ∧ Real.log ((29864917
      : ℕ) : ℝ) ≤ ((17212195372 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg281
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs282 29707870 29701220431221085 29701704809063681 17206922203 17206922907 29864917
      29858085015089866 29858570623001767 17212194637 17212195372 (by norm_num) I0 L0 H0
      (resEqT_spec chunk282)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 29707870 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg283 : (∀ t : ℝ, 1000000 ≤ t → t < 30060508 → RtT 2 1 1 10 t) ∧ InvT 30060508
  30055631440334375 30056118936410325 ∧
    ((17218722292 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((30060508 : ℕ) : ℝ) ∧ Real.log ((30060508
      : ℕ) : ℝ) ≤ ((17218723390 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg282
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs283 29864917 29858085015089866 29858570623001767 17212194637 17212195372 30060508
      30055631440334375 30056118936410325 17218722292 17218723390 (by norm_num) I0 L0 H0
      (resEqT_spec chunk283)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 29864917 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg284 : (∀ t : ℝ, 1000000 ≤ t → t < 30239196 → RtT 2 1 1 10 t) ∧ InvT 30239196
  30235011744504332 30235500793160352 ∧
    ((17224649074 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((30239196 : ℕ) : ℝ) ∧ Real.log ((30239196
      : ℕ) : ℝ) ≤ ((17224649971 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg283
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs284 30060508 30055631440334375 30056118936410325 17218722292 17218723390 30239196
      30235011744504332 30235500793160352 17224649074 17224649971 (by norm_num) I0 L0 H0
      (resEqT_spec chunk284)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 30060508 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg285 : (∀ t : ℝ, 1000000 ≤ t → t < 30392938 → RtT 2 1 1 10 t) ∧ InvT 30392938
  30389383983676728 30389874180432738 ∧
    ((17229720500 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((30392938 : ℕ) : ℝ) ∧ Real.log ((30392938
      : ℕ) : ℝ) ≤ ((17229721176 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg284
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs285 30239196 30235011744504332 30235500793160352 17224649074 17224649971 30392938
      30389383983676728 30389874180432738 17229720500 17229721176 (by norm_num) I0 L0 H0
      (resEqT_spec chunk285)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 30239196 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg286 : (∀ t : ℝ, 1000000 ≤ t → t < 30564420 → RtT 2 1 1 10 t) ∧ InvT 30564420
  30560037189454749 30560528806383361 ∧
    ((17235346727 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((30564420 : ℕ) : ℝ) ∧ Real.log ((30564420
      : ℕ) : ℝ) ≤ ((17235347564 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg285
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs286 30392938 30389383983676728 30389874180432738 17229720500 17229721176 30564420
      30560037189454749 30560528806383361 17235346727 17235347564 (by norm_num) I0 L0 H0
      (resEqT_spec chunk286)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 30392938 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg287 : (∀ t : ℝ, 1000000 ≤ t → t < 30701478 → RtT 2 1 1 10 t) ∧ InvT 30701478
  30698592403659445 30699084948188710 ∧
    ((17239821087 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((30701478 : ℕ) : ℝ) ∧ Real.log ((30701478
      : ℕ) : ℝ) ≤ ((17239821625 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg286
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs287 30564420 30560037189454749 30560528806383361 17235346727 17235347564 30701478
      30698592403659445 30699084948188710 17239821087 17239821625 (by norm_num) I0 L0 H0
      (resEqT_spec chunk287)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 30564420 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg288 : (∀ t : ℝ, 1000000 ≤ t → t < 30830850 → RtT 2 1 1 10 t) ∧ InvT 30830850
  30827854782890204 30828348120220388 ∧
    ((17244026127 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((30830850 : ℕ) : ℝ) ∧ Real.log ((30830850
      : ℕ) : ℝ) ≤ ((17244026607 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg287
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs288 30701478 30698592403659445 30699084948188710 17239821087 17239821625 30830850
      30827854782890204 30828348120220388 17244026127 17244026607 (by norm_num) I0 L0 H0
      (resEqT_spec chunk288)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 30701478 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg289 : (∀ t : ℝ, 1000000 ≤ t → t < 30944646 → RtT 2 1 1 10 t) ∧ InvT 30944646
  30941849656430221 30942343608700676 ∧
    ((17247710367 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((30944646 : ℕ) : ℝ) ∧ Real.log ((30944646
      : ℕ) : ℝ) ≤ ((17247710743 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg288
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs289 30830850 30827854782890204 30828348120220388 17244026127 17244026607 30944646
      30941849656430221 30942343608700676 17247710367 17247710743 (by norm_num) I0 L0 H0
      (resEqT_spec chunk289)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 30830850 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg290 : (∀ t : ℝ, 1000000 ≤ t → t < 31093098 → RtT 2 1 1 10 t) ∧ InvT 31093098
  31088181741038481 31088676732900461 ∧
    ((17252496113 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((31093098 : ℕ) : ℝ) ∧ Real.log ((31093098
      : ℕ) : ℝ) ≤ ((17252496736 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg289
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs290 30944646 30941849656430221 30942343608700676 17247710367 17247710743 31093098
      31088181741038481 31088676732900461 17252496113 17252496736 (by norm_num) I0 L0 H0
      (resEqT_spec chunk290)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 30944646 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg291 : (∀ t : ℝ, 1000000 ≤ t → t < 31292380 → RtT 2 1 1 10 t) ∧ InvT 31292380
  31287760235116427 31288257085360726 ∧
    ((17258884656 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((31292380 : ℕ) : ℝ) ∧ Real.log ((31292380
      : ℕ) : ℝ) ≤ ((17258885696 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg290
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs291 31093098 31088181741038481 31088676732900461 17252496113 17252496736 31292380
      31287760235116427 31288257085360726 17258884656 17258885696 (by norm_num) I0 L0 H0
      (resEqT_spec chunk291)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 31093098 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg292 : (∀ t : ℝ, 1000000 ≤ t → t < 31489743 → RtT 2 1 1 10 t) ∧ InvT 31489743
  31483735033472581 31484233679502451 ∧
    ((17265171922 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((31489743 : ℕ) : ℝ) ∧ Real.log ((31489743
      : ℕ) : ℝ) ≤ ((17265172937 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg291
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs292 31292380 31287760235116427 31288257085360726 17258884656 17258885696 31489743
      31483735033472581 31484233679502451 17265171922 17265172937 (by norm_num) I0 L0 H0
      (resEqT_spec chunk292)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 31292380 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg293 : (∀ t : ℝ, 1000000 ≤ t → t < 31701168 → RtT 2 1 1 10 t) ∧ InvT 31701168
  31695895133927865 31696395847826870 ∧
    ((17271863513 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((31701168 : ℕ) : ℝ) ∧ Real.log ((31701168
      : ℕ) : ℝ) ≤ ((17271864655 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg292
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs293 31489743 31483735033472581 31484233679502451 17265171922 17265172937 31701168
      31695895133927865 31696395847826870 17271863513 17271864655 (by norm_num) I0 L0 H0
      (resEqT_spec chunk293)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 31489743 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg294 : (∀ t : ℝ, 1000000 ≤ t → t < 31914670 → RtT 2 1 1 10 t) ∧ InvT 31914670
  31909381452408380 31909884249285534 ∧
    ((17278575767 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((31914670 : ℕ) : ℝ) ∧ Real.log ((31914670
      : ℕ) : ℝ) ≤ ((17278576908 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg293
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs294 31701168 31695895133927865 31696395847826870 17271863513 17271864655 31914670
      31909381452408380 31909884249285534 17278575767 17278576908 (by norm_num) I0 L0 H0
      (resEqT_spec chunk294)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 31701168 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg295 : (∀ t : ℝ, 1000000 ≤ t → t < 32132842 → RtT 2 1 1 10 t) ∧ InvT 32132842
  32127565552327905 32128070507623737 ∧
    ((17285388590 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((32132842 : ℕ) : ℝ) ∧ Real.log ((32132842
      : ℕ) : ℝ) ≤ ((17285389768 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg294
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs295 31914670 31909381452408380 31909884249285534 17278575767 17278576908 32132842
      32127565552327905 32128070507623737 17285388590 17285389768 (by norm_num) I0 L0 H0
      (resEqT_spec chunk295)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 31914670 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg296 : (∀ t : ℝ, 1000000 ≤ t → t < 32349906 → RtT 2 1 1 10 t) ∧ InvT 32349906
  32344555790637515 32345062868088572 ∧
    ((17292121099 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((32349906 : ℕ) : ℝ) ∧ Real.log ((32349906
      : ℕ) : ℝ) ≤ ((17292122251 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg295
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs296 32132842 32127565552327905 32128070507623737 17285388590 17285389768 32349906
      32344555790637515 32345062868088572 17292121099 17292122251 (by norm_num) I0 L0 H0
      (resEqT_spec chunk296)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 32132842 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg297 : (∀ t : ℝ, 1000000 ≤ t → t < 32558232 → RtT 2 1 1 10 t) ∧ InvT 32558232
  32553136532822317 32553645556020167 ∧
    ((17298540274 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((32558232 : ℕ) : ℝ) ∧ Real.log ((32558232
      : ℕ) : ℝ) ≤ ((17298541323 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg296
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs297 32349906 32344555790637515 32345062868088572 17292121099 17292122251 32558232
      32553136532822317 32553645556020167 17298540274 17298541323 (by norm_num) I0 L0 H0
      (resEqT_spec chunk297)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 32349906 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg298 : (∀ t : ℝ, 1000000 ≤ t → t < 32745028 → RtT 2 1 1 10 t) ∧ InvT 32745028
  32740406074729473 32740916652497488 ∧
    ((17304261273 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((32745028 : ℕ) : ℝ) ∧ Real.log ((32745028
      : ℕ) : ℝ) ≤ ((17304262113 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg297
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs298 32558232 32553136532822317 32553645556020167 17298540274 17298541323 32745028
      32740406074729473 32740916652497488 17304261273 17304262113 (by norm_num) I0 L0 H0
      (resEqT_spec chunk298)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 32558232 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg299 : (∀ t : ℝ, 1000000 ≤ t → t < 32950992 → RtT 2 1 1 10 t) ∧ InvT 32950992
  32946121024137312 32946633476744291 ∧
    ((17310531418 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((32950992 : ℕ) : ℝ) ∧ Real.log ((32950992
      : ℕ) : ℝ) ≤ ((17310532435 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg298
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs299 32745028 32740406074729473 32740916652497488 17304261273 17304262113 32950992
      32946121024137312 32946633476744291 17310531418 17310532435 (by norm_num) I0 L0 H0
      (resEqT_spec chunk299)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 32745028 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg300 : (∀ t : ℝ, 1000000 ≤ t → t < 33150342 → RtT 2 1 1 10 t) ∧ InvT 33150342
  33145260602611083 33145774807036130 ∧
    ((17316563122 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((33150342 : ℕ) : ℝ) ∧ Real.log ((33150342
      : ℕ) : ℝ) ≤ ((17316564061 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg299
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs300 32950992 32946121024137312 32946633476744291 17310531418 17310532435 33150342
      33145260602611083 33145774807036130 17316563122 17316564061 (by norm_num) I0 L0 H0
      (resEqT_spec chunk300)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 32950992 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg301 : (∀ t : ℝ, 1000000 ≤ t → t < 33343492 → RtT 2 1 1 10 t) ∧ InvT 33343492
  33339324517032337 33339840359418517 ∧
    ((17322372734 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((33343492 : ℕ) : ℝ) ∧ Real.log ((33343492
      : ℕ) : ℝ) ≤ ((17322373604 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg300
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs301 33150342 33145260602611083 33145774807036130 17316563122 17316564061 33343492
      33339324517032337 33339840359418517 17322372734 17322373604 (by norm_num) I0 L0 H0
      (resEqT_spec chunk301)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 33150342 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg302 : (∀ t : ℝ, 1000000 ≤ t → t < 33497608 → RtT 2 1 1 10 t) ∧ InvT 33497608
  33493929421069021 33494446298205215 ∧
    ((17326984310 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((33497608 : ℕ) : ℝ) ∧ Real.log ((33497608
      : ℕ) : ℝ) ≤ ((17326984873 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg301
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs302 33343492 33339324517032337 33339840359418517 17322372734 17322373604 33497608
      33493929421069021 33494446298205215 17326984310 17326984873 (by norm_num) I0 L0 H0
      (resEqT_spec chunk302)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 33343492 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg303 : (∀ t : ℝ, 1000000 ≤ t → t < 33672718 → RtT 2 1 1 10 t) ∧ InvT 33672718
  33668195225614982 33668713422607131 ∧
    ((17332198157 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((33672718 : ℕ) : ℝ) ∧ Real.log ((33672718
      : ℕ) : ℝ) ≤ ((17332198873 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg302
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs303 33497608 33493929421069021 33494446298205215 17326984310 17326984873 33672718
      33668195225614982 33668713422607131 17332198157 17332198873 (by norm_num) I0 L0 H0
      (resEqT_spec chunk303)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 33497608 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg304 : (∀ t : ℝ, 1000000 ≤ t → t < 33842560 → RtT 2 1 1 10 t) ∧ InvT 33842560
  33839166985153778 33839686433890265 ∧
    ((17337229407 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((33842560 : ℕ) : ℝ) ∧ Real.log ((33842560
      : ℕ) : ℝ) ≤ ((17337230073 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg303
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs304 33672718 33668195225614982 33668713422607131 17332198157 17332198873 33842560
      33839166985153778 33839686433890265 17337229407 17337230073 (by norm_num) I0 L0 H0
      (resEqT_spec chunk304)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 33672718 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg305 : (∀ t : ℝ, 1000000 ≤ t → t < 34000956 → RtT 2 1 1 10 t) ∧ InvT 34000956
  33996297574927218 33996818098072745 ∧
    ((17341898909 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((34000956 : ℕ) : ℝ) ∧ Real.log ((34000956
      : ℕ) : ℝ) ≤ ((17341899493 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg304
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs305 33842560 33839166985153778 33839686433890265 17337229407 17337230073 34000956
      33996297574927218 33996818098072745 17341898909 17341899493 (by norm_num) I0 L0 H0
      (resEqT_spec chunk305)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 33842560 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg306 : (∀ t : ℝ, 1000000 ≤ t → t < 34211987 → RtT 2 1 1 10 t) ∧ InvT 34211987
  34205511964514394 34206034366211020 ∧
    ((17348086147 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((34211987 : ℕ) : ℝ) ∧ Real.log ((34211987
      : ℕ) : ℝ) ≤ ((17348087131 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg305
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs306 34000956 33996297574927218 33996818098072745 17341898909 17341899493 34211987
      34205511964514394 34206034366211020 17348086147 17348087131 (by norm_num) I0 L0 H0
      (resEqT_spec chunk306)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 34000956 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg307 : (∀ t : ℝ, 1000000 ≤ t → t < 34387187 → RtT 2 1 1 10 t) ∧ InvT 34387187
  34378878897889403 34379402604124837 ∧
    ((17353194238 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((34387187 : ℕ) : ℝ) ∧ Real.log ((34387187
      : ℕ) : ℝ) ≤ ((17353194925 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg306
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs307 34211987 34205511964514394 34206034366211020 17348086147 17348087131 34387187
      34378878897889403 34379402604124837 17353194238 17353194925 (by norm_num) I0 L0 H0
      (resEqT_spec chunk307)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 34211987 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg308 : (∀ t : ℝ, 1000000 ≤ t → t < 34532995 → RtT 2 1 1 10 t) ∧ InvT 34532995
  34525669732973424 34526194340321877 ∧
    ((17357425557 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((34532995 : ℕ) : ℝ) ∧ Real.log ((34532995
      : ℕ) : ℝ) ≤ ((17357426043 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg307
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs308 34387187 34378878897889403 34379402604124837 17353194238 17353194925 34532995
      34525669732973424 34526194340321877 17357425557 17357426043 (by norm_num) I0 L0 H0
      (resEqT_spec chunk308)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 34387187 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg309 : (∀ t : ℝ, 1000000 ≤ t → t < 34687504 → RtT 2 1 1 10 t) ∧ InvT 34687504
  34678590401906183 34679116013448183 ∧
    ((17361889799 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((34687504 : ℕ) : ℝ) ∧ Real.log ((34687504
      : ℕ) : ℝ) ≤ ((17361890331 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg308
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs309 34532995 34525669732973424 34526194340321877 17357425557 17357426043 34687504
      34678590401906183 34679116013448183 17361889799 17361890331 (by norm_num) I0 L0 H0
      (resEqT_spec chunk309)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 34532995 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg310 : (∀ t : ℝ, 1000000 ≤ t → t < 34794168 → RtT 2 1 1 10 t) ∧ InvT 34794168
  34785305812668552 34785831903103614 ∧
    ((17364960207 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((34794168 : ℕ) : ℝ) ∧ Real.log ((34794168
      : ℕ) : ℝ) ≤ ((17364960481 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg309
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs310 34687504 34678590401906183 34679116013448183 17361889799 17361890331 34794168
      34785305812668552 34785831903103614 17364960207 17364960481 (by norm_num) I0 L0 H0
      (resEqT_spec chunk310)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 34687504 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg311 : (∀ t : ℝ, 1000000 ≤ t → t < 34905036 → RtT 2 1 1 10 t) ∧ InvT 34905036
  34896486266189383 34897012876954340 ∧
    ((17368141528 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((34905036 : ℕ) : ℝ) ∧ Real.log ((34905036
      : ℕ) : ℝ) ≤ ((17368141822 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg310
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs311 34794168 34785305812668552 34785831903103614 17364960207 17364960481 34905036
      34896486266189383 34897012876954340 17368141528 17368141822 (by norm_num) I0 L0 H0
      (resEqT_spec chunk311)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 34794168 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg312 : (∀ t : ℝ, 1000000 ≤ t → t < 35043446 → RtT 2 1 1 10 t) ∧ InvT 35043446
  35034387164997443 35034914566171292 ∧
    ((17372098949 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((35043446 : ℕ) : ℝ) ∧ Real.log ((35043446
      : ℕ) : ℝ) ≤ ((17372099378 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg311
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs312 34905036 34896486266189383 34897012876954340 17368141528 17368141822 35043446
      35034387164997443 35034914566171292 17372098949 17372099378 (by norm_num) I0 L0 H0
      (resEqT_spec chunk312)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 34905036 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg313 : (∀ t : ℝ, 1000000 ≤ t → t < 35149529 → RtT 2 1 1 10 t) ∧ InvT 35149529
  35140279099204663 35140806963443332 ∧
    ((17375121643 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((35149529 : ℕ) : ℝ) ∧ Real.log ((35149529
      : ℕ) : ℝ) ≤ ((17375121910 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg312
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs313 35043446 35034387164997443 35034914566171292 17372098949 17372099378 35149529
      35140279099204663 35140806963443332 17375121643 17375121910 (by norm_num) I0 L0 H0
      (resEqT_spec chunk313)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 35043446 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg314 : (∀ t : ℝ, 1000000 ≤ t → t < 35262288 → RtT 2 1 1 10 t) ∧ InvT 35262288
  35253696732360930 35254225122990796 ∧
    ((17378324476 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((35262288 : ℕ) : ℝ) ∧ Real.log ((35262288
      : ℕ) : ℝ) ≤ ((17378324769 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg313
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs314 35149529 35140279099204663 35140806963443332 17375121643 17375121910 35262288
      35253696732360930 35254225122990796 17378324476 17378324769 (by norm_num) I0 L0 H0
      (resEqT_spec chunk314)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 35149529 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg315 : (∀ t : ℝ, 1000000 ≤ t → t < 35381308 → RtT 2 1 1 10 t) ∧ InvT 35381308
  35372193362764561 35372722331609280 ∧
    ((17381694057 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((35381308 : ℕ) : ℝ) ∧ Real.log ((35381308
      : ℕ) : ℝ) ≤ ((17381694375 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg314
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs315 35262288 35253696732360930 35254225122990796 17378324476 17378324769 35381308
      35372193362764561 35372722331609280 17381694057 17381694375 (by norm_num) I0 L0 H0
      (resEqT_spec chunk315)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 35262288 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg316 : (∀ t : ℝ, 1000000 ≤ t → t < 35514557 → RtT 2 1 1 10 t) ∧ InvT 35514557
  35505681375112978 35506211070672398 ∧
    ((17385453029 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((35514557 : ℕ) : ℝ) ∧ Real.log ((35514557
      : ℕ) : ℝ) ≤ ((17385453418 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg315
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs316 35381308 35372193362764561 35372722331609280 17381694057 17381694375 35514557
      35505681375112978 35506211070672398 17385453029 17385453418 (by norm_num) I0 L0 H0
      (resEqT_spec chunk316)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 35381308 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg317 : (∀ t : ℝ, 1000000 ≤ t → t < 35641313 → RtT 2 1 1 10 t) ∧ InvT 35641313
  35632468746836155 35632999095880722 ∧
    ((17389015823 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((35641313 : ℕ) : ℝ) ∧ Real.log ((35641313
      : ℕ) : ℝ) ≤ ((17389016178 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg316
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs317 35514557 35505681375112978 35506211070672398 17385453029 17385453418 35641313
      35632468746836155 35632999095880722 17389015823 17389016178 (by norm_num) I0 L0 H0
      (resEqT_spec chunk317)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 35514557 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg318 : (∀ t : ℝ, 1000000 ≤ t → t < 35771156 → RtT 2 1 1 10 t) ∧ InvT 35771156
  35762586627995836 35763117662475210 ∧
    ((17392652247 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((35771156 : ℕ) : ℝ) ∧ Real.log ((35771156
      : ℕ) : ℝ) ≤ ((17392652615 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg317
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs318 35641313 35632468746836155 35632999095880722 17389015823 17389016178 35771156
      35762586627995836 35763117662475210 17392652247 17392652615 (by norm_num) I0 L0 H0
      (resEqT_spec chunk318)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 35641313 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg319 : (∀ t : ℝ, 1000000 ≤ t → t < 35905533 → RtT 2 1 1 10 t) ∧ InvT 35905533
  35896106577005710 35896638338491657 ∧
    ((17396401769 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((35905533 : ℕ) : ℝ) ∧ Real.log ((35905533
      : ℕ) : ℝ) ≤ ((17396402158 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg318
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs319 35771156 35762586627995836 35763117662475210 17392652247 17392652615 35905533
      35896106577005710 35896638338491657 17396401769 17396402158 (by norm_num) I0 L0 H0
      (resEqT_spec chunk319)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 35771156 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg320 : (∀ t : ℝ, 1000000 ≤ t → t < 36011276 → RtT 2 1 1 10 t) ∧ InvT 36011276
  36002424785321775 36002956998564062 ∧
    ((17399342545 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((36011276 : ℕ) : ℝ) ∧ Real.log ((36011276
      : ℕ) : ℝ) ≤ ((17399342797 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg319
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs320 35905533 35896106577005710 35896638338491657 17396401769 17396402158 36011276
      36002424785321775 36002956998564062 17399342545 17399342797 (by norm_num) I0 L0 H0
      (resEqT_spec chunk320)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 35905533 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg321 : (∀ t : ℝ, 1000000 ≤ t → t < 36142485 → RtT 2 1 1 10 t) ∧ InvT 36142485
  36133785799930051 36134318704283976 ∧
    ((17402979417 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((36142485 : ℕ) : ℝ) ∧ Real.log ((36142485
      : ℕ) : ℝ) ≤ ((17402979785 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg320
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs321 36011276 36002424785321775 36002956998564062 17399342545 17399342797 36142485
      36133785799930051 36134318704283976 17402979417 17402979785 (by norm_num) I0 L0 H0
      (resEqT_spec chunk321)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 36011276 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg322 : (∀ t : ℝ, 1000000 ≤ t → t < 36252464 → RtT 2 1 1 10 t) ∧ InvT 36252464
  36243155476867705 36243688864883519 ∧
    ((17406017773 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((36252464 : ℕ) : ℝ) ∧ Real.log ((36252464
      : ℕ) : ℝ) ≤ ((17406018043 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg321
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs322 36142485 36133785799930051 36134318704283976 17402979417 17402979785 36252464
      36243155476867705 36243688864883519 17406017773 17406018043 (by norm_num) I0 L0 H0
      (resEqT_spec chunk322)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 36142485 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg323 : (∀ t : ℝ, 1000000 ≤ t → t < 36400612 → RtT 2 1 1 10 t) ∧ InvT 36400612
  36392202697081818 36392736969897265 ∧
    ((17410095917 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((36400612 : ℕ) : ℝ) ∧ Real.log ((36400612
      : ℕ) : ℝ) ≤ ((17410096376 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg322
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs323 36252464 36243155476867705 36243688864883519 17406017773 17406018043 36400612
      36392202697081818 36392736969897265 17410095917 17410096376 (by norm_num) I0 L0 H0
      (resEqT_spec chunk323)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 36252464 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg324 : (∀ t : ℝ, 1000000 ≤ t → t < 36549056 → RtT 2 1 1 10 t) ∧ InvT 36549056
  36540797402371589 36541332548013609 ∧
    ((17414165693 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((36549056 : ℕ) : ℝ) ∧ Real.log ((36549056
      : ℕ) : ℝ) ≤ ((17414166141 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg323
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs324 36400612 36392202697081818 36392736969897265 17410095917 17410096376 36549056
      36540797402371589 36541332548013609 17414165693 17414166141 (by norm_num) I0 L0 H0
      (resEqT_spec chunk324)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 36400612 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg325 : (∀ t : ℝ, 1000000 ≤ t → t < 36695253 → RtT 2 1 1 10 t) ∧ InvT 36695253
  36686274150166044 36686810136760978 ∧
    ((17418157739 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((36695253 : ℕ) : ℝ) ∧ Real.log ((36695253
      : ℕ) : ℝ) ≤ ((17418158175 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg324
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs325 36549056 36540797402371589 36541332548013609 17414165693 17414166141 36695253
      36686274150166044 36686810136760978 17418157739 17418158175 (by norm_num) I0 L0 H0
      (resEqT_spec chunk325)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 36549056 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg326 : (∀ t : ℝ, 1000000 ≤ t → t < 36813482 → RtT 2 1 1 10 t) ∧ InvT 36813482
  36804885129137760 36805421671192463 ∧
    ((17421374544 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((36813482 : ℕ) : ℝ) ∧ Real.log ((36813482
      : ℕ) : ℝ) ≤ ((17421374845 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg325
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs326 36695253 36686274150166044 36686810136760978 17418157739 17418158175 36813482
      36804885129137760 36805421671192463 17421374544 17421374845 (by norm_num) I0 L0 H0
      (resEqT_spec chunk326)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 36695253 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg327 : (∀ t : ℝ, 1000000 ≤ t → t < 36914690 → RtT 2 1 1 10 t) ∧ InvT 36914690
  36903724119383724 36904261079520744 ∧
    ((17424120014 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((36914690 : ℕ) : ℝ) ∧ Real.log ((36914690
      : ℕ) : ℝ) ≤ ((17424120252 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg326
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs327 36813482 36804885129137760 36805421671192463 17421374544 17421374845 36914690
      36903724119383724 36904261079520744 17424120014 17424120252 (by norm_num) I0 L0 H0
      (resEqT_spec chunk327)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 36813482 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg328 : (∀ t : ℝ, 1000000 ≤ t → t < 36974694 → RtT 2 1 1 10 t) ∧ InvT 36974694
  36964345384203891 36964882487949438 ∧
    ((17425744237 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((36974694 : ℕ) : ℝ) ∧ Real.log ((36974694
      : ℕ) : ℝ) ≤ ((17425744347 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg327
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs328 36914690 36903724119383724 36904261079520744 17424120014 17424120252 36974694
      36964345384203891 36964882487949438 17425744237 17425744347 (by norm_num) I0 L0 H0
      (resEqT_spec chunk328)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 36914690 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg329 : (∀ t : ℝ, 1000000 ≤ t → t < 37063184 → RtT 2 1 1 10 t) ∧ InvT 37063184
  37053449159548691 37053986570960899 ∧
    ((17428134596 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((37063184 : ℕ) : ℝ) ∧ Real.log ((37063184
      : ℕ) : ℝ) ≤ ((17428134788 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg328
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs329 36974694 36964345384203891 36964882487949438 17425744237 17425744347 37063184
      37053449159548691 37053986570960899 17428134596 17428134788 (by norm_num) I0 L0 H0
      (resEqT_spec chunk329)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 36974694 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg330 : (∀ t : ℝ, 1000000 ≤ t → t < 37189378 → RtT 2 1 1 10 t) ∧ InvT 37189378
  37180860884425950 37181398942562556 ∧
    ((17431533572 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((37189378 : ℕ) : ℝ) ∧ Real.log ((37189378
      : ℕ) : ℝ) ≤ ((17431533910 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg329
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs330 37063184 37053449159548691 37053986570960899 17428134596 17428134788 37189378
      37180860884425950 37181398942562556 17431533572 17431533910 (by norm_num) I0 L0 H0
      (resEqT_spec chunk330)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 37063184 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg331 : (∀ t : ℝ, 1000000 ≤ t → t < 37313121 → RtT 2 1 1 10 t) ∧ InvT 37313121
  37303677462271920 37304216118991175 ∧
    ((17434855436 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((37313121 : ℕ) : ℝ) ∧ Real.log ((37313121
      : ℕ) : ℝ) ≤ ((17434855747 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg330
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs331 37189378 37180860884425950 37181398942562556 17431533572 17431533910 37313121
      37303677462271920 37304216118991175 17434855436 17434855747 (by norm_num) I0 L0 H0
      (resEqT_spec chunk331)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 37189378 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg332 : (∀ t : ℝ, 1000000 ≤ t → t < 37426912 → RtT 2 1 1 10 t) ∧ InvT 37426912
  37417536754956068 37418075913954171 ∧
    ((17437900439 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((37426912 : ℕ) : ℝ) ∧ Real.log ((37426912
      : ℕ) : ℝ) ≤ ((17437900713 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg331
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs332 37313121 37303677462271920 37304216118991175 17434855436 17434855747 37426912
      37417536754956068 37418075913954171 17437900439 17437900713 (by norm_num) I0 L0 H0
      (resEqT_spec chunk332)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 37313121 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg333 : (∀ t : ℝ, 1000000 ≤ t → t < 37541576 → RtT 2 1 1 10 t) ∧ InvT 37541576
  37533037906867883 37533577584241526 ∧
    ((17440959432 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((37541576 : ℕ) : ℝ) ∧ Real.log ((37541576
      : ℕ) : ℝ) ≤ ((17440959708 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg332
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs333 37426912 37417536754956068 37418075913954171 17437900439 17437900713 37541576
      37533037906867883 37533577584241526 17440959432 17440959708 (by norm_num) I0 L0 H0
      (resEqT_spec chunk333)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 37426912 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg334 : (∀ t : ℝ, 1000000 ≤ t → t < 37672853 → RtT 2 1 1 10 t) ∧ InvT 37672853
  37664328909356989 37664869248652019 ∧
    ((17444450144 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((37672853 : ℕ) : ℝ) ∧ Real.log ((37672853
      : ℕ) : ℝ) ≤ ((17444450485 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg333
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs334 37541576 37533037906867883 37533577584241526 17440959432 17440959708 37672853
      37664328909356989 37664869248652019 17444450144 17444450485 (by norm_num) I0 L0 H0
      (resEqT_spec chunk334)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 37541576 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg335 : (∀ t : ℝ, 1000000 ≤ t → t < 37806808 → RtT 2 1 1 10 t) ∧ InvT 37806808
  37797443273173214 37797984292092020 ∧
    ((17447999576 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((37806808 : ℕ) : ℝ) ∧ Real.log ((37806808
      : ℕ) : ℝ) ≤ ((17447999927 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg334
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs335 37672853 37664328909356989 37664869248652019 17444450144 17444450485 37806808
      37797443273173214 37797984292092020 17447999576 17447999927 (by norm_num) I0 L0 H0
      (resEqT_spec chunk335)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 37672853 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg336 : (∀ t : ℝ, 1000000 ≤ t → t < 37917944 → RtT 2 1 1 10 t) ∧ InvT 37917944
  37908247156347490 37908788645580362 ∧
    ((17450934890 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((37917944 : ℕ) : ℝ) ∧ Real.log ((37917944
      : ℕ) : ℝ) ≤ ((17450935141 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg335
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs336 37806808 37797443273173214 37797984292092020 17447999576 17447999927 37917944
      37908247156347490 37908788645580362 17450934890 17450935141 (by norm_num) I0 L0 H0
      (resEqT_spec chunk336)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 37806808 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg337 : (∀ t : ℝ, 1000000 ≤ t → t < 38014103 → RtT 2 1 1 10 t) ∧ InvT 38014103
  38004234109357841 38004775949206246 ∧
    ((17453467678 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((38014103 : ℕ) : ℝ) ∧ Real.log ((38014103
      : ℕ) : ℝ) ≤ ((17453467880 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg336
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs337 37917944 37908247156347490 37908788645580362 17450934890 17450935141 38014103
      38004234109357841 38004775949206246 17453467678 17453467880 (by norm_num) I0 L0 H0
      (resEqT_spec chunk337)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 37917944 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg338 : (∀ t : ℝ, 1000000 ≤ t → t < 38119023 → RtT 2 1 1 10 t) ∧ InvT 38119023
  38109870649731323 38110412915547962 ∧
    ((17456223888 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((38119023 : ℕ) : ℝ) ∧ Real.log ((38119023
      : ℕ) : ℝ) ≤ ((17456224122 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg337
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs338 38014103 38004234109357841 38004775949206246 17453467678 17453467880 38119023
      38109870649731323 38110412915547962 17456223888 17456224122 (by norm_num) I0 L0 H0
      (resEqT_spec chunk338)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 38014103 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg339 : (∀ t : ℝ, 1000000 ≤ t → t < 38259285 → RtT 2 1 1 10 t) ∧ InvT 38259285
  38251071103149763 38251614118748789 ∧
    ((17459896645 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((38259285 : ℕ) : ℝ) ∧ Real.log ((38259285
      : ℕ) : ℝ) ≤ ((17459897026 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg338
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs339 38119023 38109870649731323 38110412915547962 17456223888 17456224122 38259285
      38251071103149763 38251614118748789 17459896645 17459897026 (by norm_num) I0 L0 H0
      (resEqT_spec chunk339)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 38119023 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg340 : (∀ t : ℝ, 1000000 ≤ t → t < 38440816 → RtT 2 1 1 10 t) ∧ InvT 38440816
  38432957380769263 38433501636889893 ∧
    ((17464630072 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((38440816 : ℕ) : ℝ) ∧ Real.log ((38440816
      : ℕ) : ℝ) ≤ ((17464630665 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg339
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs340 38259285 38251071103149763 38251614118748789 17459896645 17459897026 38440816
      38432957380769263 38433501636889893 17464630072 17464630665 (by norm_num) I0 L0 H0
      (resEqT_spec chunk340)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 38259285 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg341 : (∀ t : ℝ, 1000000 ≤ t → t < 38620158 → RtT 2 1 1 10 t) ∧ InvT 38620158
  38611818394371711 38612363850990855 ∧
    ((17469284640 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((38620158 : ℕ) : ℝ) ∧ Real.log ((38620158
      : ℕ) : ℝ) ≤ ((17469285212 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg340
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs341 38440816 38432957380769263 38433501636889893 17464630072 17464630665 38620158
      38611818394371711 38612363850990855 17469284640 17469285212 (by norm_num) I0 L0 H0
      (resEqT_spec chunk341)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 38440816 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg342 : (∀ t : ℝ, 1000000 ≤ t → t < 38785585 → RtT 2 1 1 10 t) ∧ InvT 38785585
  38777953709173152 38778500196214421 ∧
    ((17473558968 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((38785585 : ℕ) : ℝ) ∧ Real.log ((38785585
      : ℕ) : ℝ) ≤ ((17473559462 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg341
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs342 38620158 38611818394371711 38612363850990855 17469284640 17469285212 38785585
      38777953709173152 38778500196214421 17473558968 17473559462 (by norm_num) I0 L0 H0
      (resEqT_spec chunk342)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 38620158 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg343 : (∀ t : ℝ, 1000000 ≤ t → t < 39010506 → RtT 2 1 1 10 t) ∧ InvT 39010506
  39003346383656240 39003894748309420 ∧
    ((17479341115 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((39010506 : ℕ) : ℝ) ∧ Real.log ((39010506
      : ℕ) : ℝ) ≤ ((17479341987 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg342
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs343 38785585 38777953709173152 38778500196214421 17473558968 17473559462 39010506
      39003346383656240 39003894748309420 17479341115 17479341987 (by norm_num) I0 L0 H0
      (resEqT_spec chunk343)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 38785585 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg344 : (∀ t : ℝ, 1000000 ≤ t → t < 39230481 → RtT 2 1 1 10 t) ∧ InvT 39230481
  39223847953440852 39224398098052869 ∧
    ((17484964170 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((39230481 : ℕ) : ℝ) ∧ Real.log ((39230481
      : ℕ) : ℝ) ≤ ((17484964985 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg343
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs344 39010506 39003346383656240 39003894748309420 17479341115 17479341987 39230481
      39223847953440852 39224398098052869 17484964170 17484964985 (by norm_num) I0 L0 H0
      (resEqT_spec chunk344)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 39010506 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg345 : (∀ t : ℝ, 1000000 ≤ t → t < 39450078 → RtT 2 1 1 10 t) ∧ InvT 39450078
  39444927238304923 39445479157257995 ∧
    ((17490546180 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((39450078 : ℕ) : ℝ) ∧ Real.log ((39450078
      : ℕ) : ℝ) ≤ ((17490546982 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg344
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs345 39230481 39223847953440852 39224398098052869 17484964170 17484964985 39450078
      39444927238304923 39445479157257995 17490546180 17490546982 (by norm_num) I0 L0 H0
      (resEqT_spec chunk345)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 39230481 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg346 : (∀ t : ℝ, 1000000 ≤ t → t < 39642018 → RtT 2 1 1 10 t) ∧ InvT 39642018
  39638066566800157 39638619841073958 ∧
    ((17495399863 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((39642018 : ℕ) : ℝ) ∧ Real.log ((39642018
      : ℕ) : ℝ) ≤ ((17495400487 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg345
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs346 39450078 39444927238304923 39445479157257995 17490546180 17490546982 39642018
      39638066566800157 39638619841073958 17495399863 17495400487 (by norm_num) I0 L0 H0
      (resEqT_spec chunk346)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 39450078 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg347 : (∀ t : ℝ, 1000000 ≤ t → t < 39804952 → RtT 2 1 1 10 t) ∧ InvT 39804952
  39800879883108865 39801434117479948 ∧
    ((17499501657 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((39804952 : ℕ) : ℝ) ∧ Real.log ((39804952
      : ℕ) : ℝ) ≤ ((17499502113 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg346
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs347 39642018 39638066566800157 39638619841073958 17495399863 17495400487 39804952
      39800879883108865 39801434117479948 17499501657 17499502113 (by norm_num) I0 L0 H0
      (resEqT_spec chunk347)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 39642018 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg348 : (∀ t : ℝ, 1000000 ≤ t → t < 40000920 → RtT 2 1 1 10 t) ∧ InvT 40000920
  39995483507573891 39996039121764449 ∧
    ((17504412690 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((40000920 : ℕ) : ℝ) ∧ Real.log ((40000920
      : ℕ) : ℝ) ≤ ((17504413330 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg347
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs348 39804952 39800879883108865 39801434117479948 17499501657 17499502113 40000920
      39995483507573891 39996039121764449 17504412690 17504413330 (by norm_num) I0 L0 H0
      (resEqT_spec chunk348)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 39804952 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg349 : (∀ t : ℝ, 1000000 ≤ t → t < 40227012 → RtT 2 1 1 10 t) ∧ InvT 40227012
  40221150819296657 40221708260062164 ∧
    ((17510048857 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((40227012 : ℕ) : ℝ) ∧ Real.log ((40227012
      : ℕ) : ℝ) ≤ ((17510049680 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg348
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs349 40000920 39995483507573891 39996039121764449 17504412690 17504413330 40227012
      40221150819296657 40221708260062164 17510048857 17510049680 (by norm_num) I0 L0 H0
      (resEqT_spec chunk349)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 40000920 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg350 : (∀ t : ℝ, 1000000 ≤ t → t < 40423570 → RtT 2 1 1 10 t) ∧ InvT 40423570
  40418953590516085 40419512433433876 ∧
    ((17514923273 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((40423570 : ℕ) : ℝ) ∧ Real.log ((40423570
      : ℕ) : ℝ) ≤ ((17514923902 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg349
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs350 40227012 40221150819296657 40221708260062164 17510048857 17510049680 40423570
      40418953590516085 40419512433433876 17514923273 17514923902 (by norm_num) I0 L0 H0
      (resEqT_spec chunk350)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 40227012 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg351 : (∀ t : ℝ, 1000000 ≤ t → t < 40627618 → RtT 2 1 1 10 t) ∧ InvT 40627618
  40621769759653484 40622330072301055 ∧
    ((17519958306 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((40627618 : ℕ) : ℝ) ∧ Real.log ((40627618
      : ℕ) : ℝ) ≤ ((17519958970 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg350
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs351 40423570 40418953590516085 40419512433433876 17514923273 17514923902 40627618
      40621769759653484 40622330072301055 17519958306 17519958970 (by norm_num) I0 L0 H0
      (resEqT_spec chunk351)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 40423570 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg352 : (∀ t : ℝ, 1000000 ≤ t → t < 40834426 → RtT 2 1 1 10 t) ∧ InvT 40834426
  40830462048695905 40831023908146722 ∧
    ((17525035717 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((40834426 : ℕ) : ℝ) ∧ Real.log ((40834426
      : ℕ) : ℝ) ≤ ((17525036401 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg351
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs352 40627618 40621769759653484 40622330072301055 17519958306 17519958970 40834426
      40830462048695905 40831023908146722 17525035717 17525036401 (by norm_num) I0 L0 H0
      (resEqT_spec chunk352)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 40627618 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg353 : (∀ t : ℝ, 1000000 ≤ t → t < 41029098 → RtT 2 1 1 10 t) ∧ InvT 41029098
  41024121905297897 41024685104347337 ∧
    ((17529791777 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((41029098 : ℕ) : ℝ) ∧ Real.log ((41029098
      : ℕ) : ℝ) ≤ ((17529792382 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg352
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs353 40834426 40830462048695905 40831023908146722 17525035717 17525036401 41029098
      41024121905297897 41024685104347337 17529791777 17529792382 (by norm_num) I0 L0 H0
      (resEqT_spec chunk353)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 40834426 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg354 : (∀ t : ℝ, 1000000 ≤ t → t < 41233288 → RtT 2 1 1 10 t) ∧ InvT 41233288
  41228337157607002 41228901810825435 ∧
    ((17534756127 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((41233288 : ℕ) : ℝ) ∧ Real.log ((41233288
      : ℕ) : ℝ) ≤ ((17534756773 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg353
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs354 41029098 41024121905297897 41024685104347337 17529791777 17529792382 41233288
      41228337157607002 41228901810825435 17534756127 17534756773 (by norm_num) I0 L0 H0
      (resEqT_spec chunk354)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 41029098 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg355 : (∀ t : ℝ, 1000000 ≤ t → t < 41457208 → RtT 2 1 1 10 t) ∧ InvT 41457208
  41451711101337972 41452277488762714 ∧
    ((17540171936 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((41457208 : ℕ) : ℝ) ∧ Real.log ((41457208
      : ℕ) : ℝ) ≤ ((17540172702 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg354
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs355 41233288 41228337157607002 41228901810825435 17534756127 17534756773 41457208
      41451711101337972 41452277488762714 17540171936 17540172702 (by norm_num) I0 L0 H0
      (resEqT_spec chunk355)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 41233288 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg356 : (∀ t : ℝ, 1000000 ≤ t → t < 41690312 → RtT 2 1 1 10 t) ∧ InvT 41690312
  41683189789025929 41683758034748769 ∧
    ((17545778926 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((41690312 : ℕ) : ℝ) ∧ Real.log ((41690312
      : ℕ) : ℝ) ≤ ((17545779739 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg355
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs356 41457208 41451711101337972 41452277488762714 17540171936 17540172702 41690312
      41683189789025929 41683758034748769 17545778926 17545779739 (by norm_num) I0 L0 H0
      (resEqT_spec chunk356)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 41457208 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg357 : (∀ t : ℝ, 1000000 ≤ t → t < 41935063 → RtT 2 1 1 10 t) ∧ InvT 41935063
  41928309014203265 41928879311675914 ∧
    ((17551632421 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((41935063 : ℕ) : ℝ) ∧ Real.log ((41935063
      : ℕ) : ℝ) ≤ ((17551633303 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg356
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs357 41690312 41683189789025929 41683758034748769 17545778926 17545779739 41935063
      41928309014203265 41928879311675914 17551632421 17551633303 (by norm_num) I0 L0 H0
      (resEqT_spec chunk357)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 41690312 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg358 : (∀ t : ℝ, 1000000 ≤ t → t < 42140335 → RtT 2 1 1 10 t) ∧ InvT 42140335
  42132374565915927 42132946292637452 ∧
    ((17556515605 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((42140335 : ℕ) : ℝ) ∧ Real.log ((42140335
      : ℕ) : ℝ) ≤ ((17556516225 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg357
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs358 41935063 41928309014203265 41928879311675914 17551632421 17551633303 42140335
      42132374565915927 42132946292637452 17556515605 17556516225 (by norm_num) I0 L0 H0
      (resEqT_spec chunk358)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 41935063 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg359 : (∀ t : ℝ, 1000000 ≤ t → t < 42373986 → RtT 2 1 1 10 t) ∧ InvT 42373986
  42367931372791793 42368504966465168 ∧
    ((17562044795 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((42373986 : ℕ) : ℝ) ∧ Real.log ((42373986
      : ℕ) : ℝ) ≤ ((17562045595 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg358
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs359 42140335 42132374565915927 42132946292637452 17556515605 17556516225 42373986
      42367931372791793 42368504966465168 17562044795 17562045595 (by norm_num) I0 L0 H0
      (resEqT_spec chunk359)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 42140335 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
