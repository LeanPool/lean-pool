/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0600
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0616
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0632
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0648
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0664
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0680
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0696
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0712
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage04

/-! Sieve estimates for checkpoints 600 through 719. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg600 : (∀ t : ℝ, 1000000 ≤ t → t < 107689468 → RtT 2 1 1 10 t) ∧ InvT 107689468
  107680755321831388 107681683818950529 ∧
    ((18494762168 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((107689468 : ℕ) : ℝ) ∧ Real.log
      ((107689468 : ℕ) : ℝ) ≤ ((18494762520 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg599
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs600 107305500 107295418059068262 107296344689647133 18491190290 18491190640 107689468
      107680755321831388 107681683818950529 18494762168 18494762520 (by norm_num) I0 L0 H0
      (resEqT_spec chunk600)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 107305500 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg601 : (∀ t : ℝ, 1000000 ≤ t → t < 108060374 → RtT 2 1 1 10 t) ∧ InvT 108060374
  108049999700488063 108050929922876024 ∧
    ((18498200482 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((108060374 : ℕ) : ℝ) ∧ Real.log
      ((108060374 : ℕ) : ℝ) ≤ ((18498200815 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg600
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs601 107689468 107680755321831388 107681683818950529 18494762168 18494762520 108060374
      108049999700488063 108050929922876024 18498200482 18498200815 (by norm_num) I0 L0 H0
      (resEqT_spec chunk601)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 107689468 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg602 : (∀ t : ℝ, 1000000 ≤ t → t < 108433932 → RtT 2 1 1 10 t) ∧ InvT 108433932
  108426176388466445 108427108386087238 ∧
    ((18501651456 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((108433932 : ℕ) : ℝ) ∧ Real.log
      ((108433932 : ℕ) : ℝ) ≤ ((18501651787 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg601
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs602 108060374 108049999700488063 108050929922876024 18498200482 18498200815 108433932
      108426176388466445 108427108386087238 18501651456 18501651787 (by norm_num) I0 L0 H0
      (resEqT_spec chunk602)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 108060374 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg603 : (∀ t : ℝ, 1000000 ≤ t → t < 108703606 → RtT 2 1 1 10 t) ∧ InvT 108703606
  108696632642517238 108697565552935906 ∧
    ((18504135428 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((108703606 : ℕ) : ℝ) ∧ Real.log
      ((108703606 : ℕ) : ℝ) ≤ ((18504135625 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg602
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs603 108433932 108426176388466445 108427108386087238 18501651456 18501651787 108703606
      108696632642517238 108697565552935906 18504135428 18504135625 (by norm_num) I0 L0 H0
      (resEqT_spec chunk603)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 108433932 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg604 : (∀ t : ℝ, 1000000 ≤ t → t < 108985048 → RtT 2 1 1 10 t) ∧ InvT 108985048
  108977674067407137 108978607963708156 ∧
    ((18506721154 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((108985048 : ℕ) : ℝ) ∧ Real.log
      ((108985048 : ℕ) : ℝ) ≤ ((18506721358 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg603
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs604 108703606 108696632642517238 108697565552935906 18504135428 18504135625 108985048
      108977674067407137 108978607963708156 18506721154 18506721358 (by norm_num) I0 L0 H0
      (resEqT_spec chunk604)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 108703606 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg605 : (∀ t : ℝ, 1000000 ≤ t → t < 109282602 → RtT 2 1 1 10 t) ∧ InvT 109282602
  109276023905094532 109276958904149267 ∧
    ((18509447653 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((109282602 : ℕ) : ℝ) ∧ Real.log
      ((109282602 : ℕ) : ℝ) ≤ ((18509447873 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg604
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs605 108985048 108977674067407137 108978607963708156 18506721154 18506721358 109282602
      109276023905094532 109276958904149267 18509447653 18509447873 (by norm_num) I0 L0 H0
      (resEqT_spec chunk605)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 108985048 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg606 : (∀ t : ℝ, 1000000 ≤ t → t < 109558978 → RtT 2 1 1 10 t) ∧ InvT 109558978
  109552684576504557 109553620527503182 ∧
    ((18511973474 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((109558978 : ℕ) : ℝ) ∧ Real.log
      ((109558978 : ℕ) : ℝ) ≤ ((18511973672 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg605
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs606 109282602 109276023905094532 109276958904149267 18509447653 18509447873 109558978
      109552684576504557 109553620527503182 18511973474 18511973672 (by norm_num) I0 L0 H0
      (resEqT_spec chunk606)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 109282602 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg607 : (∀ t : ℝ, 1000000 ≤ t → t < 109810636 → RtT 2 1 1 10 t) ∧ InvT 109810636
  109804666286658737 109805603021198384 ∧
    ((18514267863 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((109810636 : ℕ) : ℝ) ∧ Real.log
      ((109810636 : ℕ) : ℝ) ≤ ((18514268034 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg606
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs607 109558978 109552684576504557 109553620527503182 18511973474 18511973672 109810636
      109804666286658737 109805603021198384 18514267863 18514268034 (by norm_num) I0 L0 H0
      (resEqT_spec chunk607)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 109558978 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg608 : (∀ t : ℝ, 1000000 ≤ t → t < 110031750 → RtT 2 1 1 10 t) ∧ InvT 110031750
  110026867791173360 110027805132735468 ∧
    ((18516279446 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((110031750 : ℕ) : ℝ) ∧ Real.log
      ((110031750 : ℕ) : ℝ) ≤ ((18516279590 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg607
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs608 109810636 109804666286658737 109805603021198384 18514267863 18514268034 110031750
      110026867791173360 110027805132735468 18516279446 18516279590 (by norm_num) I0 L0 H0
      (resEqT_spec chunk608)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 109810636 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg609 : (∀ t : ℝ, 1000000 ≤ t → t < 110201410 → RtT 2 1 1 10 t) ∧ InvT 110201410
  110196243001006494 110197180701112328 ∧
    ((18517820196 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((110201410 : ℕ) : ℝ) ∧ Real.log
      ((110201410 : ℕ) : ℝ) ≤ ((18517820302 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg608
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs609 110031750 110026867791173360 110027805132735468 18516279446 18516279590 110201410
      110196243001006494 110197180701112328 18517820196 18517820302 (by norm_num) I0 L0 H0
      (resEqT_spec chunk609)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 110031750 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg610 : (∀ t : ℝ, 1000000 ≤ t → t < 110463546 → RtT 2 1 1 10 t) ∧ InvT 110463546
  110456768064037471 110457706619579285 ∧
    ((18520196029 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((110463546 : ℕ) : ℝ) ∧ Real.log
      ((110463546 : ℕ) : ℝ) ≤ ((18520196217 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg609
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs610 110201410 110196243001006494 110197180701112328 18517820196 18517820302 110463546
      110456768064037471 110457706619579285 18520196029 18520196217 (by norm_num) I0 L0 H0
      (resEqT_spec chunk610)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 110201410 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg611 : (∀ t : ℝ, 1000000 ≤ t → t < 110763048 → RtT 2 1 1 10 t) ∧ InvT 110763048
  110756186985657221 110757126640056687 ∧
    ((18522903662 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((110763048 : ℕ) : ℝ) ∧ Real.log
      ((110763048 : ℕ) : ℝ) ≤ ((18522903888 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg610
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs611 110463546 110456768064037471 110457706619579285 18520196029 18520196217 110763048
      110756186985657221 110757126640056687 18522903662 18522903888 (by norm_num) I0 L0 H0
      (resEqT_spec chunk611)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 110463546 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg612 : (∀ t : ℝ, 1000000 ≤ t → t < 111055278 → RtT 2 1 1 10 t) ∧ InvT 111055278
  111048591368415591 111049532067601557 ∧
    ((18525538525 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((111055278 : ℕ) : ℝ) ∧ Real.log
      ((111055278 : ℕ) : ℝ) ≤ ((18525538743 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg611
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs612 110763048 110756186985657221 110757126640056687 18522903662 18522903888 111055278
      111048591368415591 111049532067601557 18525538525 18525538743 (by norm_num) I0 L0 H0
      (resEqT_spec chunk612)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 110763048 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg613 : (∀ t : ℝ, 1000000 ≤ t → t < 111351942 → RtT 2 1 1 10 t) ∧ InvT 111351942
  111344057412711628 111344999182916999 ∧
    ((18528206285 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((111351942 : ℕ) : ℝ) ∧ Real.log
      ((111351942 : ℕ) : ℝ) ≤ ((18528206501 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg612
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs613 111055278 111048591368415591 111049532067601557 18525538525 18525538743 111351942
      111344057412711628 111344999182916999 18528206285 18528206501 (by norm_num) I0 L0 H0
      (resEqT_spec chunk613)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 111055278 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg614 : (∀ t : ℝ, 1000000 ≤ t → t < 111705660 → RtT 2 1 1 10 t) ∧ InvT 111705660
  111695937420582946 111696880716111437 ∧
    ((18531377787 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((111705660 : ℕ) : ℝ) ∧ Real.log
      ((111705660 : ℕ) : ℝ) ≤ ((18531378078 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg613
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs614 111351942 111344057412711628 111344999182916999 18528206285 18528206501 111705660
      111695937420582946 111696880716111437 18531377787 18531378078 (by norm_num) I0 L0 H0
      (resEqT_spec chunk614)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 111351942 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg615 : (∀ t : ℝ, 1000000 ≤ t → t < 112065670 → RtT 2 1 1 10 t) ∧ InvT 112065670
  112056736766718894 112057681634198506 ∧
    ((18534595445 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((112065670 : ℕ) : ℝ) ∧ Real.log
      ((112065670 : ℕ) : ℝ) ≤ ((18534595746 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg614
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs615 111705660 111695937420582946 111696880716111437 18531377787 18531378078 112065670
      112056736766718894 112057681634198506 18534595445 18534595746 (by norm_num) I0 L0 H0
      (resEqT_spec chunk615)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 111705660 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg616 : (∀ t : ℝ, 1000000 ≤ t → t < 112365496 → RtT 2 1 1 10 t) ∧ InvT 112365496
  112358297209913553 112359243170466988 ∧
    ((18537267365 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((112365496 : ℕ) : ℝ) ∧ Real.log
      ((112365496 : ℕ) : ℝ) ≤ ((18537267581 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg615
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs616 112065670 112056736766718894 112057681634198506 18534595445 18534595746 112365496
      112358297209913553 112359243170466988 18537267365 18537267581 (by norm_num) I0 L0 H0
      (resEqT_spec chunk616)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 112065670 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg617 : (∀ t : ℝ, 1000000 ≤ t → t < 112699618 → RtT 2 1 1 10 t) ∧ InvT 112699618
  112691178455341562 112692125756556328 ∧
    ((18540236457 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((112699618 : ℕ) : ℝ) ∧ Real.log
      ((112699618 : ℕ) : ℝ) ≤ ((18540236720 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg616
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs617 112365496 112358297209913553 112359243170466988 18537267365 18537267581 112699618
      112691178455341562 112692125756556328 18540236457 18540236720 (by norm_num) I0 L0 H0
      (resEqT_spec chunk617)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 112365496 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg618 : (∀ t : ℝ, 1000000 ≤ t → t < 113018376 → RtT 2 1 1 10 t) ∧ InvT 113018376
  113010465004189280 113011413525497212 ∧
    ((18543060863 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((113018376 : ℕ) : ℝ) ∧ Real.log
      ((113018376 : ℕ) : ℝ) ≤ ((18543061102 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg617
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs618 112699618 112691178455341562 112692125756556328 18540236457 18540236720 113018376
      113010465004189280 113011413525497212 18543060863 18543061102 (by norm_num) I0 L0 H0
      (resEqT_spec chunk618)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 112699618 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg619 : (∀ t : ℝ, 1000000 ≤ t → t < 113304772 → RtT 2 1 1 10 t) ∧ InvT 113304772
  113297419354624380 113298368864327878 ∧
    ((18545591743 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((113304772 : ℕ) : ℝ) ∧ Real.log
      ((113304772 : ℕ) : ℝ) ≤ ((18545591943 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg618
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs619 113018376 113010465004189280 113011413525497212 18543060863 18543061102 113304772
      113297419354624380 113298368864327878 18545591743 18545591943 (by norm_num) I0 L0 H0
      (resEqT_spec chunk619)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 113018376 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg620 : (∀ t : ℝ, 1000000 ≤ t → t < 113604706 → RtT 2 1 1 10 t) ∧ InvT 113604706
  113596265177686306 113597215756107851 ∧
    ((18548235382 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((113604706 : ℕ) : ℝ) ∧ Real.log
      ((113604706 : ℕ) : ℝ) ≤ ((18548235596 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg619
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs620 113304772 113297419354624380 113298368864327878 18545591743 18545591943 113604706
      113596265177686306 113597215756107851 18548235382 18548235596 (by norm_num) I0 L0 H0
      (resEqT_spec chunk620)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 113304772 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg621 : (∀ t : ℝ, 1000000 ≤ t → t < 113981710 → RtT 2 1 1 10 t) ∧ InvT 113981710
  113972103770016329 113973056035073978 ∧
    ((18551548397 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((113981710 : ℕ) : ℝ) ∧ Real.log
      ((113981710 : ℕ) : ℝ) ≤ ((18551548712 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg620
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs621 113604706 113596265177686306 113597215756107851 18548235382 18548235596 113981710
      113972103770016329 113973056035073978 18551548397 18551548712 (by norm_num) I0 L0 H0
      (resEqT_spec chunk621)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 113604706 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg622 : (∀ t : ℝ, 1000000 ≤ t → t < 114389838 → RtT 2 1 1 10 t) ∧ InvT 114389838
  114380517522539580 114381471762729679 ∧
    ((18555122626 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((114389838 : ℕ) : ℝ) ∧ Real.log
      ((114389838 : ℕ) : ℝ) ≤ ((18555122982 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg621
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs622 113981710 113972103770016329 113973056035073978 18551548397 18551548712 114389838
      114380517522539580 114381471762729679 18555122626 18555122982 (by norm_num) I0 L0 H0
      (resEqT_spec chunk622)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 113981710 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg623 : (∀ t : ℝ, 1000000 ≤ t → t < 114789410 → RtT 2 1 1 10 t) ∧ InvT 114789410
  114777466627535629 114778422739991100 ∧
    ((18558609620 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((114789410 : ℕ) : ℝ) ∧ Real.log
      ((114789410 : ℕ) : ℝ) ≤ ((18558609960 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg622
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs623 114389838 114380517522539580 114381471762729679 18555122626 18555122982 114789410
      114777466627535629 114778422739991100 18558609620 18558609960 (by norm_num) I0 L0 H0
      (resEqT_spec chunk623)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 114389838 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg624 : (∀ t : ℝ, 1000000 ≤ t → t < 115182756 → RtT 2 1 1 10 t) ∧ InvT 115182756
  115170777417168766 115171735346843638 ∧
    ((18562030443 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((115182756 : ℕ) : ℝ) ∧ Real.log
      ((115182756 : ℕ) : ℝ) ≤ ((18562030771 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg623
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs624 114789410 114777466627535629 114778422739991100 18558609620 18558609960 115182756
      115170777417168766 115171735346843638 18562030443 18562030771 (by norm_num) I0 L0 H0
      (resEqT_spec chunk624)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 114789410 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg625 : (∀ t : ℝ, 1000000 ≤ t → t < 115557978 → RtT 2 1 1 10 t) ∧ InvT 115557978
  115545224081467990 115546183658688973 ∧
    ((18565282784 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((115557978 : ℕ) : ℝ) ∧ Real.log
      ((115557978 : ℕ) : ℝ) ≤ ((18565283084 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg624
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs625 115182756 115170777417168766 115171735346843638 18562030443 18562030771 115557978
      115545224081467990 115546183658688973 18565282784 18565283084 (by norm_num) I0 L0 H0
      (resEqT_spec chunk625)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 115182756 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg626 : (∀ t : ℝ, 1000000 ≤ t → t < 115924483 → RtT 2 1 1 10 t) ∧ InvT 115924483
  115912531621167470 115913492770127307 ∧
    ((18568449382 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((115924483 : ℕ) : ℝ) ∧ Real.log
      ((115924483 : ℕ) : ℝ) ≤ ((18568449674 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg625
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs626 115557978 115545224081467990 115546183658688973 18565282784 18565283084 115924483
      115912531621167470 115913492770127307 18568449382 18568449674 (by norm_num) I0 L0 H0
      (resEqT_spec chunk626)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 115557978 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg627 : (∀ t : ℝ, 1000000 ≤ t → t < 116325911 → RtT 2 1 1 10 t) ∧ InvT 116325911
  116314964841861885 116315927916698827 ∧
    ((18571906216 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((116325911 : ℕ) : ℝ) ∧ Real.log
      ((116325911 : ℕ) : ℝ) ≤ ((18571906559 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg626
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs627 115924483 115912531621167470 115913492770127307 18568449382 18568449674 116325911
      116314964841861885 116315927916698827 18571906216 18571906559 (by norm_num) I0 L0 H0
      (resEqT_spec chunk627)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 115924483 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg628 : (∀ t : ℝ, 1000000 ≤ t → t < 116727732 → RtT 2 1 1 10 t) ∧ InvT 116727732
  116718085940357702 116719050891677244 ∧
    ((18575354536 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((116727732 : ℕ) : ℝ) ∧ Real.log
      ((116727732 : ℕ) : ℝ) ≤ ((18575354868 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg627
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs628 116325911 116314964841861885 116315927916698827 18571906216 18571906559 116727732
      116718085940357702 116719050891677244 18575354536 18575354868 (by norm_num) I0 L0 H0
      (resEqT_spec chunk628)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 116325911 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg629 : (∀ t : ℝ, 1000000 ≤ t → t < 117138030 → RtT 2 1 1 10 t) ∧ InvT 117138030
  117127208720819365 117128175658294140 ∧
    ((18578863362 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((117138030 : ℕ) : ℝ) ∧ Real.log
      ((117138030 : ℕ) : ℝ) ≤ ((18578863718 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg628
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs629 116727732 116718085940357702 116719050891677244 18575354536 18575354868 117138030
      117127208720819365 117128175658294140 18578863362 18578863718 (by norm_num) I0 L0 H0
      (resEqT_spec chunk629)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 116727732 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg630 : (∀ t : ℝ, 1000000 ≤ t → t < 117547685 → RtT 2 1 1 10 t) ∧ InvT 117547685
  117535962524736291 117536931437265309 ∧
    ((18582354465 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((117547685 : ℕ) : ℝ) ∧ Real.log
      ((117547685 : ℕ) : ℝ) ≤ ((18582354816 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg629
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs630 117138030 117127208720819365 117128175658294140 18578863362 18578863718 117547685
      117535962524736291 117536931437265309 18582354465 18582354816 (by norm_num) I0 L0 H0
      (resEqT_spec chunk630)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 117138030 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg631 : (∀ t : ℝ, 1000000 ≤ t → t < 117951516 → RtT 2 1 1 10 t) ∧ InvT 117951516
  117941243006096186 117942213842803954 ∧
    ((18585784051 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((117951516 : ℕ) : ℝ) ∧ Real.log
      ((117951516 : ℕ) : ℝ) ≤ ((18585784387 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg630
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs631 117547685 117535962524736291 117536931437265309 18582354465 18582354816 117951516
      117941243006096186 117942213842803954 18585784051 18585784387 (by norm_num) I0 L0 H0
      (resEqT_spec chunk631)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 117547685 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg632 : (∀ t : ℝ, 1000000 ≤ t → t < 118356309 → RtT 2 1 1 10 t) ∧ InvT 118356309
  118344293284172573 118345266079951273 ∧
    ((18589210033 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((118356309 : ℕ) : ℝ) ∧ Real.log
      ((118356309 : ℕ) : ℝ) ≤ ((18589210370 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg631
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs632 117951516 117941243006096186 117942213842803954 18585784051 18585784387 118356309
      118344293284172573 118345266079951273 18589210033 18589210370 (by norm_num) I0 L0 H0
      (resEqT_spec chunk632)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 117951516 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg633 : (∀ t : ℝ, 1000000 ≤ t → t < 118759950 → RtT 2 1 1 10 t) ∧ InvT 118759950
  118749127955385410 118750102706748729 ∧
    ((18592614618 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((118759950 : ℕ) : ℝ) ∧ Real.log
      ((118759950 : ℕ) : ℝ) ≤ ((18592614955 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg632
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs633 118356309 118344293284172573 118345266079951273 18589210033 18589210370 118759950
      118749127955385410 118750102706748729 18592614618 18592614955 (by norm_num) I0 L0 H0
      (resEqT_spec chunk633)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 118356309 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg634 : (∀ t : ℝ, 1000000 ≤ t → t < 119127553 → RtT 2 1 1 10 t) ∧ InvT 119127553
  119113516982109180 119114493265622647 ∧
    ((18595705214 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((119127553 : ℕ) : ℝ) ∧ Real.log
      ((119127553 : ℕ) : ℝ) ≤ ((18595705487 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg633
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs634 118759950 118749127955385410 118750102706748729 18592614618 18592614955 119127553
      119113516982109180 119114493265622647 18595705214 18595705487 (by norm_num) I0 L0 H0
      (resEqT_spec chunk634)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 118759950 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg635 : (∀ t : ℝ, 1000000 ≤ t → t < 119408298 → RtT 2 1 1 10 t) ∧ InvT 119408298
  119393790225619280 119394767398956891 ∧
    ((18598059167 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((119408298 : ℕ) : ℝ) ∧ Real.log
      ((119408298 : ℕ) : ℝ) ≤ ((18598059343 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg634
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs635 119127553 119113516982109180 119114493265622647 18595705214 18595705487 119408298
      119393790225619280 119394767398956891 18598059167 18598059343 (by norm_num) I0 L0 H0
      (resEqT_spec chunk635)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 119127553 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg636 : (∀ t : ℝ, 1000000 ≤ t → t < 119701373 → RtT 2 1 1 10 t) ∧ InvT 119701373
  119686412273876663 119687390413862500 ∧
    ((18600510545 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((119701373 : ℕ) : ℝ) ∧ Real.log
      ((119701373 : ℕ) : ℝ) ≤ ((18600510736 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg635
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs636 119408298 119393790225619280 119394767398956891 18598059167 18598059343 119701373
      119686412273876663 119687390413862500 18600510545 18600510736 (by norm_num) I0 L0 H0
      (resEqT_spec chunk636)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 119408298 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg637 : (∀ t : ℝ, 1000000 ≤ t → t < 119996032 → RtT 2 1 1 10 t) ∧ InvT 119996032
  119982477107422660 119983456233898537 ∧
    ((18602969137 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((119996032 : ℕ) : ℝ) ∧ Real.log
      ((119996032 : ℕ) : ℝ) ≤ ((18602969329 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg636
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs637 119701373 119686412273876663 119687390413862500 18600510545 18600510736 119996032
      119982477107422660 119983456233898537 18602969137 18602969329 (by norm_num) I0 L0 H0
      (resEqT_spec chunk637)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 119701373 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg638 : (∀ t : ℝ, 1000000 ≤ t → t < 120368284 → RtT 2 1 1 10 t) ∧ InvT 120368284
  120354547921284015 120355528605013859 ∧
    ((18606066494 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((120368284 : ℕ) : ℝ) ∧ Real.log
      ((120368284 : ℕ) : ℝ) ≤ ((18606066774 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg637
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs638 119996032 119982477107422660 119983456233898537 18602969137 18602969329 120368284
      120354547921284015 120355528605013859 18606066494 18606066774 (by norm_num) I0 L0 H0
      (resEqT_spec chunk638)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 119996032 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg639 : (∀ t : ℝ, 1000000 ≤ t → t < 120685195 → RtT 2 1 1 10 t) ∧ InvT 120685195
  120670779808553455 120671761613406192 ∧
    ((18608695911 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((120685195 : ℕ) : ℝ) ∧ Real.log
      ((120685195 : ℕ) : ℝ) ≤ ((18608696125 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg638
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs639 120368284 120354547921284015 120355528605013859 18606066494 18606066774 120685195
      120670779808553455 120671761613406192 18608695911 18608696125 (by norm_num) I0 L0 H0
      (resEqT_spec chunk639)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 120368284 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg640 : (∀ t : ℝ, 1000000 ≤ t → t < 120934401 → RtT 2 1 1 10 t) ∧ InvT 120934401
  120918381933418221 120919364439066579 ∧
    ((18610758742 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((120934401 : ℕ) : ℝ) ∧ Real.log
      ((120934401 : ℕ) : ℝ) ≤ ((18610758893 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg639
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs640 120685195 120670779808553455 120671761613406192 18608695911 18608696125 120934401
      120918381933418221 120919364439066579 18610758742 18610758893 (by norm_num) I0 L0 H0
      (resEqT_spec chunk640)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 120685195 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg641 : (∀ t : ℝ, 1000000 ≤ t → t < 121215502 → RtT 2 1 1 10 t) ∧ InvT 121215502
  121201561831774684 121202545235180609 ∧
    ((18613080440 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((121215502 : ℕ) : ℝ) ∧ Real.log
      ((121215502 : ℕ) : ℝ) ≤ ((18613080615 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg640
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs641 120934401 120918381933418221 120919364439066579 18610758742 18610758893 121215502
      121201561831774684 121202545235180609 18613080440 18613080615 (by norm_num) I0 L0 H0
      (resEqT_spec chunk641)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 120934401 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg642 : (∀ t : ℝ, 1000000 ≤ t → t < 121506934 → RtT 2 1 1 10 t) ∧ InvT 121506934
  121491981419499959 121492965764791004 ∧
    ((18615481796 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((121506934 : ℕ) : ℝ) ∧ Real.log
      ((121506934 : ℕ) : ℝ) ≤ ((18615481982 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg641
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs642 121215502 121201561831774684 121202545235180609 18613080440 18613080615 121506934
      121491981419499959 121492965764791004 18615481796 18615481982 (by norm_num) I0 L0 H0
      (resEqT_spec chunk642)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 121215502 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg643 : (∀ t : ℝ, 1000000 ≤ t → t < 121786580 → RtT 2 1 1 10 t) ∧ InvT 121786580
  121771528331006673 121772513544698778 ∧
    ((18617780639 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((121786580 : ℕ) : ℝ) ∧ Real.log
      ((121786580 : ℕ) : ℝ) ≤ ((18617780810 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg642
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs643 121506934 121491981419499959 121492965764791004 18615481796 18615481982 121786580
      121771528331006673 121772513544698778 18617780639 18617780810 (by norm_num) I0 L0 H0
      (resEqT_spec chunk643)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 121506934 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg644 : (∀ t : ℝ, 1000000 ≤ t → t < 122060338 → RtT 2 1 1 10 t) ∧ InvT 122060338
  122045896136940558 122046882181970511 ∧
    ((18620025971 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((122060338 : ℕ) : ℝ) ∧ Real.log
      ((122060338 : ℕ) : ℝ) ≤ ((18620026138 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg643
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs644 121786580 121771528331006673 121772513544698778 18617780639 18617780810 122060338
      122045896136940558 122046882181970511 18620025971 18620026138 (by norm_num) I0 L0 H0
      (resEqT_spec chunk644)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 121786580 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg645 : (∀ t : ℝ, 1000000 ≤ t → t < 122350985 → RtT 2 1 1 10 t) ∧ InvT 122350985
  122335399689652220 122336386663314635 ∧
    ((18622404307 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((122350985 : ℕ) : ℝ) ∧ Real.log
      ((122350985 : ℕ) : ℝ) ≤ ((18622404487 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg644
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs645 122060338 122045896136940558 122046882181970511 18620025971 18620026138 122350985
      122335399689652220 122336386663314635 18622404307 18622404487 (by norm_num) I0 L0 H0
      (resEqT_spec chunk645)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 122060338 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg646 : (∀ t : ℝ, 1000000 ≤ t → t < 122568263 → RtT 2 1 1 10 t) ∧ InvT 122568263
  122550014214939208 122551001711024671 ∧
    ((18624178619 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((122568263 : ℕ) : ℝ) ∧ Real.log
      ((122568263 : ℕ) : ℝ) ≤ ((18624178745 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg645
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs646 122350985 122335399689652220 122336386663314635 18622404307 18622404487 122568263
      122550014214939208 122551001711024671 18624178619 18624178745 (by norm_num) I0 L0 H0
      (resEqT_spec chunk646)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 122350985 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg647 : (∀ t : ℝ, 1000000 ≤ t → t < 122774087 → RtT 2 1 1 10 t) ∧ InvT 122774087
  122757794647561333 122758782615927180 ∧
    ((18625856477 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((122774087 : ℕ) : ℝ) ∧ Real.log
      ((122774087 : ℕ) : ℝ) ≤ ((18625856593 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg646
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs647 122568263 122550014214939208 122551001711024671 18624178619 18624178745 122774087
      122757794647561333 122758782615927180 18625856477 18625856593 (by norm_num) I0 L0 H0
      (resEqT_spec chunk647)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 122568263 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg648 : (∀ t : ℝ, 1000000 ≤ t → t < 123030304 → RtT 2 1 1 10 t) ∧ InvT 123030304
  123014025850892529 123015014540669109 ∧
    ((18627941187 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((123030304 : ℕ) : ℝ) ∧ Real.log
      ((123030304 : ℕ) : ℝ) ≤ ((18627941328 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg647
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs648 122774087 122757794647561333 122758782615927180 18625856477 18625856593 123030304
      123014025850892529 123015014540669109 18627941187 18627941328 (by norm_num) I0 L0 H0
      (resEqT_spec chunk648)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 122774087 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg649 : (∀ t : ℝ, 1000000 ≤ t → t < 123260688 → RtT 2 1 1 10 t) ∧ InvT 123260688
  123244744231132381 123245733502667100 ∧
    ((18629812023 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((123260688 : ℕ) : ℝ) ∧ Real.log
      ((123260688 : ℕ) : ℝ) ≤ ((18629812150 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg648
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs649 123030304 123014025850892529 123015014540669109 18627941187 18627941328 123260688
      123244744231132381 123245733502667100 18629812023 18629812150 (by norm_num) I0 L0 H0
      (resEqT_spec chunk649)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 123030304 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg650 : (∀ t : ℝ, 1000000 ≤ t → t < 123530431 → RtT 2 1 1 10 t) ∧ InvT 123530431
  123514780136533158 123515770203263420 ∧
    ((18631998010 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((123530431 : ℕ) : ℝ) ∧ Real.log
      ((123530431 : ℕ) : ℝ) ≤ ((18631998169 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg649
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs650 123260688 123244744231132381 123245733502667100 18629812023 18629812150 123530431
      123514780136533158 123515770203263420 18631998010 18631998169 (by norm_num) I0 L0 H0
      (resEqT_spec chunk650)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 123260688 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg651 : (∀ t : ℝ, 1000000 ≤ t → t < 123807790 → RtT 2 1 1 10 t) ∧ InvT 123807790
  123793065370792165 123794056278959914 ∧
    ((18634240755 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((123807790 : ℕ) : ℝ) ∧ Real.log
      ((123807790 : ℕ) : ℝ) ≤ ((18634240924 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg650
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs651 123530431 123514780136533158 123515770203263420 18631998010 18631998169 123807790
      123793065370792165 123794056278959914 18634240755 18634240924 (by norm_num) I0 L0 H0
      (resEqT_spec chunk651)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 123530431 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg652 : (∀ t : ℝ, 1000000 ≤ t → t < 124132169 → RtT 2 1 1 10 t) ∧ InvT 124132169
  124117155541631294 124118147592149720 ∧
    ((18636857327 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((124132169 : ℕ) : ℝ) ∧ Real.log
      ((124132169 : ℕ) : ℝ) ≤ ((18636857540 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg651
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs652 123807790 123793065370792165 123794056278959914 18634240755 18634240924 124132169
      124117155541631294 124118147592149720 18636857327 18636857540 (by norm_num) I0 L0 H0
      (resEqT_spec chunk652)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 123807790 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg653 : (∀ t : ℝ, 1000000 ≤ t → t < 124486755 → RtT 2 1 1 10 t) ∧ InvT 124486755
  124473910163969578 124474903590575217 ∧
    ((18639709762 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((124486755 : ℕ) : ℝ) ∧ Real.log
      ((124486755 : ℕ) : ℝ) ≤ ((18639710003 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg652
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs653 124132169 124117155541631294 124118147592149720 18636857327 18636857540 124486755
      124473910163969578 124474903590575217 18639709762 18639710003 (by norm_num) I0 L0 H0
      (resEqT_spec chunk653)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 124132169 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg654 : (∀ t : ℝ, 1000000 ≤ t → t < 124836734 → RtT 2 1 1 10 t) ∧ InvT 124836734
  124822852553500977 124823847298795891 ∧
    ((18642517198 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((124836734 : ℕ) : ℝ) ∧ Real.log
      ((124836734 : ℕ) : ℝ) ≤ ((18642517435 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg653
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs654 124486755 124473910163969578 124474903590575217 18639709762 18639710003 124836734
      124822852553500977 124823847298795891 18642517198 18642517435 (by norm_num) I0 L0 H0
      (resEqT_spec chunk654)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 124486755 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg655 : (∀ t : ℝ, 1000000 ≤ t → t < 125184379 → RtT 2 1 1 10 t) ∧ InvT 125184379
  125170635347532841 125171631393018628 ∧
    ((18645298122 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((125184379 : ℕ) : ℝ) ∧ Real.log
      ((125184379 : ℕ) : ℝ) ≤ ((18645298353 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg654
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs655 124836734 124822852553500977 124823847298795891 18642517198 18642517435 125184379
      125170635347532841 125171631393018628 18645298122 18645298353 (by norm_num) I0 L0 H0
      (resEqT_spec chunk655)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 124836734 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg656 : (∀ t : ℝ, 1000000 ≤ t → t < 125555275 → RtT 2 1 1 10 t) ∧ InvT 125555275
  125541388388298699 125542385908349744 ∧
    ((18648256530 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((125555275 : ℕ) : ℝ) ∧ Real.log
      ((125555275 : ℕ) : ℝ) ≤ ((18648256786 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg655
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs656 125184379 125170635347532841 125171631393018628 18645298122 18645298353 125555275
      125541388388298699 125542385908349744 18648256530 18648256786 (by norm_num) I0 L0 H0
      (resEqT_spec chunk656)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 125184379 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg657 : (∀ t : ℝ, 1000000 ≤ t → t < 125900695 → RtT 2 1 1 10 t) ∧ InvT 125900695
  125887804692427301 125888803496015285 ∧
    ((18651003903 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((125900695 : ℕ) : ℝ) ∧ Real.log
      ((125900695 : ℕ) : ℝ) ≤ ((18651004130 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg656
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs657 125555275 125541388388298699 125542385908349744 18648256530 18648256786 125900695
      125887804692427301 125888803496015285 18651003903 18651004130 (by norm_num) I0 L0 H0
      (resEqT_spec chunk657)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 125555275 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg658 : (∀ t : ℝ, 1000000 ≤ t → t < 126310639 → RtT 2 1 1 10 t) ∧ InvT 126310639
  126298907743214849 126299908342779250 ∧
    ((18654254670 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((126310639 : ℕ) : ℝ) ∧ Real.log
      ((126310639 : ℕ) : ℝ) ≤ ((18654254969 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg657
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs658 125900695 125887804692427301 125888803496015285 18651003903 18651004130 126310639
      126298907743214849 126299908342779250 18654254670 18654254969 (by norm_num) I0 L0 H0
      (resEqT_spec chunk658)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 125900695 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg659 : (∀ t : ℝ, 1000000 ≤ t → t < 126712034 → RtT 2 1 1 10 t) ∧ InvT 126712034
  126700641731687873 126701644182308066 ∧
    ((18657427469 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((126712034 : ℕ) : ℝ) ∧ Real.log
      ((126712034 : ℕ) : ℝ) ≤ ((18657427777 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg658
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs659 126310639 126298907743214849 126299908342779250 18654254670 18654254969 126712034
      126700641731687873 126701644182308066 18657427469 18657427777 (by norm_num) I0 L0 H0
      (resEqT_spec chunk659)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 126310639 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg660 : (∀ t : ℝ, 1000000 ≤ t → t < 127116696 → RtT 2 1 1 10 t) ∧ InvT 127116696
  127105952230186997 127106956508836354 ∧
    ((18660615938 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((127116696 : ℕ) : ℝ) ∧ Real.log
      ((127116696 : ℕ) : ℝ) ≤ ((18660616239 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg659
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs660 126712034 126700641731687873 126701644182308066 18657427469 18657427777 127116696
      127105952230186997 127106956508836354 18660615938 18660616239 (by norm_num) I0 L0 H0
      (resEqT_spec chunk660)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 126712034 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg661 : (∀ t : ℝ, 1000000 ≤ t → t < 127521038 → RtT 2 1 1 10 t) ∧ InvT 127521038
  127509222999676963 127510229090321495 ∧
    ((18663791765 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((127521038 : ℕ) : ℝ) ∧ Real.log
      ((127521038 : ℕ) : ℝ) ≤ ((18663792064 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg660
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs661 127116696 127105952230186997 127106956508836354 18660615938 18660616239 127521038
      127509222999676963 127510229090321495 18663791765 18663792064 (by norm_num) I0 L0 H0
      (resEqT_spec chunk661)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 127116696 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg662 : (∀ t : ℝ, 1000000 ≤ t → t < 127922077 → RtT 2 1 1 10 t) ∧ InvT 127922077
  127908866247645668 127909874024249601 ∧
    ((18666931719 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((127922077 : ℕ) : ℝ) ∧ Real.log
      ((127922077 : ℕ) : ℝ) ≤ ((18666932003 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg661
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs662 127521038 127509222999676963 127510229090321495 18663791765 18663792064 127922077
      127908866247645668 127909874024249601 18666931719 18666932003 (by norm_num) I0 L0 H0
      (resEqT_spec chunk662)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 127521038 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg663 : (∀ t : ℝ, 1000000 ≤ t → t < 128327945 → RtT 2 1 1 10 t) ∧ InvT 128327945
  128315316095793576 128316325694443494 ∧
    ((18670099462 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((128327945 : ℕ) : ℝ) ∧ Real.log
      ((128327945 : ℕ) : ℝ) ≤ ((18670099767 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg662
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs663 127922077 127908866247645668 127909874024249601 18666931719 18666932003 128327945
      128315316095793576 128316325694443494 18670099462 18670099767 (by norm_num) I0 L0 H0
      (resEqT_spec chunk663)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 127922077 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg664 : (∀ t : ℝ, 1000000 ≤ t → t < 128737456 → RtT 2 1 1 10 t) ∧ InvT 128737456
  128726353960859920 128727365322325067 ∧
    ((18673285515 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((128737456 : ℕ) : ℝ) ∧ Real.log
      ((128737456 : ℕ) : ℝ) ≤ ((18673285812 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg663
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs664 128327945 128315316095793576 128316325694443494 18670099462 18670099767 128737456
      128726353960859920 128727365322325067 18673285515 18673285812 (by norm_num) I0 L0 H0
      (resEqT_spec chunk664)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 128327945 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg665 : (∀ t : ℝ, 1000000 ≤ t → t < 129145192 → RtT 2 1 1 10 t) ∧ InvT 129145192
  129134305425578933 129135318521834288 ∧
    ((18676447703 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((129145192 : ℕ) : ℝ) ∧ Real.log
      ((129145192 : ℕ) : ℝ) ≤ ((18676447994 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg664
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs665 128737456 128726353960859920 128727365322325067 18673285515 18673285812 129145192
      129134305425578933 129135318521834288 18676447703 18676447994 (by norm_num) I0 L0 H0
      (resEqT_spec chunk665)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 128737456 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg666 : (∀ t : ℝ, 1000000 ≤ t → t < 129537426 → RtT 2 1 1 10 t) ∧ InvT 129537426
  129528148134444495 129529162837929976 ∧
    ((18679480269 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((129537426 : ℕ) : ℝ) ∧ Real.log
      ((129537426 : ℕ) : ℝ) ≤ ((18679480536 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg665
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs666 129145192 129134305425578933 129135318521834288 18676447703 18676447994 129537426
      129528148134444495 129529162837929976 18679480269 18679480536 (by norm_num) I0 L0 H0
      (resEqT_spec chunk666)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 129145192 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg667 : (∀ t : ℝ, 1000000 ≤ t → t < 129900138 → RtT 2 1 1 10 t) ∧ InvT 129900138
  129890425663688192 129891441728019627 ∧
    ((18682276426 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((129900138 : ℕ) : ℝ) ∧ Real.log
      ((129900138 : ℕ) : ℝ) ≤ ((18682276661 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg666
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs667 129537426 129528148134444495 129529162837929976 18679480269 18679480536 129900138
      129890425663688192 129891441728019627 18682276426 18682276661 (by norm_num) I0 L0 H0
      (resEqT_spec chunk667)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 129537426 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg668 : (∀ t : ℝ, 1000000 ≤ t → t < 130301222 → RtT 2 1 1 10 t) ∧ InvT 130301222
  130288875925151394 130289893771875908 ∧
    ((18685359275 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((130301222 : ℕ) : ℝ) ∧ Real.log
      ((130301222 : ℕ) : ℝ) ≤ ((18685359570 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg667
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs668 129900138 129890425663688192 129891441728019627 18682276426 18682276661 130301222
      130288875925151394 130289893771875908 18685359275 18685359570 (by norm_num) I0 L0 H0
      (resEqT_spec chunk668)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 129900138 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg669 : (∀ t : ℝ, 1000000 ≤ t → t < 130702032 → RtT 2 1 1 10 t) ∧ InvT 130702032
  130689708963875638 130690728548689041 ∧
    ((18688430584 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((130702032 : ℕ) : ℝ) ∧ Real.log
      ((130702032 : ℕ) : ℝ) ≤ ((18688430869 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg668
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs669 130301222 130288875925151394 130289893771875908 18685359275 18685359570 130702032
      130689708963875638 130690728548689041 18688430584 18688430869 (by norm_num) I0 L0 H0
      (resEqT_spec chunk669)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 130301222 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg670 : (∀ t : ℝ, 1000000 ≤ t → t < 131106796 → RtT 2 1 1 10 t) ∧ InvT 131106796
  131096196303547607 131097217711536102 ∧
    ((18691522641 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((131106796 : ℕ) : ℝ) ∧ Real.log
      ((131106796 : ℕ) : ℝ) ≤ ((18691522935 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg669
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs670 130702032 130689708963875638 130690728548689041 18688430584 18688430869 131106796
      131096196303547607 131097217711536102 18691522641 18691522935 (by norm_num) I0 L0 H0
      (resEqT_spec chunk670)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 130702032 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg671 : (∀ t : ℝ, 1000000 ≤ t → t < 131509246 → RtT 2 1 1 10 t) ∧ InvT 131509246
  131499086864544795 131500109971109398 ∧
    ((18694587579 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((131509246 : ℕ) : ℝ) ∧ Real.log
      ((131509246 : ℕ) : ℝ) ≤ ((18694587857 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg670
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs671 131106796 131096196303547607 131097217711536102 18691522641 18691522935 131509246
      131499086864544795 131500109971109398 18694587579 18694587857 (by norm_num) I0 L0 H0
      (resEqT_spec chunk671)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 131106796 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg672 : (∀ t : ℝ, 1000000 ≤ t → t < 131918020 → RtT 2 1 1 10 t) ∧ InvT 131918020
  131907316186341388 131908340997173724 ∧
    ((18697691086 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((131918020 : ℕ) : ℝ) ∧ Real.log
      ((131918020 : ℕ) : ℝ) ≤ ((18697691369 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg671
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs672 131509246 131499086864544795 131500109971109398 18694587579 18694587857 131918020
      131907316186341388 131908340997173724 18697691086 18697691369 (by norm_num) I0 L0 H0
      (resEqT_spec chunk672)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 131509246 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg673 : (∀ t : ℝ, 1000000 ≤ t → t < 132325782 → RtT 2 1 1 10 t) ∧ InvT 132325782
  132314509822650090 132315536454251751 ∧
    ((18700777339 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((132325782 : ℕ) : ℝ) ∧ Real.log
      ((132325782 : ℕ) : ℝ) ≤ ((18700777632 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg672
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs673 131918020 131907316186341388 131908340997173724 18697691086 18697691369 132325782
      132314509822650090 132315536454251751 18700777339 18700777632 (by norm_num) I0 L0 H0
      (resEqT_spec chunk673)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 131918020 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg674 : (∀ t : ℝ, 1000000 ≤ t → t < 132730166 → RtT 2 1 1 10 t) ∧ InvT 132730166
  132718609569709329 132719638036685393 ∧
    ((18703828653 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((132730166 : ℕ) : ℝ) ∧ Real.log
      ((132730166 : ℕ) : ℝ) ≤ ((18703828941 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg673
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs674 132325782 132314509822650090 132315536454251751 18700777339 18700777632 132730166
      132718609569709329 132719638036685393 18703828653 18703828941 (by norm_num) I0 L0 H0
      (resEqT_spec chunk674)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 132325782 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg675 : (∀ t : ℝ, 1000000 ≤ t → t < 133140438 → RtT 2 1 1 10 t) ∧ InvT 133140438
  133129715442726721 133130745746699869 ∧
    ((18706914907 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((133140438 : ℕ) : ℝ) ∧ Real.log
      ((133140438 : ℕ) : ℝ) ≤ ((18706915201 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg674
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs675 132730166 132718609569709329 132719638036685393 18703828653 18703828941 133140438
      133129715442726721 133130745746699869 18706914907 18706915201 (by norm_num) I0 L0 H0
      (resEqT_spec chunk675)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 132730166 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg676 : (∀ t : ℝ, 1000000 ≤ t → t < 133540519 → RtT 2 1 1 10 t) ∧ InvT 133540519
  133528671666838975 133529703706776039 ∧
    ((18709915361 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((133540519 : ℕ) : ℝ) ∧ Real.log
      ((133540519 : ℕ) : ℝ) ≤ ((18709915642 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg675
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs676 133140438 133129715442726721 133130745746699869 18706914907 18706915201 133540519
      133528671666838975 133529703706776039 18709915361 18709915642 (by norm_num) I0 L0 H0
      (resEqT_spec chunk676)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 133140438 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg677 : (∀ t : ℝ, 1000000 ≤ t → t < 133933209 → RtT 2 1 1 10 t) ∧ InvT 133933209
  133918822003440703 133919855580972653 ∧
    ((18712851666 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((133933209 : ℕ) : ℝ) ∧ Real.log
      ((133933209 : ℕ) : ℝ) ≤ ((18712851921 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg676
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs677 133540519 133528671666838975 133529703706776039 18709915361 18709915642 133933209
      133918822003440703 133919855580972653 18712851666 18712851921 (by norm_num) I0 L0 H0
      (resEqT_spec chunk677)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 133540519 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg678 : (∀ t : ℝ, 1000000 ≤ t → t < 134297979 → RtT 2 1 1 10 t) ∧ InvT 134297979
  134284366048978317 134285400958392497 ∧
    ((18715571503 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((134297979 : ℕ) : ℝ) ∧ Real.log
      ((134297979 : ℕ) : ℝ) ≤ ((18715571724 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg677
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs678 133933209 133918822003440703 133919855580972653 18712851666 18712851921 134297979
      134284366048978317 134285400958392497 18715571503 18715571724 (by norm_num) I0 L0 H0
      (resEqT_spec chunk678)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 133933209 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg679 : (∀ t : ℝ, 1000000 ≤ t → t < 134695916 → RtT 2 1 1 10 t) ∧ InvT 134695916
  134681859191640860 134682895677439658 ∧
    ((18718530191 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((134695916 : ℕ) : ℝ) ∧ Real.log
      ((134695916 : ℕ) : ℝ) ≤ ((18718530451 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg678
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs679 134297979 134284366048978317 134285400958392497 18715571503 18715571724 134695916
      134681859191640860 134682895677439658 18718530191 18718530451 (by norm_num) I0 L0 H0
      (resEqT_spec chunk679)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 134297979 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg680 : (∀ t : ℝ, 1000000 ≤ t → t < 135103482 → RtT 2 1 1 10 t) ∧ InvT 135103482
  135092838111348141 135093876352577923 ∧
    ((18721551438 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((135103482 : ℕ) : ℝ) ∧ Real.log
      ((135103482 : ℕ) : ℝ) ≤ ((18721551715 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg679
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs680 134695916 134681859191640860 134682895677439658 18718530191 18718530451 135103482
      135092838111348141 135093876352577923 18721551438 18721551715 (by norm_num) I0 L0 H0
      (resEqT_spec chunk680)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 134695916 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg681 : (∀ t : ℝ, 1000000 ≤ t → t < 135510780 → RtT 2 1 1 10 t) ∧ InvT 135510780
  135498902933685836 135499942992542770 ∧
    ((18724561608 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((135510780 : ℕ) : ℝ) ∧ Real.log
      ((135510780 : ℕ) : ℝ) ≤ ((18724561895 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg680
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs681 135103482 135092838111348141 135093876352577923 18721551438 18721551715 135510780
      135498902933685836 135499942992542770 18724561608 18724561895 (by norm_num) I0 L0 H0
      (resEqT_spec chunk681)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 135103482 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg682 : (∀ t : ℝ, 1000000 ≤ t → t < 135900368 → RtT 2 1 1 10 t) ∧ InvT 135900368
  135885931168268133 135886972720651539 ∧
    ((18727432465 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((135900368 : ℕ) : ℝ) ∧ Real.log
      ((135900368 : ℕ) : ℝ) ≤ ((18727432710 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg681
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs682 135510780 135498902933685836 135499942992542770 18724561608 18724561895 135900368
      135885931168268133 135886972720651539 18727432465 18727432710 (by norm_num) I0 L0 H0
      (resEqT_spec chunk682)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 135510780 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg683 : (∀ t : ℝ, 1000000 ≤ t → t < 136242569 → RtT 2 1 1 10 t) ∧ InvT 136242569
  136227260963411486 136228303665898393 ∧
    ((18729947353 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((136242569 : ℕ) : ℝ) ∧ Real.log
      ((136242569 : ℕ) : ℝ) ≤ ((18729947549 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg682
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs683 135900368 135885931168268133 135886972720651539 18727432465 18727432710 136242569
      136227260963411486 136228303665898393 18729947353 18729947549 (by norm_num) I0 L0 H0
      (resEqT_spec chunk683)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 135900368 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg684 : (∀ t : ℝ, 1000000 ≤ t → t < 136599597 → RtT 2 1 1 10 t) ∧ InvT 136599597
  136586919223373348 136587963200491776 ∧
    ((18732564450 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((136599597 : ℕ) : ℝ) ∧ Real.log
      ((136599597 : ℕ) : ℝ) ≤ ((18732564659 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg683
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs684 136242569 136227260963411486 136228303665898393 18729947353 18729947549 136599597
      136586919223373348 136587963200491776 18732564450 18732564659 (by norm_num) I0 L0 H0
      (resEqT_spec chunk684)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 136242569 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg685 : (∀ t : ℝ, 1000000 ≤ t → t < 137007376 → RtT 2 1 1 10 t) ∧ InvT 137007376
  136994552598821385 136995598333782990 ∧
    ((18735545185 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((137007376 : ℕ) : ℝ) ∧ Real.log
      ((137007376 : ℕ) : ℝ) ≤ ((18735545460 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg684
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs685 136599597 136586919223373348 136587963200491776 18732564450 18732564659 137007376
      136994552598821385 136995598333782990 18735545185 18735545460 (by norm_num) I0 L0 H0
      (resEqT_spec chunk685)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 136599597 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg686 : (∀ t : ℝ, 1000000 ≤ t → t < 137402046 → RtT 2 1 1 10 t) ∧ InvT 137402046
  137388478249471294 137389525502554614 ∧
    ((18738421706 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((137402046 : ℕ) : ℝ) ∧ Real.log
      ((137402046 : ℕ) : ℝ) ≤ ((18738421952 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg685
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs686 137007376 136994552598821385 136995598333782990 18735545185 18735545460 137402046
      137388478249471294 137389525502554614 18738421706 18738421952 (by norm_num) I0 L0 H0
      (resEqT_spec chunk686)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 137007376 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg687 : (∀ t : ℝ, 1000000 ≤ t → t < 137811788 → RtT 2 1 1 10 t) ∧ InvT 137811788
  137798956237524030 137800005259512585 ∧
    ((18741399323 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((137811788 : ℕ) : ℝ) ∧ Real.log
      ((137811788 : ℕ) : ℝ) ≤ ((18741399596 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg686
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs687 137402046 137388478249471294 137389525502554614 18738421706 18738421952 137811788
      137798956237524030 137800005259512585 18741399323 18741399596 (by norm_num) I0 L0 H0
      (resEqT_spec chunk687)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 137402046 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg688 : (∀ t : ℝ, 1000000 ≤ t → t < 138183318 → RtT 2 1 1 10 t) ∧ InvT 138183318
  138168000253004126 138169050613056309 ∧
    ((18744091642 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((138183318 : ℕ) : ℝ) ∧ Real.log
      ((138183318 : ℕ) : ℝ) ≤ ((18744091860 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg687
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs688 137811788 137798956237524030 137800005259512585 18741399323 18741399596 138183318
      138168000253004126 138169050613056309 18744091642 18744091860 (by norm_num) I0 L0 H0
      (resEqT_spec chunk688)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 137811788 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg689 : (∀ t : ℝ, 1000000 ≤ t → t < 138495170 → RtT 2 1 1 10 t) ∧ InvT 138495170
  138479057949800685 138480109250434475 ∧
    ((18746345925 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((138495170 : ℕ) : ℝ) ∧ Real.log
      ((138495170 : ℕ) : ℝ) ≤ ((18746346092 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg688
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs689 138183318 138168000253004126 138169050613056309 18744091642 18744091860 138495170
      138479057949800685 138480109250434475 18746345925 18746346092 (by norm_num) I0 L0 H0
      (resEqT_spec chunk689)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 138183318 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg690 : (∀ t : ℝ, 1000000 ≤ t → t < 138800684 → RtT 2 1 1 10 t) ∧ InvT 138800684
  138784715877279560 138785768078764006 ∧
    ((18748549452 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((138800684 : ℕ) : ℝ) ∧ Real.log
      ((138800684 : ℕ) : ℝ) ≤ ((18748549620 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg689
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs690 138495170 138479057949800685 138480109250434475 18746345925 18746346092 138800684
      138784715877279560 138785768078764006 18748549452 18748549620 (by norm_num) I0 L0 H0
      (resEqT_spec chunk690)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 138495170 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg691 : (∀ t : ℝ, 1000000 ≤ t → t < 139132975 → RtT 2 1 1 10 t) ∧ InvT 139132975
  139117785779737243 139118839048045034 ∧
    ((18750940598 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((139132975 : ℕ) : ℝ) ∧ Real.log
      ((139132975 : ℕ) : ℝ) ≤ ((18750940784 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg690
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs691 138800684 138784715877279560 138785768078764006 18748549452 18748549620 139132975
      139117785779737243 139118839048045034 18750940598 18750940784 (by norm_num) I0 L0 H0
      (resEqT_spec chunk691)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 138800684 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg692 : (∀ t : ℝ, 1000000 ≤ t → t < 139448354 → RtT 2 1 1 10 t) ∧ InvT 139448354
  139433495286189448 139434549511378117 ∧
    ((18753204784 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((139448354 : ℕ) : ℝ) ∧ Real.log
      ((139448354 : ℕ) : ℝ) ≤ ((18753204955 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg691
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs692 139132975 139117785779737243 139118839048045034 18750940598 18750940784 139448354
      139433495286189448 139434549511378117 18753204784 18753204955 (by norm_num) I0 L0 H0
      (resEqT_spec chunk692)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 139132975 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg693 : (∀ t : ℝ, 1000000 ≤ t → t < 139799409 → RtT 2 1 1 10 t) ∧ InvT 139799409
  139785009615353588 139786065021250276 ∧
    ((18755719060 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((139799409 : ℕ) : ℝ) ∧ Real.log
      ((139799409 : ℕ) : ℝ) ≤ ((18755719260 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg692
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs693 139448354 139433495286189448 139434549511378117 18753204784 18753204955 139799409
      139785009615353588 139786065021250276 18755719060 18755719260 (by norm_num) I0 L0 H0
      (resEqT_spec chunk693)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 139448354 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg694 : (∀ t : ℝ, 1000000 ≤ t → t < 140191070 → RtT 2 1 1 10 t) ∧ InvT 140191070
  140177557838220127 140178614715530995 ∧
    ((18758516717 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((140191070 : ℕ) : ℝ) ∧ Real.log
      ((140191070 : ℕ) : ℝ) ≤ ((18758516952 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg693
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs694 139799409 139785009615353588 139786065021250276 18755719060 18755719260 140191070
      140177557838220127 140178614715530995 18758516717 18758516952 (by norm_num) I0 L0 H0
      (resEqT_spec chunk694)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 139799409 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg695 : (∀ t : ℝ, 1000000 ≤ t → t < 140555490 → RtT 2 1 1 10 t) ∧ InvT 140555490
  140539752959573992 140540811095422329 ∧
    ((18761112810 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((140555490 : ℕ) : ℝ) ∧ Real.log
      ((140555490 : ℕ) : ℝ) ≤ ((18761113019 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg694
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs695 140191070 140177557838220127 140178614715530995 18758516717 18758516952 140555490
      140539752959573992 140540811095422329 18761112810 18761113019 (by norm_num) I0 L0 H0
      (resEqT_spec chunk695)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 140191070 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg696 : (∀ t : ℝ, 1000000 ≤ t → t < 140886201 → RtT 2 1 1 10 t) ∧ InvT 140886201
  140869386977268684 140870446153345523 ∧
    ((18763462945 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((140886201 : ℕ) : ℝ) ∧ Real.log
      ((140886201 : ℕ) : ℝ) ≤ ((18763463126 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg695
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs696 140555490 140539752959573992 140540811095422329 18761112810 18761113019 140886201
      140869386977268684 140870446153345523 18763462945 18763463126 (by norm_num) I0 L0 H0
      (resEqT_spec chunk696)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 140555490 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg697 : (∀ t : ℝ, 1000000 ≤ t → t < 141130120 → RtT 2 1 1 10 t) ∧ InvT 141130120
  141112497371992101 141113557109964178 ∧
    ((18765192802 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((141130120 : ℕ) : ℝ) ∧ Real.log
      ((141130120 : ℕ) : ℝ) ≤ ((18765192920 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg696
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs697 140886201 140869386977268684 140870446153345523 18763462945 18763463126 141130120
      141112497371992101 141113557109964178 18765192802 18765192920 (by norm_num) I0 L0 H0
      (resEqT_spec chunk697)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 140886201 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg698 : (∀ t : ℝ, 1000000 ≤ t → t < 141365803 → RtT 2 1 1 10 t) ∧ InvT 141365803
  141348930337188197 141349990605122107 ∧
    ((18766861382 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((141365803 : ℕ) : ℝ) ∧ Real.log
      ((141365803 : ℕ) : ℝ) ≤ ((18766861493 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg697
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs698 141130120 141112497371992101 141113557109964178 18765192802 18765192920 141365803
      141348930337188197 141349990605122107 18766861382 18766861493 (by norm_num) I0 L0 H0
      (resEqT_spec chunk698)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 141130120 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg699 : (∀ t : ℝ, 1000000 ≤ t → t < 141631163 → RtT 2 1 1 10 t) ∧ InvT 141631163
  141613912568837766 141614973503807815 ∧
    ((18768736725 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((141631163 : ℕ) : ℝ) ∧ Real.log
      ((141631163 : ℕ) : ℝ) ≤ ((18768736858 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg698
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs699 141365803 141348930337188197 141349990605122107 18766861382 18766861493 141631163
      141613912568837766 141614973503807815 18768736725 18768736858 (by norm_num) I0 L0 H0
      (resEqT_spec chunk699)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 141365803 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg700 : (∀ t : ℝ, 1000000 ≤ t → t < 141890505 → RtT 2 1 1 10 t) ∧ InvT 141890505
  141873121141615475 141874182711116509 ∧
    ((18770566164 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((141890505 : ℕ) : ℝ) ∧ Real.log
      ((141890505 : ℕ) : ℝ) ≤ ((18770566287 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg699
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs700 141631163 141613912568837766 141614973503807815 18768736725 18768736858 141890505
      141873121141615475 141874182711116509 18770566164 18770566287 (by norm_num) I0 L0 H0
      (resEqT_spec chunk700)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 141631163 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg701 : (∀ t : ℝ, 1000000 ≤ t → t < 142190556 → RtT 2 1 1 10 t) ∧ InvT 142190556
  142175325063312265 142176387489322149 ∧
    ((18772678585 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((142190556 : ℕ) : ℝ) ∧ Real.log
      ((142190556 : ℕ) : ℝ) ≤ ((18772678734 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg700
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs701 141890505 141873121141615475 141874182711116509 18770566164 18770566287 142190556
      142175325063312265 142176387489322149 18772678585 18772678734 (by norm_num) I0 L0 H0
      (resEqT_spec chunk701)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 141890505 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg702 : (∀ t : ℝ, 1000000 ≤ t → t < 142569276 → RtT 2 1 1 10 t) ∧ InvT 142569276
  142554465409108964 142555529185265190 ∧
    ((18775338475 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((142569276 : ℕ) : ℝ) ∧ Real.log
      ((142569276 : ℕ) : ℝ) ≤ ((18775338699 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg701
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs702 142190556 142175325063312265 142176387489322149 18772678585 18772678734 142569276
      142554465409108964 142555529185265190 18775338475 18775338699 (by norm_num) I0 L0 H0
      (resEqT_spec chunk702)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 142190556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg703 : (∀ t : ℝ, 1000000 ≤ t → t < 142949609 → RtT 2 1 1 10 t) ∧ InvT 142949609
  142935931597428304 142936996731958205 ∧
    ((18778002634 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((142949609 : ℕ) : ℝ) ∧ Real.log
      ((142949609 : ℕ) : ℝ) ≤ ((18778002848 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg702
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs703 142569276 142554465409108964 142555529185265190 18775338475 18775338699 142949609
      142935931597428304 142936996731958205 18778002634 18778002848 (by norm_num) I0 L0 H0
      (resEqT_spec chunk703)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 142569276 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg704 : (∀ t : ℝ, 1000000 ≤ t → t < 143351012 → RtT 2 1 1 10 t) ∧ InvT 143351012
  143338467327687688 143339534091749854 ∧
    ((18780806687 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((143351012 : ℕ) : ℝ) ∧ Real.log
      ((143351012 : ℕ) : ℝ) ≤ ((18780806933 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg703
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs704 142949609 142935931597428304 142936996731958205 18778002634 18778002848 143351012
      143338467327687688 143339534091749854 18780806687 18780806933 (by norm_num) I0 L0 H0
      (resEqT_spec chunk704)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 142949609 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg705 : (∀ t : ℝ, 1000000 ≤ t → t < 143759052 → RtT 2 1 1 10 t) ∧ InvT 143759052
  143747449421178010 143748517956893193 ∧
    ((18783649075 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((143759052 : ℕ) : ℝ) ∧ Real.log
      ((143759052 : ℕ) : ℝ) ≤ ((18783649339 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg704
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs705 143351012 143338467327687688 143339534091749854 18780806687 18780806933 143759052
      143747449421178010 143748517956893193 18783649075 18783649339 (by norm_num) I0 L0 H0
      (resEqT_spec chunk705)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 143351012 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg706 : (∀ t : ℝ, 1000000 ≤ t → t < 144170110 → RtT 2 1 1 10 t) ∧ InvT 144170110
  144158992020919765 144160062297841543 ∧
    ((18786504345 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((144170110 : ℕ) : ℝ) ∧ Real.log
      ((144170110 : ℕ) : ℝ) ≤ ((18786504606 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg705
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs706 143759052 143747449421178010 143748517956893193 18783649075 18783649339 144170110
      144158992020919765 144160062297841543 18786504345 18786504606 (by norm_num) I0 L0 H0
      (resEqT_spec chunk706)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 143759052 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg707 : (∀ t : ℝ, 1000000 ≤ t → t < 144571186 → RtT 2 1 1 10 t) ∧ InvT 144571186
  144560093874031754 144561165677854754 ∧
    ((18789282459 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((144571186 : ℕ) : ℝ) ∧ Real.log
      ((144571186 : ℕ) : ℝ) ≤ ((18789282699 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg706
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs707 144170110 144158992020919765 144160062297841543 18786504345 18786504606 144571186
      144560093874031754 144561165677854754 18789282459 18789282699 (by norm_num) I0 L0 H0
      (resEqT_spec chunk707)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 144170110 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg708 : (∀ t : ℝ, 1000000 ≤ t → t < 144978946 → RtT 2 1 1 10 t) ∧ InvT 144978946
  144966629540949662 144967703000060449 ∧
    ((18792098963 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((144978946 : ℕ) : ℝ) ∧ Real.log
      ((144978946 : ℕ) : ℝ) ≤ ((18792099215 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg707
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs708 144571186 144560093874031754 144561165677854754 18789282459 18789282699 144978946
      144966629540949662 144967703000060449 18792098963 18792099215 (by norm_num) I0 L0 H0
      (resEqT_spec chunk708)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 144571186 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg709 : (∀ t : ℝ, 1000000 ≤ t → t < 145387529 → RtT 2 1 1 10 t) ∧ InvT 145387529
  145374071882644711 145375147042379691 ∧
    ((18794913223 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((145387529 : ℕ) : ℝ) ∧ Real.log
      ((145387529 : ℕ) : ℝ) ≤ ((18794913474 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg708
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs709 144978946 144966629540949662 144967703000060449 18792098963 18792099215 145387529
      145374071882644711 145375147042379691 18794913223 18794913474 (by norm_num) I0 L0 H0
      (resEqT_spec chunk709)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 144978946 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg710 : (∀ t : ℝ, 1000000 ≤ t → t < 145791098 → RtT 2 1 1 10 t) ∧ InvT 145791098
  145778116336446402 145779193111024337 ∧
    ((18797685198 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((145791098 : ℕ) : ℝ) ∧ Real.log
      ((145791098 : ℕ) : ℝ) ≤ ((18797685442 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg709
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs710 145387529 145374071882644711 145375147042379691 18794913223 18794913474 145791098
      145778116336446402 145779193111024337 18797685198 18797685442 (by norm_num) I0 L0 H0
      (resEqT_spec chunk710)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 145387529 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg711 : (∀ t : ℝ, 1000000 ≤ t → t < 146200828 → RtT 2 1 1 10 t) ∧ InvT 146200828
  146189627597745653 146190706083675700 ∧
    ((18800491641 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((146200828 : ℕ) : ℝ) ∧ Real.log
      ((146200828 : ℕ) : ℝ) ≤ ((18800491893 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg710
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs711 145791098 145778116336446402 145779193111024337 18797685198 18797685442 146200828
      146189627597745653 146190706083675700 18800491641 18800491893 (by norm_num) I0 L0 H0
      (resEqT_spec chunk711)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 145791098 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg712 : (∀ t : ℝ, 1000000 ≤ t → t < 146609232 → RtT 2 1 1 10 t) ∧ InvT 146609232
  146597063617264911 146598143835091952 ∧
    ((18803281192 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((146609232 : ℕ) : ℝ) ∧ Real.log
      ((146609232 : ℕ) : ℝ) ≤ ((18803281449 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg711
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs712 146200828 146189627597745653 146190706083675700 18800491641 18800491893 146609232
      146597063617264911 146598143835091952 18803281192 18803281449 (by norm_num) I0 L0 H0
      (resEqT_spec chunk712)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 146200828 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg713 : (∀ t : ℝ, 1000000 ≤ t → t < 147014302 → RtT 2 1 1 10 t) ∧ InvT 147014302
  147003864047797166 147004945976446008 ∧
    ((18806040309 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((147014302 : ℕ) : ℝ) ∧ Real.log
      ((147014302 : ℕ) : ℝ) ≤ ((18806040555 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg712
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs713 146609232 146597063617264911 146598143835091952 18803281192 18803281449 147014302
      147003864047797166 147004945976446008 18806040309 18806040555 (by norm_num) I0 L0 H0
      (resEqT_spec chunk713)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 146609232 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg714 : (∀ t : ℝ, 1000000 ≤ t → t < 147425866 → RtT 2 1 1 10 t) ∧ InvT 147425866
  147414241470328271 147415324928359389 ∧
    ((18808835889 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((147425866 : ℕ) : ℝ) ∧ Real.log
      ((147425866 : ℕ) : ℝ) ≤ ((18808836120 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg713
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs714 147014302 147003864047797166 147004945976446008 18806040309 18806040555 147425866
      147414241470328271 147415324928359389 18808835889 18808836120 (by norm_num) I0 L0 H0
      (resEqT_spec chunk714)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 147014302 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg715 : (∀ t : ℝ, 1000000 ≤ t → t < 147833220 → RtT 2 1 1 10 t) ∧ InvT 147833220
  147821820316351488 147822905353345607 ∧
    ((18811595186 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((147833220 : ℕ) : ℝ) ∧ Real.log
      ((147833220 : ℕ) : ℝ) ≤ ((18811595423 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg714
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs715 147425866 147414241470328271 147415324928359389 18808835889 18808836120 147833220
      147821820316351488 147822905353345607 18811595186 18811595423 (by norm_num) I0 L0 H0
      (resEqT_spec chunk715)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 147425866 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg716 : (∀ t : ℝ, 1000000 ≤ t → t < 148237422 → RtT 2 1 1 10 t) ∧ InvT 148237422
  148226298120728638 148227384748668278 ∧
    ((18814325630 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((148237422 : ℕ) : ℝ) ∧ Real.log
      ((148237422 : ℕ) : ℝ) ≤ ((18814325868 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg715
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs716 147833220 147821820316351488 147822905353345607 18811595186 18811595423 148237422
      148226298120728638 148227384748668278 18814325630 18814325868 (by norm_num) I0 L0 H0
      (resEqT_spec chunk716)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 147833220 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg717 : (∀ t : ℝ, 1000000 ≤ t → t < 148642960 → RtT 2 1 1 10 t) ∧ InvT 148642960
  148632302348460126 148633390617932425 ∧
    ((18817057627 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((148642960 : ℕ) : ℝ) ∧ Real.log
      ((148642960 : ℕ) : ℝ) ≤ ((18817057867 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg716
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs717 148237422 148226298120728638 148227384748668278 18814325630 18814325868 148642960
      148632302348460126 148633390617932425 18817057627 18817057867 (by norm_num) I0 L0 H0
      (resEqT_spec chunk717)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 148237422 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg718 : (∀ t : ℝ, 1000000 ≤ t → t < 149044662 → RtT 2 1 1 10 t) ∧ InvT 149044662
  149033660555648202 149034750383989813 ∧
    ((18819756447 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((149044662 : ℕ) : ℝ) ∧ Real.log
      ((149044662 : ℕ) : ℝ) ≤ ((18819756682 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg717
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs718 148642960 148632302348460126 148633390617932425 18817057627 18817057867 149044662
      149033660555648202 149034750383989813 18819756447 18819756682 (by norm_num) I0 L0 H0
      (resEqT_spec chunk718)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 148642960 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg719 : (∀ t : ℝ, 1000000 ≤ t → t < 149447470 → RtT 2 1 1 10 t) ∧ InvT 149447470
  149435546832944292 149436638359640228 ∧
    ((18822455395 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((149447470 : ℕ) : ℝ) ∧ Real.log
      ((149447470 : ℕ) : ℝ) ≤ ((18822455638 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg718
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs719 149044662 149033660555648202 149034750383989813 18819756447 18819756682 149447470
      149435546832944292 149436638359640228 18822455395 18822455638 (by norm_num) I0 L0 H0
      (resEqT_spec chunk719)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 149044662 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
