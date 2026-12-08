/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0480
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0496
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0512
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0528
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0544
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0560
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0576
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0592
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage03

/-! Sieve estimates for checkpoints 480 through 599. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg480 : (∀ t : ℝ, 1000000 ≤ t → t < 71442738 → RtT 2 1 1 10 t) ∧ InvT 71442738
  71434720684525763 71435475670526142 ∧
    ((18084406552 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((71442738 : ℕ) : ℝ) ∧ Real.log ((71442738
      : ℕ) : ℝ) ≤ ((18084407088 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg479
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs480 71122836 71113727032874834 71114480021346405 18079918759 18079919293 71442738
      71434720684525763 71435475670526142 18084406552 18084407088 (by norm_num) I0 L0 H0
      (resEqT_spec chunk480)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 71122836 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg481 : (∀ t : ℝ, 1000000 ≤ t → t < 71741950 → RtT 2 1 1 10 t) ∧ InvT 71741950
  71734033142297352 71734789864208712 ∧
    ((18088585976 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((71741950 : ℕ) : ℝ) ∧ Real.log ((71741950
      : ℕ) : ℝ) ≤ ((18088586445 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg480
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs481 71442738 71434720684525763 71435475670526142 18084406552 18084407088 71741950
      71734033142297352 71734789864208712 18088585976 18088586445 (by norm_num) I0 L0 H0
      (resEqT_spec chunk481)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 71442738 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg482 : (∀ t : ℝ, 1000000 ≤ t → t < 72068177 → RtT 2 1 1 10 t) ∧ InvT 72068177
  72059613367373447 72060372136748104 ∧
    ((18093122860 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((72068177 : ℕ) : ℝ) ∧ Real.log ((72068177
      : ℕ) : ℝ) ≤ ((18093123405 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg481
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs482 71741950 71734033142297352 71734789864208712 18088585976 18088586445 72068177
      72059613367373447 72060372136748104 18093122860 18093123405 (by norm_num) I0 L0 H0
      (resEqT_spec chunk482)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 71741950 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg483 : (∀ t : ℝ, 1000000 ≤ t → t < 72347968 → RtT 2 1 1 10 t) ∧ InvT 72347968
  72342112672370599 72342872982167736 ∧
    ((18096997717 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((72347968 : ℕ) : ℝ) ∧ Real.log ((72347968
      : ℕ) : ℝ) ≤ ((18096998130 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg482
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs483 72068177 72059613367373447 72060372136748104 18093122860 18093123405 72347968
      72342112672370599 72342872982167736 18096997717 18096998130 (by norm_num) I0 L0 H0
      (resEqT_spec chunk483)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 72068177 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg484 : (∀ t : ℝ, 1000000 ≤ t → t < 72603576 → RtT 2 1 1 10 t) ∧ InvT 72603576
  72596725429701095 72597486984880370 ∧
    ((18100524559 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((72603576 : ℕ) : ℝ) ∧ Real.log ((72603576
      : ℕ) : ℝ) ≤ ((18100524909 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg483
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs484 72347968 72342112672370599 72342872982167736 18096997717 18096998130 72603576
      72596725429701095 72597486984880370 18100524559 18100524909 (by norm_num) I0 L0 H0
      (resEqT_spec chunk484)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 72347968 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg485 : (∀ t : ℝ, 1000000 ≤ t → t < 72885450 → RtT 2 1 1 10 t) ∧ InvT 72885450
  72878942141037486 72879705213201870 ∧
    ((18104399382 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((72885450 : ℕ) : ℝ) ∧ Real.log ((72885450
      : ℕ) : ℝ) ≤ ((18104399793 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg484
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs485 72603576 72596725429701095 72597486984880370 18100524559 18100524909 72885450
      72878942141037486 72879705213201870 18104399382 18104399793 (by norm_num) I0 L0 H0
      (resEqT_spec chunk485)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 72603576 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg486 : (∀ t : ℝ, 1000000 ≤ t → t < 73136208 → RtT 2 1 1 10 t) ∧ InvT 73136208
  73129856080480251 73130620346522160 ∧
    ((18107833956 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((73136208 : ℕ) : ℝ) ∧ Real.log ((73136208
      : ℕ) : ℝ) ≤ ((18107834289 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg485
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs486 72885450 72878942141037486 72879705213201870 18104399382 18104399793 73136208
      73129856080480251 73130620346522160 18107833956 18107834289 (by norm_num) I0 L0 H0
      (resEqT_spec chunk486)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 72885450 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg487 : (∀ t : ℝ, 1000000 ≤ t → t < 73421752 → RtT 2 1 1 10 t) ∧ InvT 73421752
  73414088377174520 73414854177203558 ∧
    ((18111730589 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((73421752 : ℕ) : ℝ) ∧ Real.log ((73421752
      : ℕ) : ℝ) ≤ ((18111731005 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg486
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs487 73136208 73129856080480251 73130620346522160 18107833956 18107834289 73421752
      73414088377174520 73414854177203558 18111730589 18111731005 (by norm_num) I0 L0 H0
      (resEqT_spec chunk487)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 73136208 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg488 : (∀ t : ℝ, 1000000 ≤ t → t < 73711422 → RtT 2 1 1 10 t) ∧ InvT 73711422
  73705265387366548 73706032782108101 ∧
    ((18115668109 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((73711422 : ℕ) : ℝ) ∧ Real.log ((73711422
      : ℕ) : ℝ) ≤ ((18115668535 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg487
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs488 73421752 73414088377174520 73414854177203558 18111730589 18111731005 73711422
      73705265387366548 73706032782108101 18115668109 18115668535 (by norm_num) I0 L0 H0
      (resEqT_spec chunk488)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 73421752 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg489 : (∀ t : ℝ, 1000000 ≤ t → t < 73977790 → RtT 2 1 1 10 t) ∧ InvT 73977790
  73971174912335640 73971943634970809 ∧
    ((18119275292 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((73977790 : ℕ) : ℝ) ∧ Real.log ((73977790
      : ℕ) : ℝ) ≤ ((18119275654 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg488
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs489 73711422 73705265387366548 73706032782108101 18115668109 18115668535 73977790
      73971174912335640 73971943634970809 18119275292 18119275654 (by norm_num) I0 L0 H0
      (resEqT_spec chunk489)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 73711422 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg490 : (∀ t : ℝ, 1000000 ≤ t → t < 74295152 → RtT 2 1 1 10 t) ∧ InvT 74295152
  74286142351685046 74286912952955591 ∧
    ((18123556010 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((74295152 : ℕ) : ℝ) ∧ Real.log ((74295152
      : ℕ) : ℝ) ≤ ((18123556508 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg489
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs490 73977790 73971174912335640 73971943634970809 18119275292 18119275654 74295152
      74286142351685046 74286912952955591 18123556010 18123556508 (by norm_num) I0 L0 H0
      (resEqT_spec chunk490)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 73977790 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg491 : (∀ t : ℝ, 1000000 ≤ t → t < 74629409 → RtT 2 1 1 10 t) ∧ InvT 74629409
  74620526063995615 74621298741236524 ∧
    ((18128044944 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((74629409 : ℕ) : ℝ) ∧ Real.log ((74629409
      : ℕ) : ℝ) ≤ ((18128045480 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg490
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs491 74295152 74286142351685046 74286912952955591 18123556010 18123556508 74629409
      74620526063995615 74621298741236524 18128044944 18128045480 (by norm_num) I0 L0 H0
      (resEqT_spec chunk491)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 74295152 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg492 : (∀ t : ℝ, 1000000 ≤ t → t < 74962690 → RtT 2 1 1 10 t) ∧ InvT 74962690
  74953904532870681 74954679264631296 ∧
    ((18132500816 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((74962690 : ℕ) : ℝ) ∧ Real.log ((74962690
      : ℕ) : ℝ) ≤ ((18132501343 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg491
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs492 74629409 74620526063995615 74621298741236524 18128044944 18128045480 74962690
      74953904532870681 74954679264631296 18132500816 18132501343 (by norm_num) I0 L0 H0
      (resEqT_spec chunk492)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 74629409 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg493 : (∀ t : ℝ, 1000000 ≤ t → t < 75291030 → RtT 2 1 1 10 t) ∧ InvT 75291030
  75283030081268328 75283806803576953 ∧
    ((18136871309 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((75291030 : ℕ) : ℝ) ∧ Real.log ((75291030
      : ℕ) : ℝ) ≤ ((18136871815 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg492
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs493 74962690 74953904532870681 74954679264631296 18132500816 18132501343 75291030
      75283030081268328 75283806803576953 18136871309 18136871815 (by norm_num) I0 L0 H0
      (resEqT_spec chunk493)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 74962690 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg494 : (∀ t : ℝ, 1000000 ≤ t → t < 75585946 → RtT 2 1 1 10 t) ∧ InvT 75585946
  75578583257219956 75579361579437814 ∧
    ((18140780718 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((75585946 : ℕ) : ℝ) ∧ Real.log ((75585946
      : ℕ) : ℝ) ≤ ((18140781134 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg493
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs494 75291030 75283030081268328 75283806803576953 18136871309 18136871815 75585946
      75578583257219956 75579361579437814 18140780718 18140781134 (by norm_num) I0 L0 H0
      (resEqT_spec chunk494)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 75291030 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg495 : (∀ t : ℝ, 1000000 ≤ t → t < 75876180 → RtT 2 1 1 10 t) ∧ InvT 75876180
  75870008740209335 75870788607969277 ∧
    ((18144613162 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((75876180 : ℕ) : ℝ) ∧ Real.log ((75876180
      : ℕ) : ℝ) ≤ ((18144613563 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg494
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs495 75585946 75578583257219956 75579361579437814 18140780718 18140781134 75876180
      75870008740209335 75870788607969277 18144613162 18144613563 (by norm_num) I0 L0 H0
      (resEqT_spec chunk495)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 75585946 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg496 : (∀ t : ℝ, 1000000 ≤ t → t < 76116016 → RtT 2 1 1 10 t) ∧ InvT 76116016
  76110136760090257 76110917676759846 ∧
    ((18147769121 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((76116016 : ℕ) : ℝ) ∧ Real.log ((76116016
      : ℕ) : ℝ) ≤ ((18147769404 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg495
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs496 75876180 75870008740209335 75870788607969277 18144613162 18144613563 76116016
      76110136760090257 76110917676759846 18147769121 18147769404 (by norm_num) I0 L0 H0
      (resEqT_spec chunk496)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 75876180 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg497 : (∀ t : ℝ, 1000000 ≤ t → t < 76380390 → RtT 2 1 1 10 t) ∧ InvT 76380390
  76373739576825169 76374521764410040 ∧
    ((18151236377 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((76380390 : ℕ) : ℝ) ∧ Real.log ((76380390
      : ℕ) : ℝ) ≤ ((18151236712 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg496
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs497 76116016 76110136760090257 76110917676759846 18147769121 18147769404 76380390
      76373739576825169 76374521764410040 18151236377 18151236712 (by norm_num) I0 L0 H0
      (resEqT_spec chunk497)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 76116016 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg498 : (∀ t : ℝ, 1000000 ≤ t → t < 76692015 → RtT 2 1 1 10 t) ∧ InvT 76692015
  76683306493799585 76684090430566840 ∧
    ((18155307930 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((76692015 : ℕ) : ℝ) ∧ Real.log ((76692015
      : ℕ) : ℝ) ≤ ((18155308380 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg497
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs498 76380390 76373739576825169 76374521764410040 18151236377 18151236712 76692015
      76683306493799585 76684090430566840 18155307930 18155308380 (by norm_num) I0 L0 H0
      (resEqT_spec chunk498)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 76380390 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg499 : (∀ t : ℝ, 1000000 ≤ t → t < 77026980 → RtT 2 1 1 10 t) ∧ InvT 77026980
  77019201048904736 77019987008090115 ∧
    ((18159666055 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((77026980 : ℕ) : ℝ) ∧ Real.log ((77026980
      : ℕ) : ℝ) ≤ ((18159666559 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg498
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs499 76692015 76683306493799585 76684090430566840 18155307930 18155308380 77026980
      77019201048904736 77019987008090115 18159666055 18159666559 (by norm_num) I0 L0 H0
      (resEqT_spec chunk499)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 76692015 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg500 : (∀ t : ℝ, 1000000 ≤ t → t < 77360806 → RtT 2 1 1 10 t) ∧ InvT 77360806
  77352705816312662 77353493766914846 ∧
    ((18163990577 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((77360806 : ℕ) : ℝ) ∧ Real.log ((77360806
      : ℕ) : ℝ) ≤ ((18163991076 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg499
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs500 77026980 77019201048904736 77019987008090115 18159666055 18159666559 77360806
      77352705816312662 77353493766914846 18163990577 18163991076 (by norm_num) I0 L0 H0
      (resEqT_spec chunk500)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 77026980 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg501 : (∀ t : ℝ, 1000000 ≤ t → t < 77702029 → RtT 2 1 1 10 t) ∧ InvT 77702029
  77692158238359845 77692948251816505 ∧
    ((18168391670 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((77702029 : ℕ) : ℝ) ∧ Real.log ((77702029
      : ℕ) : ℝ) ≤ ((18168392186 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg500
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs501 77360806 77352705816312662 77353493766914846 18163990577 18163991076 77702029
      77692158238359845 77692948251816505 18168391670 18168392186 (by norm_num) I0 L0 H0
      (resEqT_spec chunk501)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 77360806 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg502 : (∀ t : ℝ, 1000000 ≤ t → t < 78036692 → RtT 2 1 1 10 t) ∧ InvT 78036692
  78027730779273075 78028522783943245 ∧
    ((18172689436 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((78036692 : ℕ) : ℝ) ∧ Real.log ((78036692
      : ℕ) : ℝ) ≤ ((18172689932 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg501
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs502 77702029 77692158238359845 77692948251816505 18168391670 18168392186 78036692
      78027730779273075 78028522783943245 18172689436 18172689932 (by norm_num) I0 L0 H0
      (resEqT_spec chunk502)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 77702029 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg503 : (∀ t : ℝ, 1000000 ≤ t → t < 78372562 → RtT 2 1 1 10 t) ∧ InvT 78372562
  78362401170496951 78363195164103876 ∧
    ((18176984203 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((78372562 : ℕ) : ℝ) ∧ Real.log ((78372562
      : ℕ) : ℝ) ≤ ((18176984697 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg502
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs503 78036692 78027730779273075 78028522783943245 18172689436 18172689932 78372562
      78362401170496951 78363195164103876 18176984203 18176984697 (by norm_num) I0 L0 H0
      (resEqT_spec chunk503)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 78036692 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg504 : (∀ t : ℝ, 1000000 ≤ t → t < 78651908 → RtT 2 1 1 10 t) ∧ InvT 78651908
  78641062807636346 78641858172158946 ∧
    ((18180542272 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((78651908 : ℕ) : ℝ) ∧ Real.log ((78651908
      : ℕ) : ℝ) ≤ ((18180542623 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg503
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs504 78372562 78362401170496951 78363195164103876 18176984203 18176984697 78651908
      78641062807636346 78641858172158946 18180542272 18180542623 (by norm_num) I0 L0 H0
      (resEqT_spec chunk504)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 78372562 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg505 : (∀ t : ℝ, 1000000 ≤ t → t < 78940420 → RtT 2 1 1 10 t) ∧ InvT 78940420
  78929307165082526 78930103987869745 ∧
    ((18184203758 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((78940420 : ℕ) : ℝ) ∧ Real.log ((78940420
      : ℕ) : ℝ) ≤ ((18184204135 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg504
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs505 78651908 78641062807636346 78641858172158946 18180542272 18180542623 78940420
      78929307165082526 78930103987869745 18184203758 18184204135 (by norm_num) I0 L0 H0
      (resEqT_spec chunk505)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 78651908 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg506 : (∀ t : ℝ, 1000000 ≤ t → t < 79220841 → RtT 2 1 1 10 t) ∧ InvT 79220841
  79210261632258322 79211059830196386 ∧
    ((18187749792 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((79220841 : ℕ) : ℝ) ∧ Real.log ((79220841
      : ℕ) : ℝ) ≤ ((18187750143 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg505
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs506 78940420 78929307165082526 78930103987869745 18184203758 18184204135 79220841
      79210261632258322 79211059830196386 18187749792 18187750143 (by norm_num) I0 L0 H0
      (resEqT_spec chunk506)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 78940420 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg507 : (∀ t : ℝ, 1000000 ≤ t → t < 79489018 → RtT 2 1 1 10 t) ∧ InvT 79489018
  79477936862946399 79478736311340027 ∧
    ((18191129271 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((79489018 : ℕ) : ℝ) ∧ Real.log ((79489018
      : ℕ) : ℝ) ≤ ((18191129590 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg506
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs507 79220841 79210261632258322 79211059830196386 18187749792 18187750143 79489018
      79477936862946399 79478736311340027 18191129271 18191129590 (by norm_num) I0 L0 H0
      (resEqT_spec chunk507)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 79220841 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg508 : (∀ t : ℝ, 1000000 ≤ t → t < 79767544 → RtT 2 1 1 10 t) ∧ InvT 79767544
  79756214409365458 79757015200366048 ∧
    ((18194627090 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((79767544 : ℕ) : ℝ) ∧ Real.log ((79767544
      : ℕ) : ℝ) ≤ ((18194627435 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg507
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs508 79489018 79477936862946399 79478736311340027 18191129271 18191129590 79767544
      79756214409365458 79757015200366048 18194627090 18194627435 (by norm_num) I0 L0 H0
      (resEqT_spec chunk508)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 79489018 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg509 : (∀ t : ℝ, 1000000 ≤ t → t < 80028961 → RtT 2 1 1 10 t) ∧ InvT 80028961
  80016292902026158 80017094869907625 ∧
    ((18197898988 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((80028961 : ℕ) : ℝ) ∧ Real.log ((80028961
      : ℕ) : ℝ) ≤ ((18197899294 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg508
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs509 79767544 79756214409365458 79757015200366048 18194627090 18194627435 80028961
      80016292902026158 80017094869907625 18197898988 18197899294 (by norm_num) I0 L0 H0
      (resEqT_spec chunk509)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 79767544 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg510 : (∀ t : ℝ, 1000000 ≤ t → t < 80248941 → RtT 2 1 1 10 t) ∧ InvT 80248941
  80236776659560834 80237579464180326 ∧
    ((18200644008 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((80248941 : ℕ) : ℝ) ∧ Real.log ((80248941
      : ℕ) : ℝ) ≤ ((18200644239 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg509
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs510 80028961 80016292902026158 80017094869907625 18197898988 18197899294 80248941
      80236776659560834 80237579464180326 18200644008 18200644239 (by norm_num) I0 L0 H0
      (resEqT_spec chunk510)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 80028961 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg511 : (∀ t : ℝ, 1000000 ≤ t → t < 80505874 → RtT 2 1 1 10 t) ∧ InvT 80505874
  80495102325449019 80495906269661699 ∧
    ((18203840560 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((80505874 : ℕ) : ℝ) ∧ Real.log ((80505874
      : ℕ) : ℝ) ≤ ((18203840858 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg510
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs511 80248941 80236776659560834 80237579464180326 18200644008 18200644239 80505874
      80495102325449019 80495906269661699 18203840560 18203840858 (by norm_num) I0 L0 H0
      (resEqT_spec chunk511)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 80248941 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg512 : (∀ t : ℝ, 1000000 ≤ t → t < 80761796 → RtT 2 1 1 10 t) ∧ InvT 80761796
  80750760709575856 80751565772847962 ∧
    ((18207014447 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((80761796 : ℕ) : ℝ) ∧ Real.log ((80761796
      : ℕ) : ℝ) ≤ ((18207014736 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg511
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs512 80505874 80495102325449019 80495906269661699 18203840560 18203840858 80761796
      80750760709575856 80751565772847962 18207014447 18207014736 (by norm_num) I0 L0 H0
      (resEqT_spec chunk512)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 80505874 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg513 : (∀ t : ℝ, 1000000 ≤ t → t < 81065050 → RtT 2 1 1 10 t) ∧ InvT 81065050
  81056177692671806 81056984343186667 ∧
    ((18210762284 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((81065050 : ℕ) : ℝ) ∧ Real.log ((81065050
      : ℕ) : ℝ) ≤ ((18210762676 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg512
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs513 80761796 80750760709575856 80751565772847962 18207014447 18207014736 81065050
      81056177692671806 81056984343186667 18210762284 18210762676 (by norm_num) I0 L0 H0
      (resEqT_spec chunk513)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 80761796 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg514 : (∀ t : ℝ, 1000000 ≤ t → t < 81391786 → RtT 2 1 1 10 t) ∧ InvT 81391786
  81383551316637153 81384359781888242 ∧
    ((18214784697 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((81391786 : ℕ) : ℝ) ∧ Real.log ((81391786
      : ℕ) : ℝ) ≤ ((18214785137 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg513
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs514 81065050 81056177692671806 81056984343186667 18210762284 18210762676 81391786
      81383551316637153 81384359781888242 18214784697 18214785137 (by norm_num) I0 L0 H0
      (resEqT_spec chunk514)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 81065050 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg515 : (∀ t : ℝ, 1000000 ≤ t → t < 81711088 → RtT 2 1 1 10 t) ∧ InvT 81711088
  81703345376691112 81704155566907345 ∧
    ((18218700058 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((81711088 : ℕ) : ℝ) ∧ Real.log ((81711088
      : ℕ) : ℝ) ≤ ((18218700474 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg514
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs515 81391786 81383551316637153 81384359781888242 18214784697 18214785137 81711088
      81703345376691112 81704155566907345 18218700058 18218700474 (by norm_num) I0 L0 H0
      (resEqT_spec chunk515)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 81391786 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg516 : (∀ t : ℝ, 1000000 ≤ t → t < 82047882 → RtT 2 1 1 10 t) ∧ InvT 82047882
  82040647294413963 82041459396007512 ∧
    ((18222813332 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((82047882 : ℕ) : ℝ) ∧ Real.log ((82047882
      : ℕ) : ℝ) ≤ ((18222813788 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg515
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs516 81711088 81703345376691112 81704155566907345 18218700058 18218700474 82047882
      82040647294413963 82041459396007512 18222813332 18222813788 (by norm_num) I0 L0 H0
      (resEqT_spec chunk516)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 81711088 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg517 : (∀ t : ℝ, 1000000 ≤ t → t < 82375689 → RtT 2 1 1 10 t) ∧ InvT 82375689
  82366560666932538 82367374566943425 ∧
    ((18226800701 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((82375689 : ℕ) : ℝ) ∧ Real.log ((82375689
      : ℕ) : ℝ) ≤ ((18226801132 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg516
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs517 82047882 82040647294413963 82041459396007512 18222813332 18222813788 82375689
      82366560666932538 82367374566943425 18226800701 18226801132 (by norm_num) I0 L0 H0
      (resEqT_spec chunk517)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 82047882 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg518 : (∀ t : ℝ, 1000000 ≤ t → t < 82729318 → RtT 2 1 1 10 t) ∧ InvT 82729318
  82720912144170730 82721728131492330 ∧
    ((18231084364 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((82729318 : ℕ) : ℝ) ∧ Real.log ((82729318
      : ℕ) : ℝ) ≤ ((18231084849 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg517
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs518 82375689 82366560666932538 82367374566943425 18226800701 18226801132 82729318
      82720912144170730 82721728131492330 18231084364 18231084849 (by norm_num) I0 L0 H0
      (resEqT_spec chunk518)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 82375689 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg519 : (∀ t : ℝ, 1000000 ≤ t → t < 83041506 → RtT 2 1 1 10 t) ∧ InvT 83041506
  83034500182444497 83035317800971199 ∧
    ((18234850915 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((83041506 : ℕ) : ℝ) ∧ Real.log ((83041506
      : ℕ) : ℝ) ≤ ((18234851308 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg518
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs519 82729318 82720912144170730 82721728131492330 18231084364 18231084849 83041506
      83034500182444497 83035317800971199 18234850915 18234851308 (by norm_num) I0 L0 H0
      (resEqT_spec chunk519)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 82729318 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg520 : (∀ t : ℝ, 1000000 ≤ t → t < 83384435 → RtT 2 1 1 10 t) ∧ InvT 83384435
  83374854850784580 83375674401565862 ∧
    ((18238971988 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((83384435 : ℕ) : ℝ) ∧ Real.log ((83384435
      : ℕ) : ℝ) ≤ ((18238972449 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg519
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs520 83041506 83034500182444497 83035317800971199 18234850915 18234851308 83384435
      83374854850784580 83375674401565862 18238971988 18238972449 (by norm_num) I0 L0 H0
      (resEqT_spec chunk520)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 83041506 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg521 : (∀ t : ℝ, 1000000 ≤ t → t < 83719756 → RtT 2 1 1 10 t) ∧ InvT 83719756
  83709156326988248 83709977724443870 ∧
    ((18242985322 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((83719756 : ℕ) : ℝ) ∧ Real.log ((83719756
      : ℕ) : ℝ) ≤ ((18242985758 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg520
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs521 83384435 83374854850784580 83375674401565862 18238971988 18238972449 83719756
      83709156326988248 83709977724443870 18242985322 18242985758 (by norm_num) I0 L0 H0
      (resEqT_spec chunk521)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 83384435 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg522 : (∀ t : ℝ, 1000000 ≤ t → t < 84050058 → RtT 2 1 1 10 t) ∧ InvT 84050058
  84042180506854536 84043003714923621 ∧
    ((18246922896 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((84050058 : ℕ) : ℝ) ∧ Real.log ((84050058
      : ℕ) : ℝ) ≤ ((18246923322 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg521
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs522 83719756 83709156326988248 83709977724443870 18242985322 18242985758 84050058
      84042180506854536 84043003714923621 18246922896 18246923322 (by norm_num) I0 L0 H0
      (resEqT_spec chunk522)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 83719756 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg523 : (∀ t : ℝ, 1000000 ≤ t → t < 84396405 → RtT 2 1 1 10 t) ∧ InvT 84396405
  84386446676205845 84387271830339306 ∧
    ((18251035133 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((84396405 : ℕ) : ℝ) ∧ Real.log ((84396405
      : ℕ) : ℝ) ≤ ((18251035595 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg522
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs523 84050058 84042180506854536 84043003714923621 18246922896 18246923322 84396405
      84386446676205845 84387271830339306 18251035133 18251035595 (by norm_num) I0 L0 H0
      (resEqT_spec chunk523)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 84050058 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg524 : (∀ t : ℝ, 1000000 ≤ t → t < 84734011 → RtT 2 1 1 10 t) ∧ InvT 84734011
  84723761745903430 84724588753443448 ∧
    ((18255027407 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((84734011 : ℕ) : ℝ) ∧ Real.log ((84734011
      : ℕ) : ℝ) ≤ ((18255027841 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg523
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs524 84396405 84386446676205845 84387271830339306 18251035133 18251035595 84734011
      84723761745903430 84724588753443448 18255027407 18255027841 (by norm_num) I0 L0 H0
      (resEqT_spec chunk524)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 84396405 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg525 : (∀ t : ℝ, 1000000 ≤ t → t < 85040684 → RtT 2 1 1 10 t) ∧ InvT 85040684
  85028613536554781 85029442061971305 ∧
    ((18258640151 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((85040684 : ℕ) : ℝ) ∧ Real.log ((85040684
      : ℕ) : ℝ) ≤ ((18258640520 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg524
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs525 84734011 84723761745903430 84724588753443448 18255027407 18255027841 85040684
      85028613536554781 85029442061971305 18258640151 18258640520 (by norm_num) I0 L0 H0
      (resEqT_spec chunk525)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 84734011 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg526 : (∀ t : ℝ, 1000000 ≤ t → t < 85295621 → RtT 2 1 1 10 t) ∧ InvT 85295621
  85283177563830565 85284007135709601 ∧
    ((18261633548 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((85295621 : ℕ) : ℝ) ∧ Real.log ((85295621
      : ℕ) : ℝ) ≤ ((18261633810 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg525
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs526 85040684 85028613536554781 85029442061971305 18258640151 18258640520 85295621
      85283177563830565 85284007135709601 18261633548 18261633810 (by norm_num) I0 L0 H0
      (resEqT_spec chunk526)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 85040684 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg527 : (∀ t : ℝ, 1000000 ≤ t → t < 85583188 → RtT 2 1 1 10 t) ∧ InvT 85583188
  85572120738867711 85572951654323640 ∧
    ((18264999257 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((85583188 : ℕ) : ℝ) ∧ Real.log ((85583188
      : ℕ) : ℝ) ≤ ((18264999581 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg526
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs527 85295621 85283177563830565 85284007135709601 18261633548 18261633810 85583188
      85572120738867711 85572951654323640 18264999257 18264999581 (by norm_num) I0 L0 H0
      (resEqT_spec chunk527)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 85295621 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg528 : (∀ t : ℝ, 1000000 ≤ t → t < 85875485 → RtT 2 1 1 10 t) ∧ InvT 85875485
  85864277749503849 85865110031863055 ∧
    ((18268408795 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((85875485 : ℕ) : ℝ) ∧ Real.log ((85875485
      : ℕ) : ℝ) ≤ ((18268409118 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg527
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs528 85583188 85572120738867711 85572951654323640 18264999257 18264999581 85875485
      85864277749503849 85865110031863055 18268408795 18268409118 (by norm_num) I0 L0 H0
      (resEqT_spec chunk528)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 85583188 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg529 : (∀ t : ℝ, 1000000 ≤ t → t < 86179421 → RtT 2 1 1 10 t) ∧ InvT 86179421
  86168091713945248 86168925469598103 ∧
    ((18271941795 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((86179421 : ℕ) : ℝ) ∧ Real.log ((86179421
      : ℕ) : ℝ) ≤ ((18271942147 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg528
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs529 85875485 85864277749503849 85865110031863055 18268408795 18268409118 86179421
      86168091713945248 86168925469598103 18271941795 18271942147 (by norm_num) I0 L0 H0
      (resEqT_spec chunk529)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 85875485 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg530 : (∀ t : ℝ, 1000000 ≤ t → t < 86459291 → RtT 2 1 1 10 t) ∧ InvT 86459291
  86448170067702747 86449005068852960 ∧
    ((18275184087 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((86459291 : ℕ) : ℝ) ∧ Real.log ((86459291
      : ℕ) : ℝ) ≤ ((18275184388 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg529
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs530 86179421 86168091713945248 86168925469598103 18271941795 18271942147 86459291
      86448170067702747 86449005068852960 18275184087 18275184388 (by norm_num) I0 L0 H0
      (resEqT_spec chunk530)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 86179421 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg531 : (∀ t : ℝ, 1000000 ≤ t → t < 86768221 → RtT 2 1 1 10 t) ∧ InvT 86768221
  86757287651992802 86758124165956796 ∧
    ((18278750819 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((86768221 : ℕ) : ℝ) ∧ Real.log ((86768221
      : ℕ) : ℝ) ≤ ((18278751172 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg530
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs531 86459291 86448170067702747 86449005068852960 18275184087 18275184388 86768221
      86757287651992802 86758124165956796 18278750819 18278751172 (by norm_num) I0 L0 H0
      (resEqT_spec chunk531)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 86459291 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg532 : (∀ t : ℝ, 1000000 ≤ t → t < 87074999 → RtT 2 1 1 10 t) ∧ InvT 87074999
  87064637295422947 87065475296961986 ∧
    ((18282280190 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((87074999 : ℕ) : ℝ) ∧ Real.log ((87074999
      : ℕ) : ℝ) ≤ ((18282280536 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg531
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs532 86768221 86757287651992802 86758124165956796 18278750819 18278751172 87074999
      87064637295422947 87065475296961986 18282280190 18282280536 (by norm_num) I0 L0 H0
      (resEqT_spec chunk532)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 86768221 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg533 : (∀ t : ℝ, 1000000 ≤ t → t < 87380665 → RtT 2 1 1 10 t) ∧ InvT 87380665
  87369303445538469 87370142911978230 ∧
    ((18285784418 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((87380665 : ℕ) : ℝ) ∧ Real.log ((87380665
      : ℕ) : ℝ) ≤ ((18285784763 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg532
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs533 87074999 87064637295422947 87065475296961986 18282280190 18282280536 87380665
      87369303445538469 87370142911978230 18285784418 18285784763 (by norm_num) I0 L0 H0
      (resEqT_spec chunk533)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 87074999 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg534 : (∀ t : ℝ, 1000000 ≤ t → t < 87642712 → RtT 2 1 1 10 t) ∧ InvT 87642712
  87630774555194471 87631615096257606 ∧
    ((18288778887 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((87642712 : ℕ) : ℝ) ∧ Real.log ((87642712
      : ℕ) : ℝ) ≤ ((18288779149 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg533
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs534 87380665 87369303445538469 87370142911978230 18285784418 18285784763 87642712
      87630774555194471 87631615096257606 18288778887 18288779149 (by norm_num) I0 L0 H0
      (resEqT_spec chunk534)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 87380665 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg535 : (∀ t : ℝ, 1000000 ≤ t → t < 87891008 → RtT 2 1 1 10 t) ∧ InvT 87891008
  87878587967889760 87879429470819918 ∧
    ((18291607938 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((87891008 : ℕ) : ℝ) ∧ Real.log ((87891008
      : ℕ) : ℝ) ≤ ((18291608180 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg534
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs535 87642712 87630774555194471 87631615096257606 18288778887 18288779149 87891008
      87878587967889760 87879429470819918 18291607938 18291608180 (by norm_num) I0 L0 H0
      (resEqT_spec chunk535)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 87642712 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg536 : (∀ t : ℝ, 1000000 ≤ t → t < 88170062 → RtT 2 1 1 10 t) ∧ InvT 88170062
  88159058604124191 88159901332691329 ∧
    ((18294777886 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((88170062 : ℕ) : ℝ) ∧ Real.log ((88170062
      : ℕ) : ℝ) ≤ ((18294778177 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg535
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs536 87891008 87878587967889760 87879429470819918 18291607938 18291608180 88170062
      88159058604124191 88159901332691329 18294777886 18294778177 (by norm_num) I0 L0 H0
      (resEqT_spec chunk536)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 87891008 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg537 : (∀ t : ℝ, 1000000 ≤ t → t < 88510945 → RtT 2 1 1 10 t) ∧ InvT 88510945
  88499888619732959 88500733157011260 ∧
    ((18298636570 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((88510945 : ℕ) : ℝ) ∧ Real.log ((88510945
      : ℕ) : ℝ) ≤ ((18298636978 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg536
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs537 88170062 88159058604124191 88159901332691329 18294777886 18294778177 88510945
      88499888619732959 88500733157011260 18298636570 18298636978 (by norm_num) I0 L0 H0
      (resEqT_spec chunk537)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 88170062 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg538 : (∀ t : ℝ, 1000000 ≤ t → t < 88784596 → RtT 2 1 1 10 t) ∧ InvT 88784596
  88772524209016124 88773369901122032 ∧
    ((18301723585 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((88784596 : ℕ) : ℝ) ∧ Real.log ((88784596
      : ℕ) : ℝ) ≤ ((18301723861 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg537
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs538 88510945 88499888619732959 88500733157011260 18298636570 18298636978 88784596
      88772524209016124 88773369901122032 18301723585 18301723861 (by norm_num) I0 L0 H0
      (resEqT_spec chunk538)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 88510945 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg539 : (∀ t : ℝ, 1000000 ≤ t → t < 89095750 → RtT 2 1 1 10 t) ∧ InvT 89095750
  89084579275344064 89085426466739285 ∧
    ((18305222023 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((89095750 : ℕ) : ℝ) ∧ Real.log ((89095750
      : ℕ) : ℝ) ≤ ((18305222370 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg538
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs539 88784596 88772524209016124 88773369901122032 18301723585 18301723861 89095750
      89084579275344064 89085426466739285 18305222023 18305222370 (by norm_num) I0 L0 H0
      (resEqT_spec chunk539)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 88784596 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg540 : (∀ t : ℝ, 1000000 ≤ t → t < 89434739 → RtT 2 1 1 10 t) ∧ InvT 89434739
  89424065552760549 89424914513031149 ∧
    ((18309019546 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((89434739 : ℕ) : ℝ) ∧ Real.log ((89434739
      : ℕ) : ℝ) ≤ ((18309019945 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg539
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs540 89095750 89084579275344064 89085426466739285 18305222023 18305222370 89434739
      89424065552760549 89424914513031149 18309019546 18309019945 (by norm_num) I0 L0 H0
      (resEqT_spec chunk540)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 89095750 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg541 : (∀ t : ℝ, 1000000 ≤ t → t < 89718051 → RtT 2 1 1 10 t) ∧ InvT 89718051
  89704674878674619 89705525063934554 ∧
    ((18312182400 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((89718051 : ℕ) : ℝ) ∧ Real.log ((89718051
      : ℕ) : ℝ) ≤ ((18312182692 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg540
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs541 89434739 89424065552760549 89424914513031149 18309019546 18309019945 89718051
      89704674878674619 89705525063934554 18312182400 18312182692 (by norm_num) I0 L0 H0
      (resEqT_spec chunk541)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 89434739 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg542 : (∀ t : ℝ, 1000000 ≤ t → t < 89910726 → RtT 2 1 1 10 t) ∧ InvT 89910726
  89896762383749254 89897613136270793 ∧
    ((18314327722 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((89910726 : ℕ) : ℝ) ∧ Real.log ((89910726
      : ℕ) : ℝ) ≤ ((18314327882 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg541
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs542 89718051 89704674878674619 89705525063934554 18312182400 18312182692 89910726
      89896762383749254 89897613136270793 18314327722 18314327882 (by norm_num) I0 L0 H0
      (resEqT_spec chunk542)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 89718051 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg543 : (∀ t : ℝ, 1000000 ≤ t → t < 90097525 → RtT 2 1 1 10 t) ∧ InvT 90097525
  90083853630666936 90084704916995787 ∧
    ((18316403177 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((90097525 : ℕ) : ℝ) ∧ Real.log ((90097525
      : ℕ) : ℝ) ≤ ((18316403329 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg542
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs543 89910726 89896762383749254 89897613136270793 18314327722 18314327882 90097525
      90083853630666936 90084704916995787 18316403177 18316403329 (by norm_num) I0 L0 H0
      (resEqT_spec chunk543)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 89910726 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg544 : (∀ t : ℝ, 1000000 ≤ t → t < 90333389 → RtT 2 1 1 10 t) ∧ InvT 90333389
  90321195802824902 90322047941612871 ∧
    ((18319017598 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((90333389 : ℕ) : ℝ) ∧ Real.log ((90333389
      : ℕ) : ℝ) ≤ ((18319017811 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg543
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs544 90097525 90083853630666936 90084704916995787 18316403177 18316403329 90333389
      90321195802824902 90322047941612871 18319017598 18319017811 (by norm_num) I0 L0 H0
      (resEqT_spec chunk544)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 90097525 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg545 : (∀ t : ℝ, 1000000 ≤ t → t < 90615040 → RtT 2 1 1 10 t) ∧ InvT 90615040
  90602269379078495 90603122716138842 ∧
    ((18322130621 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((90615040 : ℕ) : ℝ) ∧ Real.log ((90615040
      : ℕ) : ℝ) ≤ ((18322130903 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg544
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs545 90333389 90321195802824902 90322047941612871 18319017598 18319017811 90615040
      90602269379078495 90603122716138842 18322130621 18322130903 (by norm_num) I0 L0 H0
      (resEqT_spec chunk545)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 90333389 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg546 : (∀ t : ℝ, 1000000 ≤ t → t < 90876489 → RtT 2 1 1 10 t) ∧ InvT 90876489
  90863874470035010 90864728838834676 ∧
    ((18325011756 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((90876489 : ℕ) : ℝ) ∧ Real.log ((90876489
      : ℕ) : ℝ) ≤ ((18325011999 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg545
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs546 90615040 90602269379078495 90603122716138842 18322130621 18322130903 90876489
      90863874470035010 90864728838834676 18325011756 18325011999 (by norm_num) I0 L0 H0
      (resEqT_spec chunk546)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 90615040 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg547 : (∀ t : ℝ, 1000000 ≤ t → t < 91150882 → RtT 2 1 1 10 t) ∧ InvT 91150882
  91138240162841170 91139095665842600 ∧
    ((18328026602 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((91150882 : ℕ) : ℝ) ∧ Real.log ((91150882
      : ℕ) : ℝ) ≤ ((18328026866 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg546
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs547 90876489 90863874470035010 90864728838834676 18325011756 18325011999 91150882
      91138240162841170 91139095665842600 18328026602 18328026866 (by norm_num) I0 L0 H0
      (resEqT_spec chunk547)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 90876489 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg548 : (∀ t : ℝ, 1000000 ≤ t → t < 91454690 → RtT 2 1 1 10 t) ∧ InvT 91454690
  91443080439512353 91443937337337804 ∧
    ((18331354056 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((91454690 : ℕ) : ℝ) ∧ Real.log ((91454690
      : ℕ) : ℝ) ≤ ((18331354373 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg547
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs548 91150882 91138240162841170 91139095665842600 18328026602 18328026866 91454690
      91443080439512353 91443937337337804 18331354056 18331354373 (by norm_num) I0 L0 H0
      (resEqT_spec chunk548)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 91150882 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg549 : (∀ t : ℝ, 1000000 ≤ t → t < 91759139 → RtT 2 1 1 10 t) ∧ InvT 91759139
  91748452865878501 91749311155628941 ∧
    ((18334677490 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((91759139 : ℕ) : ℝ) ∧ Real.log ((91759139
      : ℕ) : ℝ) ≤ ((18334677806 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg548
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs549 91454690 91443080439512353 91443937337337804 18331354056 18331354373 91759139
      91748452865878501 91749311155628941 18334677490 18334677806 (by norm_num) I0 L0 H0
      (resEqT_spec chunk549)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 91454690 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg550 : (∀ t : ℝ, 1000000 ≤ t → t < 92045653 → RtT 2 1 1 10 t) ∧ InvT 92045653
  92033709208860837 92034568721380863 ∧
    ((18337795100 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((92045653 : ℕ) : ℝ) ∧ Real.log ((92045653
      : ℕ) : ℝ) ≤ ((18337795379 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg549
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs550 91759139 91748452865878501 91749311155628941 18334677490 18334677806 92045653
      92033709208860837 92034568721380863 18337795100 18337795379 (by norm_num) I0 L0 H0
      (resEqT_spec chunk550)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 91759139 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg551 : (∀ t : ℝ, 1000000 ≤ t → t < 92334361 → RtT 2 1 1 10 t) ∧ InvT 92334361
  92321966649491627 92322827395950365 ∧
    ((18340926765 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((92334361 : ℕ) : ℝ) ∧ Real.log ((92334361
      : ℕ) : ℝ) ≤ ((18340927051 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg550
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs551 92045653 92033709208860837 92034568721380863 18337795100 18337795379 92334361
      92321966649491627 92322827395950365 18340926765 18340927051 (by norm_num) I0 L0 H0
      (resEqT_spec chunk551)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 92045653 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg552 : (∀ t : ℝ, 1000000 ≤ t → t < 92593875 → RtT 2 1 1 10 t) ∧ InvT 92593875
  92580519629759230 92581381367969388 ∧
    ((18343733435 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((92593875 : ℕ) : ℝ) ∧ Real.log ((92593875
      : ℕ) : ℝ) ≤ ((18343733671 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg551
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs552 92334361 92321966649491627 92322827395950365 18340926765 18340927051 92593875
      92580519629759230 92581381367969388 18343733435 18343733671 (by norm_num) I0 L0 H0
      (resEqT_spec chunk552)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 92334361 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg553 : (∀ t : ℝ, 1000000 ≤ t → t < 92872255 → RtT 2 1 1 10 t) ∧ InvT 92872255
  92860247129376445 92861110019475749 ∧
    ((18346735369 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((92872255 : ℕ) : ℝ) ∧ Real.log ((92872255
      : ℕ) : ℝ) ≤ ((18346735637 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg552
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs553 92593875 92580519629759230 92581381367969388 18343733435 18343733671 92872255
      92860247129376445 92861110019475749 18346735369 18346735637 (by norm_num) I0 L0 H0
      (resEqT_spec chunk553)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 92593875 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg554 : (∀ t : ℝ, 1000000 ≤ t → t < 93125979 → RtT 2 1 1 10 t) ∧ InvT 93125979
  93112276148791384 93113139998686212 ∧
    ((18349463632 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((93125979 : ℕ) : ℝ) ∧ Real.log ((93125979
      : ℕ) : ℝ) ≤ ((18349463862 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg553
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs554 92872255 92860247129376445 92861110019475749 18346735369 18346735637 93125979
      93112276148791384 93113139998686212 18349463632 18349463862 (by norm_num) I0 L0 H0
      (resEqT_spec chunk554)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 92872255 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg555 : (∀ t : ℝ, 1000000 ≤ t → t < 93347310 → RtT 2 1 1 10 t) ∧ InvT 93347310
  93333511241832093 93334375809593864 ∧
    ((18351837516 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((93347310 : ℕ) : ℝ) ∧ Real.log ((93347310
      : ℕ) : ℝ) ≤ ((18351837702 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg554
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs555 93125979 93112276148791384 93113139998686212 18349463632 18349463862 93347310
      93333511241832093 93334375809593864 18351837516 18351837702 (by norm_num) I0 L0 H0
      (resEqT_spec chunk555)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 93125979 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg556 : (∀ t : ℝ, 1000000 ≤ t → t < 93590127 → RtT 2 1 1 10 t) ∧ InvT 93590127
  93576708178608746 93577573609484667 ∧
    ((18354435350 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((93590127 : ℕ) : ℝ) ∧ Real.log ((93590127
      : ℕ) : ℝ) ≤ ((18354435558 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg555
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs556 93347310 93333511241832093 93334375809593864 18351837516 18351837702 93590127
      93576708178608746 93577573609484667 18354435350 18354435558 (by norm_num) I0 L0 H0
      (resEqT_spec chunk556)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 93347310 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg557 : (∀ t : ℝ, 1000000 ≤ t → t < 93796666 → RtT 2 1 1 10 t) ∧ InvT 93796666
  93781518951336751 93782385001201497 ∧
    ((18356639789 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((93796666 : ℕ) : ℝ) ∧ Real.log ((93796666
      : ℕ) : ℝ) ≤ ((18356639949 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg556
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs557 93590127 93576708178608746 93577573609484667 18354435350 18354435558 93796666
      93781518951336751 93782385001201497 18356639789 18356639949 (by norm_num) I0 L0 H0
      (resEqT_spec chunk557)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 93590127 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg558 : (∀ t : ℝ, 1000000 ≤ t → t < 94001338 → RtT 2 1 1 10 t) ∧ InvT 94001338
  93987161883676353 93988028548478680 ∧
    ((18358819492 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((94001338 : ℕ) : ℝ) ∧ Real.log ((94001338
      : ℕ) : ℝ) ≤ ((18358819656 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg557
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs558 93796666 93781518951336751 93782385001201497 18356639789 18356639949 94001338
      93987161883676353 93988028548478680 18358819492 18358819656 (by norm_num) I0 L0 H0
      (resEqT_spec chunk558)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 93796666 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg559 : (∀ t : ℝ, 1000000 ≤ t → t < 94249995 → RtT 2 1 1 10 t) ∧ InvT 94249995
  94236767467896648 94237635036456934 ∧
    ((18361461222 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((94249995 : ℕ) : ℝ) ∧ Real.log ((94249995
      : ℕ) : ℝ) ≤ ((18361461437 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg558
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs559 94001338 93987161883676353 93988028548478680 18358819492 18358819656 94249995
      94236767467896648 94237635036456934 18361461222 18361461437 (by norm_num) I0 L0 H0
      (resEqT_spec chunk559)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 94001338 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg560 : (∀ t : ℝ, 1000000 ≤ t → t < 94483022 → RtT 2 1 1 10 t) ∧ InvT 94483022
  94469459192068798 94470327545599178 ∧
    ((18363930617 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((94483022 : ℕ) : ℝ) ∧ Real.log ((94483022
      : ℕ) : ℝ) ≤ ((18363930812 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg559
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs560 94249995 94236767467896648 94237635036456934 18361461222 18361461437 94483022
      94469459192068798 94470327545599178 18363930617 18363930812 (by norm_num) I0 L0 H0
      (resEqT_spec chunk560)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 94249995 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg561 : (∀ t : ℝ, 1000000 ≤ t → t < 94719130 → RtT 2 1 1 10 t) ∧ InvT 94719130
  94705047270887113 94705916427179589 ∧
    ((18366426444 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((94719130 : ℕ) : ℝ) ∧ Real.log ((94719130
      : ℕ) : ℝ) ≤ ((18366426643 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg560
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs561 94483022 94469459192068798 94470327545599178 18363930617 18363930812 94719130
      94705047270887113 94705916427179589 18366426444 18366426643 (by norm_num) I0 L0 H0
      (resEqT_spec chunk561)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 94483022 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg562 : (∀ t : ℝ, 1000000 ≤ t → t < 94995482 → RtT 2 1 1 10 t) ∧ InvT 94995482
  94984954891141105 94985825186647554 ∧
    ((18369339760 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((94995482 : ℕ) : ℝ) ∧ Real.log ((94995482
      : ℕ) : ℝ) ≤ ((18369340020 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg561
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs562 94719130 94705047270887113 94705916427179589 18366426444 18366426643 94995482
      94984954891141105 94985825186647554 18369339760 18369340020 (by norm_num) I0 L0 H0
      (resEqT_spec chunk562)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 94719130 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg563 : (∀ t : ℝ, 1000000 ≤ t → t < 95318899 → RtT 2 1 1 10 t) ∧ InvT 95318899
  95307770168946968 95308641962773241 ∧
    ((18372738499 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((95318899 : ℕ) : ℝ) ∧ Real.log ((95318899
      : ℕ) : ℝ) ≤ ((18372738820 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg562
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs563 94995482 94984954891141105 94985825186647554 18369339760 18369340020 95318899
      95307770168946968 95308641962773241 18372738499 18372738820 (by norm_num) I0 L0 H0
      (resEqT_spec chunk563)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 94995482 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg564 : (∀ t : ℝ, 1000000 ≤ t → t < 95660183 → RtT 2 1 1 10 t) ∧ InvT 95660183
  95649278275124034 95650151741424600 ∧
    ((18376312529 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((95660183 : ℕ) : ℝ) ∧ Real.log ((95660183
      : ℕ) : ℝ) ≤ ((18376312887 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg563
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs564 95318899 95307770168946968 95308641962773241 18372738499 18372738820 95660183
      95649278275124034 95650151741424600 18376312529 18376312887 (by norm_num) I0 L0 H0
      (resEqT_spec chunk564)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 95318899 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg565 : (∀ t : ℝ, 1000000 ≤ t → t < 95987343 → RtT 2 1 1 10 t) ∧ InvT 95987343
  95977178307860812 95978053305601595 ∧
    ((18379726733 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((95987343 : ℕ) : ℝ) ∧ Real.log ((95987343
      : ℕ) : ℝ) ≤ ((18379727059 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg564
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs565 95660183 95649278275124034 95650151741424600 18376312529 18376312887 95987343
      95977178307860812 95978053305601595 18379726733 18379727059 (by norm_num) I0 L0 H0
      (resEqT_spec chunk565)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 95660183 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg566 : (∀ t : ℝ, 1000000 ≤ t → t < 96314711 → RtT 2 1 1 10 t) ∧ InvT 96314711
  96302584054024790 96303460570517722 ∧
    ((18383131464 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((96314711 : ℕ) : ℝ) ∧ Real.log ((96314711
      : ℕ) : ℝ) ≤ ((18383131787 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg565
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs566 95987343 95977178307860812 95978053305601595 18379726733 18379727059 96314711
      96302584054024790 96303460570517722 18383131464 18383131787 (by norm_num) I0 L0 H0
      (resEqT_spec chunk566)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 95987343 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg567 : (∀ t : ℝ, 1000000 ≤ t → t < 96613233 → RtT 2 1 1 10 t) ∧ InvT 96613233
  96601169016705999 96602046795149537 ∧
    ((18386226140 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((96613233 : ℕ) : ℝ) ∧ Real.log ((96613233
      : ℕ) : ℝ) ≤ ((18386226417 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg566
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs567 96314711 96302584054024790 96303460570517722 18383131464 18383131787 96613233
      96601169016705999 96602046795149537 18386226140 18386226417 (by norm_num) I0 L0 H0
      (resEqT_spec chunk567)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 96314711 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg568 : (∀ t : ℝ, 1000000 ≤ t → t < 96949452 → RtT 2 1 1 10 t) ∧ InvT 96949452
  96937594278700989 96938473651945922 ∧
    ((18389700116 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((96949452 : ℕ) : ℝ) ∧ Real.log ((96949452
      : ℕ) : ℝ) ≤ ((18389700458 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg567
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs568 96613233 96601169016705999 96602046795149537 18386226140 18386226417 96949452
      96937594278700989 96938473651945922 18389700116 18389700458 (by norm_num) I0 L0 H0
      (resEqT_spec chunk568)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 96613233 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg569 : (∀ t : ℝ, 1000000 ≤ t → t < 97278983 → RtT 2 1 1 10 t) ∧ InvT 97278983
  97266689057975201 97267569966598339 ∧
    ((18393093359 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((97278983 : ℕ) : ℝ) ∧ Real.log ((97278983
      : ℕ) : ℝ) ≤ ((18393093683 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg568
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs569 96949452 96937594278700989 96938473651945922 18389700116 18389700458 97278983
      97266689057975201 97267569966598339 18393093359 18393093683 (by norm_num) I0 L0 H0
      (resEqT_spec chunk569)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 96949452 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg570 : (∀ t : ℝ, 1000000 ≤ t → t < 97596816 → RtT 2 1 1 10 t) ∧ InvT 97596816
  97586903812807265 97587786161503981 ∧
    ((18396355274 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((97596816 : ℕ) : ℝ) ∧ Real.log ((97596816
      : ℕ) : ℝ) ≤ ((18396355582 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg569
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs570 97278983 97266689057975201 97267569966598339 18393093359 18393093683 97596816
      97586903812807265 97587786161503981 18396355274 18396355582 (by norm_num) I0 L0 H0
      (resEqT_spec chunk570)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 97278983 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg571 : (∀ t : ℝ, 1000000 ≤ t → t < 97980048 → RtT 2 1 1 10 t) ∧ InvT 97980048
  97970894092522100 97971778491950679 ∧
    ((18400274216 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((97980048 : ℕ) : ℝ) ∧ Real.log ((97980048
      : ℕ) : ℝ) ≤ ((18400274634 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg570
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs571 97596816 97586903812807265 97587786161503981 18396355274 18396355582 97980048
      97970894092522100 97971778491950679 18400274216 18400274634 (by norm_num) I0 L0 H0
      (resEqT_spec chunk571)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 97596816 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg572 : (∀ t : ℝ, 1000000 ≤ t → t < 98339960 → RtT 2 1 1 10 t) ∧ InvT 98339960
  98329035179462008 98329921370004409 ∧
    ((18403940829 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((98339960 : ℕ) : ℝ) ∧ Real.log ((98339960
      : ℕ) : ℝ) ≤ ((18403941200 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg571
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs572 97980048 97970894092522100 97971778491950679 18400274216 18400274634 98339960
      98329035179462008 98329921370004409 18403940829 18403941200 (by norm_num) I0 L0 H0
      (resEqT_spec chunk572)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 97980048 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg573 : (∀ t : ℝ, 1000000 ≤ t → t < 98718879 → RtT 2 1 1 10 t) ∧ InvT 98718879
  98708526227320664 98709414407340465 ∧
    ((18407786561 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((98718879 : ℕ) : ℝ) ∧ Real.log ((98718879
      : ℕ) : ℝ) ≤ ((18407786964 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg572
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs573 98339960 98329035179462008 98329921370004409 18403940829 18403941200 98718879
      98708526227320664 98709414407340465 18407786561 18407786964 (by norm_num) I0 L0 H0
      (resEqT_spec chunk573)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 98339960 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg574 : (∀ t : ℝ, 1000000 ≤ t → t < 99031924 → RtT 2 1 1 10 t) ∧ InvT 99031924
  99019367862531919 99020257398796661 ∧
    ((18410952678 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((99031924 : ℕ) : ℝ) ∧ Real.log ((99031924
      : ℕ) : ℝ) ≤ ((18410952963 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg573
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs574 98718879 98708526227320664 98709414407340465 18407786561 18407786964 99031924
      99019367862531919 99020257398796661 18410952678 18410952963 (by norm_num) I0 L0 H0
      (resEqT_spec chunk574)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 98718879 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg575 : (∀ t : ℝ, 1000000 ≤ t → t < 99318153 → RtT 2 1 1 10 t) ∧ InvT 99318153
  99303507259687824 99304397925333759 ∧
    ((18413838796 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((99318153 : ℕ) : ℝ) ∧ Real.log ((99318153
      : ℕ) : ℝ) ≤ ((18413839050 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg574
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs575 99031924 99019367862531919 99020257398796661 18410952678 18410952963 99318153
      99303507259687824 99304397925333759 18413838796 18413839050 (by norm_num) I0 L0 H0
      (resEqT_spec chunk575)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 99031924 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg576 : (∀ t : ℝ, 1000000 ≤ t → t < 99557627 → RtT 2 1 1 10 t) ∧ InvT 99557627
  99543694230578422 99544585685029991 ∧
    ((18416247107 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((99557627 : ℕ) : ℝ) ∧ Real.log ((99557627
      : ℕ) : ℝ) ≤ ((18416247295 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg575
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs576 99318153 99303507259687824 99304397925333759 18413838796 18413839050 99557627
      99543694230578422 99544585685029991 18416247107 18416247295 (by norm_num) I0 L0 H0
      (resEqT_spec chunk576)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 99318153 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg577 : (∀ t : ℝ, 1000000 ≤ t → t < 99836183 → RtT 2 1 1 10 t) ∧ InvT 99836183
  99822499873632979 99823392395333014 ∧
    ((18419041112 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((99836183 : ℕ) : ℝ) ∧ Real.log ((99836183
      : ℕ) : ℝ) ≤ ((18419041350 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg576
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs577 99557627 99543694230578422 99544585685029991 18416247107 18416247295 99836183
      99822499873632979 99823392395333014 18419041112 18419041350 (by norm_num) I0 L0 H0
      (resEqT_spec chunk577)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 99557627 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg578 : (∀ t : ℝ, 1000000 ≤ t → t < 100115518 → RtT 2 1 1 10 t) ∧ InvT 100115518
  100102784704134150 100103678292616609 ∧
    ((18421835138 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((100115518 : ℕ) : ℝ) ∧ Real.log
      ((100115518 : ℕ) : ℝ) ≤ ((18421835377 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg577
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs578 99836183 99822499873632979 99823392395333014 18419041112 18419041350 100115518
      100102784704134150 100103678292616609 18421835138 18421835377 (by norm_num) I0 L0 H0
      (resEqT_spec chunk578)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 99836183 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg579 : (∀ t : ℝ, 1000000 ≤ t → t < 100427364 → RtT 2 1 1 10 t) ∧ InvT 100427364
  100414286623869019 100415181531942717 ∧
    ((18424945136 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((100427364 : ℕ) : ℝ) ∧ Real.log
      ((100427364 : ℕ) : ℝ) ≤ ((18424945418 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg578
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs579 100115518 100102784704134150 100103678292616609 18421835138 18421835377 100427364
      100414286623869019 100415181531942717 18424945136 18424945418 (by norm_num) I0 L0 H0
      (resEqT_spec chunk579)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 100115518 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg580 : (∀ t : ℝ, 1000000 ≤ t → t < 100695547 → RtT 2 1 1 10 t) ∧ InvT 100695547
  100681614573079761 100682510453330032 ∧
    ((18427612029 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((100695547 : ℕ) : ℝ) ∧ Real.log
      ((100695547 : ℕ) : ℝ) ≤ ((18427612245 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg579
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs580 100427364 100414286623869019 100415181531942717 18424945136 18424945418 100695547
      100681614573079761 100682510453330032 18427612029 18427612245 (by norm_num) I0 L0 H0
      (resEqT_spec chunk580)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 100427364 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg581 : (∀ t : ℝ, 1000000 ≤ t → t < 100912731 → RtT 2 1 1 10 t) ∧ InvT 100912731
  100898169829981567 100899066348995931 ∧
    ((18429766571 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((100912731 : ℕ) : ℝ) ∧ Real.log
      ((100912731 : ℕ) : ℝ) ≤ ((18429766731 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg580
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs581 100695547 100681614573079761 100682510453330032 18427612029 18427612245 100912731
      100898169829981567 100899066348995931 18429766571 18429766731 (by norm_num) I0 L0 H0
      (resEqT_spec chunk581)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 100695547 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg582 : (∀ t : ℝ, 1000000 ≤ t → t < 101171619 → RtT 2 1 1 10 t) ∧ InvT 101171619
  101158452596930798 101159350027589658 ∧
    ((18432328729 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((101171619 : ℕ) : ℝ) ∧ Real.log
      ((101171619 : ℕ) : ℝ) ≤ ((18432328936 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg581
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs582 100912731 100898169829981567 100899066348995931 18429766571 18429766731 101171619
      101158452596930798 101159350027589658 18432328729 18432328936 (by norm_num) I0 L0 H0
      (resEqT_spec chunk582)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 100912731 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg583 : (∀ t : ℝ, 1000000 ≤ t → t < 101457959 → RtT 2 1 1 10 t) ∧ InvT 101457959
  101445096734090843 101445995266918905 ∧
    ((18435154950 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((101457959 : ℕ) : ℝ) ∧ Real.log
      ((101457959 : ℕ) : ℝ) ≤ ((18435155193 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg582
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs583 101171619 101158452596930798 101159350027589658 18432328729 18432328936 101457959
      101445096734090843 101445995266918905 18435154950 18435155193 (by norm_num) I0 L0 H0
      (resEqT_spec chunk583)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 101171619 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg584 : (∀ t : ℝ, 1000000 ≤ t → t < 101746445 → RtT 2 1 1 10 t) ∧ InvT 101746445
  101732522317404722 101733421962824751 ∧
    ((18437994324 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((101746445 : ℕ) : ℝ) ∧ Real.log
      ((101746445 : ℕ) : ℝ) ≤ ((18437994565 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg583
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs584 101457959 101445096734090843 101445995266918905 18435154950 18435155193 101746445
      101732522317404722 101733421962824751 18437994324 18437994565 (by norm_num) I0 L0 H0
      (resEqT_spec chunk584)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 101457959 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg585 : (∀ t : ℝ, 1000000 ≤ t → t < 102019446 → RtT 2 1 1 10 t) ∧ InvT 102019446
  102006862245467652 102007762895082851 ∧
    ((18440673893 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((102019446 : ℕ) : ℝ) ∧ Real.log
      ((102019446 : ℕ) : ℝ) ≤ ((18440674111 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg584
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs585 101746445 101732522317404722 101733421962824751 18437994324 18437994565 102019446
      102006862245467652 102007762895082851 18440673893 18440674111 (by norm_num) I0 L0 H0
      (resEqT_spec chunk585)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 101746445 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg586 : (∀ t : ℝ, 1000000 ≤ t → t < 102356861 → RtT 2 1 1 10 t) ∧ InvT 102356861
  102346735162237591 102347637345449589 ∧
    ((18443975749 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((102356861 : ℕ) : ℝ) ∧ Real.log
      ((102356861 : ℕ) : ℝ) ≤ ((18443976059 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg585
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs586 102019446 102006862245467652 102007762895082851 18440673893 18440674111 102356861
      102346735162237591 102347637345449589 18443975749 18443976059 (by norm_num) I0 L0 H0
      (resEqT_spec chunk586)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 102019446 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg587 : (∀ t : ℝ, 1000000 ≤ t → t < 102753392 → RtT 2 1 1 10 t) ∧ InvT 102753392
  102743302783824169 102744207049773226 ∧
    ((18447842219 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((102753392 : ℕ) : ℝ) ∧ Real.log
      ((102753392 : ℕ) : ℝ) ≤ ((18447842626 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg586
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs587 102356861 102346735162237591 102347637345449589 18443975749 18443976059 102753392
      102743302783824169 102744207049773226 18447842219 18447842626 (by norm_num) I0 L0 H0
      (resEqT_spec chunk587)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 102356861 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg588 : (∀ t : ℝ, 1000000 ≤ t → t < 103143362 → RtT 2 1 1 10 t) ∧ InvT 103143362
  103132240687295447 103133146954893347 ∧
    ((18451630247 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((103143362 : ℕ) : ℝ) ∧ Real.log
      ((103143362 : ℕ) : ℝ) ≤ ((18451630640 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg587
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs588 102753392 102743302783824169 102744207049773226 18447842219 18447842626 103143362
      103132240687295447 103133146954893347 18451630247 18451630640 (by norm_num) I0 L0 H0
      (resEqT_spec chunk588)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 102753392 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg589 : (∀ t : ℝ, 1000000 ≤ t → t < 103515011 → RtT 2 1 1 10 t) ∧ InvT 103515011
  103504685401668361 103505593492867805 ∧
    ((18455227014 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((103515011 : ℕ) : ℝ) ∧ Real.log
      ((103515011 : ℕ) : ℝ) ≤ ((18455227373 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg588
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs589 103143362 103132240687295447 103133146954893347 18451630247 18451630640 103515011
      103504685401668361 103505593492867805 18455227014 18455227373 (by norm_num) I0 L0 H0
      (resEqT_spec chunk589)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 103143362 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg590 : (∀ t : ℝ, 1000000 ≤ t → t < 103874457 → RtT 2 1 1 10 t) ∧ InvT 103874457
  103862749673833032 103863659453784846 ∧
    ((18458693415 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((103874457 : ℕ) : ℝ) ∧ Real.log
      ((103874457 : ℕ) : ℝ) ≤ ((18458693755 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg589
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs590 103515011 103504685401668361 103505593492867805 18455227014 18455227373 103874457
      103862749673833032 103863659453784846 18458693415 18458693755 (by norm_num) I0 L0 H0
      (resEqT_spec chunk590)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 103515011 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg591 : (∀ t : ℝ, 1000000 ≤ t → t < 104247420 → RtT 2 1 1 10 t) ∧ InvT 104247420
  104238936622517056 104239848238614861 ∧
    ((18462277491 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((104247420 : ℕ) : ℝ) ∧ Real.log
      ((104247420 : ℕ) : ℝ) ≤ ((18462277850 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg590
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs591 103874457 103862749673833032 103863659453784846 18458693415 18458693755 104247420
      104238936622517056 104239848238614861 18462277491 18462277850 (by norm_num) I0 L0 H0
      (resEqT_spec chunk591)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 103874457 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg592 : (∀ t : ℝ, 1000000 ≤ t → t < 104595216 → RtT 2 1 1 10 t) ∧ InvT 104595216
  104586353391732138 104587266578961109 ∧
    ((18465608214 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((104595216 : ℕ) : ℝ) ∧ Real.log
      ((104595216 : ℕ) : ℝ) ≤ ((18465608530 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg591
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs592 104247420 104238936622517056 104239848238614861 18462277491 18462277850 104595216
      104586353391732138 104587266578961109 18465608214 18465608530 (by norm_num) I0 L0 H0
      (resEqT_spec chunk592)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 104247420 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg593 : (∀ t : ℝ, 1000000 ≤ t → t < 104973082 → RtT 2 1 1 10 t) ∧ InvT 104973082
  104963493991433984 104964409027936788 ∧
    ((18469214332 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((104973082 : ℕ) : ℝ) ∧ Real.log
      ((104973082 : ℕ) : ℝ) ≤ ((18469214693 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg592
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs593 104595216 104586353391732138 104587266578961109 18465608214 18465608530 104973082
      104963493991433984 104964409027936788 18469214332 18469214693 (by norm_num) I0 L0 H0
      (resEqT_spec chunk593)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 104595216 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg594 : (∀ t : ℝ, 1000000 ≤ t → t < 105355720 → RtT 2 1 1 10 t) ∧ InvT 105355720
  105345917307719415 105346834233941732 ∧
    ((18472852808 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((105355720 : ℕ) : ℝ) ∧ Real.log
      ((105355720 : ℕ) : ℝ) ≤ ((18472853176 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg593
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs594 104973082 104963493991433984 104964409027936788 18469214332 18469214693 105355720
      105345917307719415 105346834233941732 18472852808 18472853176 (by norm_num) I0 L0 H0
      (resEqT_spec chunk594)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 104973082 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg595 : (∀ t : ℝ, 1000000 ≤ t → t < 105748907 → RtT 2 1 1 10 t) ∧ InvT 105748907
  105738688774259332 105739607686073645 ∧
    ((18476577849 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((105748907 : ℕ) : ℝ) ∧ Real.log
      ((105748907 : ℕ) : ℝ) ≤ ((18476578233 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg594
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs595 105355720 105345917307719415 105346834233941732 18472852808 18472853176 105748907
      105738688774259332 105739607686073645 18476577849 18476578233 (by norm_num) I0 L0 H0
      (resEqT_spec chunk595)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 105355720 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg596 : (∀ t : ℝ, 1000000 ≤ t → t < 106149187 → RtT 2 1 1 10 t) ∧ InvT 106149187
  106138266117489010 106139187076828083 ∧
    ((18480355894 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((106149187 : ℕ) : ℝ) ∧ Real.log
      ((106149187 : ℕ) : ℝ) ≤ ((18480356284 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg595
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs596 105748907 105738688774259332 105739607686073645 18476577849 18476578233 106149187
      106138266117489010 106139187076828083 18480355894 18480356284 (by norm_num) I0 L0 H0
      (resEqT_spec chunk596)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 105748907 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg597 : (∀ t : ℝ, 1000000 ≤ t → t < 106533354 → RtT 2 1 1 10 t) ∧ InvT 106533354
  106522583313272674 106523506156082339 ∧
    ((18483968493 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((106533354 : ℕ) : ℝ) ∧ Real.log
      ((106533354 : ℕ) : ℝ) ≤ ((18483968858 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg596
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs597 106149187 106138266117489010 106139187076828083 18480355894 18480356284 106533354
      106522583313272674 106523506156082339 18483968493 18483968858 (by norm_num) I0 L0 H0
      (resEqT_spec chunk597)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 106149187 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg598 : (∀ t : ℝ, 1000000 ≤ t → t < 106924549 → RtT 2 1 1 10 t) ∧ InvT 106924549
  106912651166513688 106913575949762898 ∧
    ((18487633806 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((106924549 : ℕ) : ℝ) ∧ Real.log
      ((106924549 : ℕ) : ℝ) ≤ ((18487634182 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg597
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs598 106533354 106522583313272674 106523506156082339 18483968493 18483968858 106924549
      106912651166513688 106913575949762898 18487633806 18487634182 (by norm_num) I0 L0 H0
      (resEqT_spec chunk598)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 106533354 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg599 : (∀ t : ℝ, 1000000 ≤ t → t < 107305500 → RtT 2 1 1 10 t) ∧ InvT 107305500
  107295418059068262 107296344689647133 ∧
    ((18491190290 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((107305500 : ℕ) : ℝ) ∧ Real.log
      ((107305500 : ℕ) : ℝ) ≤ ((18491190640 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg598
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs599 106924549 106912651166513688 106913575949762898 18487633806 18487634182 107305500
      107295418059068262 107296344689647133 18491190290 18491190640 (by norm_num) I0 L0 H0
      (resEqT_spec chunk599)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 106924549 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
