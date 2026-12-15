/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2760
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2761
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2762
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2763
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2764
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2765
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2766
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2767
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2768
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2769
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2770
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2771
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2772
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2773
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2774
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2775
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2776
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2777
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2778
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2779
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2780
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2781
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2782
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2783
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2784
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2785
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2786
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2787
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2788
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2789
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2790
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2791
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2792
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2793
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2794
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2795
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2796
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2797
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2798
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2799
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2800
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2801
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2802
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2803
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2804
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2805
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2806
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2807
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2808
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2809
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2810
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2811
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2812
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2813
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage22

/-! Sieve estimates for checkpoints 2760 through 2813. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg2760 : (∀ t : ℝ, 1000000 ≤ t → t < 978398744 → RtT 2 1 1 10 t) ∧ InvT 978398744
  978360345183081021 978363004255151593 ∧
    ((20701427843 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((978398744 : ℕ) : ℝ) ∧ Real.log
      ((978398744 : ℕ) : ℝ) ≤ ((20701427874 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2759
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2760 977977068 977940586950765449 977943245508016106 20700996765 20700996796 978398744
      978360345183081021 978363004255151593 20701427843 20701427874 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2760)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 977977068 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2761 : (∀ t : ℝ, 1000000 ≤ t → t < 978818483 → RtT 2 1 1 10 t) ∧ InvT 978818483
  978778932111913723 978781591695627457 ∧
    ((20701856757 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((978818483 : ℕ) : ℝ) ∧ Real.log
      ((978818483 : ℕ) : ℝ) ≤ ((20701856789 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2760
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2761 978398744 978360345183081021 978363004255151593 20701427843 20701427874 978818483
      978778932111913723 978781591695627457 20701856757 20701856789 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2761)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 978398744 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2762 : (∀ t : ℝ, 1000000 ≤ t → t < 979226967 → RtT 2 1 1 10 t) ∧ InvT 979226967
  979188398049562970 979191058092492597 ∧
    ((20702273995 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((979226967 : ℕ) : ℝ) ∧ Real.log
      ((979226967 : ℕ) : ℝ) ≤ ((20702274023 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2761
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2762 978818483 978778932111913723 978781591695627457 20701856757 20701856789 979226967
      979188398049562970 979191058092492597 20702273995 20702274023 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2762)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 978818483 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2763 : (∀ t : ℝ, 1000000 ≤ t → t < 979636723 → RtT 2 1 1 10 t) ∧ InvT 979636723
  979597002704770443 979599663233819318 ∧
    ((20702692355 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((979636723 : ℕ) : ℝ) ∧ Real.log
      ((979636723 : ℕ) : ℝ) ≤ ((20702692383 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2762
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2763 979226967 979188398049562970 979191058092492597 20702273995 20702274023 979636723
      979597002704770443 979599663233819318 20702692355 20702692383 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2763)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 979226967 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2764 : (∀ t : ℝ, 1000000 ≤ t → t < 980037233 → RtT 2 1 1 10 t) ∧ InvT 980037233
  979997541440997247 980000202409880456 ∧
    ((20703101107 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((980037233 : ℕ) : ℝ) ∧ Real.log
      ((980037233 : ℕ) : ℝ) ≤ ((20703101137 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2763
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2764 979636723 979597002704770443 979599663233819318 20702692355 20702692383 980037233
      979997541440997247 980000202409880456 20703101107 20703101137 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2764)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 979636723 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2765 : (∀ t : ℝ, 1000000 ≤ t → t < 980446260 → RtT 2 1 1 10 t) ∧ InvT 980446260
  980406700727644045 980409362155273640 ∧
    ((20703518377 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((980446260 : ℕ) : ℝ) ∧ Real.log
      ((980446260 : ℕ) : ℝ) ≤ ((20703518409 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2764
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2765 980037233 979997541440997247 980000202409880456 20703101107 20703101137 980446260
      980406700727644045 980409362155273640 20703518377 20703518409 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2765)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 980037233 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2766 : (∀ t : ℝ, 1000000 ≤ t → t < 980866372 → RtT 2 1 1 10 t) ∧ InvT 980866372
  980824812379285188 980827474263087806 ∧
    ((20703946778 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((980866372 : ℕ) : ℝ) ∧ Real.log
      ((980866372 : ℕ) : ℝ) ≤ ((20703946807 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2765
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2766 980446260 980406700727644045 980409362155273640 20703518377 20703518409 980866372
      980824812379285188 980827474263087806 20703946778 20703946807 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2766)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 980446260 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2767 : (∀ t : ℝ, 1000000 ≤ t → t < 981271937 → RtT 2 1 1 10 t) ∧ InvT 981271937
  981231628083886176 981234290395696692 ∧
    ((20704360167 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((981271937 : ℕ) : ℝ) ∧ Real.log
      ((981271937 : ℕ) : ℝ) ≤ ((20704360200 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2766
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2767 980866372 980824812379285188 980827474263087806 20703946778 20703946807 981271937
      981231628083886176 981234290395696692 20704360167 20704360200 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2767)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 980866372 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2768 : (∀ t : ℝ, 1000000 ≤ t → t < 981687905 → RtT 2 1 1 10 t) ∧ InvT 981687905
  981648017484564864 981650680270502346 ∧
    ((20704783986 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((981687905 : ℕ) : ℝ) ∧ Real.log
      ((981687905 : ℕ) : ℝ) ≤ ((20704784014 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2767
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2768 981271937 981231628083886176 981234290395696692 20704360167 20704360200 981687905
      981648017484564864 981650680270502346 20704783986 20704784014 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2768)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 981271937 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2769 : (∀ t : ℝ, 1000000 ≤ t → t < 982099823 → RtT 2 1 1 10 t) ∧ InvT 982099823
  982057769093584771 982060432317180658 ∧
    ((20705203499 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((982099823 : ℕ) : ℝ) ∧ Real.log
      ((982099823 : ℕ) : ℝ) ≤ ((20705203528 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2768
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2769 981687905 981648017484564864 981650680270502346 20704783986 20704784014 982099823
      982057769093584771 982060432317180658 20705203499 20705203528 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2769)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 981687905 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2770 : (∀ t : ℝ, 1000000 ≤ t → t < 982516718 → RtT 2 1 1 10 t) ∧ InvT 982516718
  982476308163351780 982478971816754362 ∧
    ((20705627900 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((982516718 : ℕ) : ℝ) ∧ Real.log
      ((982516718 : ℕ) : ℝ) ≤ ((20705627934 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2769
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2770 982099823 982057769093584771 982060432317180658 20705203499 20705203528 982516718
      982476308163351780 982478971816754362 20705627900 20705627934 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2770)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 982099823 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2771 : (∀ t : ℝ, 1000000 ≤ t → t < 982939151 → RtT 2 1 1 10 t) ∧ InvT 982939151
  982900197961588122 982902862078811256 ∧
    ((20706057761 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((982939151 : ℕ) : ℝ) ∧ Real.log
      ((982939151 : ℕ) : ℝ) ≤ ((20706057789 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2770
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2771 982516718 982476308163351780 982478971816754362 20705627900 20705627934 982939151
      982900197961588122 982902862078811256 20706057761 20706057789 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2771)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 982516718 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2772 : (∀ t : ℝ, 1000000 ≤ t → t < 983349706 → RtT 2 1 1 10 t) ∧ InvT 983349706
  983310989334740664 983313653939685586 ∧
    ((20706475355 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((983349706 : ℕ) : ℝ) ∧ Real.log
      ((983349706 : ℕ) : ℝ) ≤ ((20706475383 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2771
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2772 982939151 982900197961588122 982902862078811256 20706057761 20706057789 983349706
      983310989334740664 983313653939685586 20706475355 20706475383 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2772)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 982939151 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2773 : (∀ t : ℝ, 1000000 ≤ t → t < 983759359 → RtT 2 1 1 10 t) ∧ InvT 983759359
  983720091033872797 983722756123293084 ∧
    ((20706891856 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((983759359 : ℕ) : ℝ) ∧ Real.log
      ((983759359 : ℕ) : ℝ) ≤ ((20706891886 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2772
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2773 983349706 983310989334740664 983313653939685586 20706475355 20706475383 983759359
      983720091033872797 983722756123293084 20706891856 20706891886 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2773)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 983349706 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2774 : (∀ t : ℝ, 1000000 ≤ t → t < 984175874 → RtT 2 1 1 10 t) ∧ InvT 984175874
  984141293946201579 984143959576697999 ∧
    ((20707315157 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((984175874 : ℕ) : ℝ) ∧ Real.log
      ((984175874 : ℕ) : ℝ) ≤ ((20707315190 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2773
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2774 983759359 983720091033872797 983722756123293084 20706891856 20706891886 984175874
      984141293946201579 984143959576697999 20707315157 20707315190 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2774)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 983759359 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2775 : (∀ t : ℝ, 1000000 ≤ t → t < 984591735 → RtT 2 1 1 10 t) ∧ InvT 984591735
  984556665940227455 984559332136067720 ∧
    ((20707737616 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((984591735 : ℕ) : ℝ) ∧ Real.log
      ((984591735 : ℕ) : ℝ) ≤ ((20707737646 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2774
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2775 984175874 984141293946201579 984143959576697999 20707315157 20707315190 984591735
      984556665940227455 984559332136067720 20707737616 20707737646 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2775)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 984175874 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2776 : (∀ t : ℝ, 1000000 ≤ t → t < 985007190 → RtT 2 1 1 10 t) ∧ InvT 985007190
  984972957555356867 984975624317004290 ∧
    ((20708159484 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((985007190 : ℕ) : ℝ) ∧ Real.log
      ((985007190 : ℕ) : ℝ) ≤ ((20708159514 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2775
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2776 984591735 984556665940227455 984559332136067720 20707737616 20707737646 985007190
      984972957555356867 984975624317004290 20708159484 20708159514 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2776)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 984591735 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2777 : (∀ t : ℝ, 1000000 ≤ t → t < 985417559 → RtT 2 1 1 10 t) ∧ InvT 985417559
  985383065816585201 985385733128797013 ∧
    ((20708576013 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((985417559 : ℕ) : ℝ) ∧ Real.log
      ((985417559 : ℕ) : ℝ) ≤ ((20708576043 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2776
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2777 985007190 984972957555356867 984975624317004290 20708159484 20708159514 985417559
      985383065816585201 985385733128797013 20708576013 20708576043 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2777)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 985007190 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2778 : (∀ t : ℝ, 1000000 ≤ t → t < 985844070 → RtT 2 1 1 10 t) ∧ InvT 985844070
  985808465519560295 985811133425000559 ∧
    ((20709008741 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((985844070 : ℕ) : ℝ) ∧ Real.log
      ((985844070 : ℕ) : ℝ) ≤ ((20709008773 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2777
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2778 985417559 985383065816585201 985385733128797013 20708576013 20708576043 985844070
      985808465519560295 985811133425000559 20709008741 20709008773 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2778)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 985417559 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2779 : (∀ t : ℝ, 1000000 ≤ t → t < 986258121 → RtT 2 1 1 10 t) ∧ InvT 986258121
  986223229470075604 986225897936563448 ∧
    ((20709428648 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((986258121 : ℕ) : ℝ) ∧ Real.log
      ((986258121 : ℕ) : ℝ) ≤ ((20709428678 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2778
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2779 985844070 985808465519560295 985811133425000559 20709008741 20709008773 986258121
      986223229470075604 986225897936563448 20709428648 20709428678 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2779)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 985844070 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2780 : (∀ t : ℝ, 1000000 ≤ t → t < 986676593 → RtT 2 1 1 10 t) ∧ InvT 986676593
  986642557998622146 986645227038267069 ∧
    ((20709852860 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((986676593 : ℕ) : ℝ) ∧ Real.log
      ((986676593 : ℕ) : ℝ) ≤ ((20709852891 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2779
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2780 986258121 986223229470075604 986225897936563448 20709428648 20709428678 986676593
      986642557998622146 986645227038267069 20709852860 20709852891 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2780)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 986258121 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2781 : (∀ t : ℝ, 1000000 ≤ t → t < 987086333 → RtT 2 1 1 10 t) ∧ InvT 987086333
  987053217492456709 987055887120696958 ∧
    ((20710268048 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((987086333 : ℕ) : ℝ) ∧ Real.log
      ((987086333 : ℕ) : ℝ) ≤ ((20710268078 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2780
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2781 986676593 986642557998622146 986645227038267069 20709852860 20709852891 987086333
      987053217492456709 987055887120696958 20710268048 20710268078 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2781)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 986676593 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2782 : (∀ t : ℝ, 1000000 ≤ t → t < 987495397 → RtT 2 1 1 10 t) ∧ InvT 987495397
  987460840771172947 987463510982465814 ∧
    ((20710682378 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((987495397 : ℕ) : ℝ) ∧ Real.log
      ((987495397 : ℕ) : ℝ) ≤ ((20710682409 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2781
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2782 987086333 987053217492456709 987055887120696958 20710268048 20710268078 987495397
      987460840771172947 987463510982465814 20710682378 20710682409 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2782)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 987086333 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2783 : (∀ t : ℝ, 1000000 ≤ t → t < 987922510 → RtT 2 1 1 10 t) ∧ InvT 987922510
  987888437686763840 987891108493962392 ∧
    ((20711114808 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((987922510 : ℕ) : ℝ) ∧ Real.log
      ((987922510 : ℕ) : ℝ) ≤ ((20711114836 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2782
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2783 987495397 987460840771172947 987463510982465814 20710682378 20710682409 987922510
      987888437686763840 987891108493962392 20711114808 20711114836 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2783)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 987495397 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2784 : (∀ t : ℝ, 1000000 ≤ t → t < 988326579 → RtT 2 1 1 10 t) ∧ InvT 988326579
  988291686779941923 988294358156281431 ∧
    ((20711523732 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((988326579 : ℕ) : ℝ) ∧ Real.log
      ((988326579 : ℕ) : ℝ) ≤ ((20711523761 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2783
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2784 987922510 987888437686763840 987891108493962392 20711114808 20711114836 988326579
      988291686779941923 988294358156281431 20711523732 20711523761 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2784)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 987922510 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2785 : (∀ t : ℝ, 1000000 ≤ t → t < 988747413 → RtT 2 1 1 10 t) ∧ InvT 988747413
  988711471958036385 988714143910253052 ∧
    ((20711949446 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((988747413 : ℕ) : ℝ) ∧ Real.log
      ((988747413 : ℕ) : ℝ) ≤ ((20711949476 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2784
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2785 988326579 988291686779941923 988294358156281431 20711523732 20711523761 988747413
      988711471958036385 988714143910253052 20711949446 20711949476 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2785)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 988326579 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2786 : (∀ t : ℝ, 1000000 ≤ t → t < 989162766 → RtT 2 1 1 10 t) ∧ InvT 989162766
  989127578952468128 989130251467577092 ∧
    ((20712369438 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((989162766 : ℕ) : ℝ) ∧ Real.log
      ((989162766 : ℕ) : ℝ) ≤ ((20712369466 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2785
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2786 988747413 988711471958036385 988714143910253052 20711949446 20711949476 989162766
      989127578952468128 989130251467577092 20712369438 20712369466 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2786)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 988747413 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2787 : (∀ t : ℝ, 1000000 ≤ t → t < 989582892 → RtT 2 1 1 10 t) ∧ InvT 989582892
  989547484827509034 989550157917106467 ∧
    ((20712794077 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((989582892 : ℕ) : ℝ) ∧ Real.log
      ((989582892 : ℕ) : ℝ) ≤ ((20712794107 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2786
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2787 989162766 989127578952468128 989130251467577092 20712369438 20712369466 989582892
      989547484827509034 989550157917106467 20712794077 20712794107 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2787)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 989162766 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2788 : (∀ t : ℝ, 1000000 ≤ t → t < 989984384 → RtT 2 1 1 10 t) ∧ InvT 989984384
  989948715984576945 989951389635953876 ∧
    ((20713199712 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((989984384 : ℕ) : ℝ) ∧ Real.log
      ((989984384 : ℕ) : ℝ) ≤ ((20713199742 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2787
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2788 989582892 989547484827509034 989550157917106467 20712794077 20712794107 989984384
      989948715984576945 989951389635953876 20713199712 20713199742 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2788)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 989582892 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2789 : (∀ t : ℝ, 1000000 ≤ t → t < 990403325 → RtT 2 1 1 10 t) ∧ InvT 990403325
  990367561574237264 990370235796376992 ∧
    ((20713622802 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((990403325 : ℕ) : ℝ) ∧ Real.log
      ((990403325 : ℕ) : ℝ) ≤ ((20713622832 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2788
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2789 989984384 989948715984576945 989951389635953876 20713199712 20713199742 990403325
      990367561574237264 990370235796376992 20713622802 20713622832 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2789)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 989984384 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2790 : (∀ t : ℝ, 1000000 ≤ t → t < 990819872 → RtT 2 1 1 10 t) ∧ InvT 990819872
  990785235020222471 990787909808054851 ∧
    ((20714043298 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((990819872 : ℕ) : ℝ) ∧ Real.log
      ((990819872 : ℕ) : ℝ) ≤ ((20714043327 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2789
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2790 990403325 990367561574237264 990370235796376992 20713622802 20713622832 990819872
      990785235020222471 990787909808054851 20714043298 20714043327 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2790)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 990403325 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2791 : (∀ t : ℝ, 1000000 ≤ t → t < 991221223 → RtT 2 1 1 10 t) ∧ InvT 991221223
  991188043969111192 991190719320017834 ∧
    ((20714448284 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((991221223 : ℕ) : ℝ) ∧ Real.log
      ((991221223 : ℕ) : ℝ) ≤ ((20714448314 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2790
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2791 990819872 990785235020222471 990787909808054851 20714043298 20714043327 991221223
      991188043969111192 991190719320017834 20714448284 20714448314 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2791)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 990819872 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2792 : (∀ t : ℝ, 1000000 ≤ t → t < 991623202 → RtT 2 1 1 10 t) ∧ InvT 991623202
  991591710053775164 991594386012872246 ∧
    ((20714853743 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((991623202 : ℕ) : ℝ) ∧ Real.log
      ((991623202 : ℕ) : ℝ) ≤ ((20714853772 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2791
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2792 991221223 991188043969111192 991190719320017834 20714448284 20714448314 991623202
      991591710053775164 991594386012872246 20714853743 20714853772 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2792)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 991221223 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2793 : (∀ t : ℝ, 1000000 ≤ t → t < 992038137 → RtT 2 1 1 10 t) ∧ InvT 992038137
  992002820897200735 992005497450137084 ∧
    ((20715272094 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((992038137 : ℕ) : ℝ) ∧ Real.log
      ((992038137 : ℕ) : ℝ) ≤ ((20715272122 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2792
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2793 991623202 991591710053775164 991594386012872246 20714853743 20714853772 992038137
      992002820897200735 992005497450137084 20715272094 20715272122 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2793)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 991623202 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2794 : (∀ t : ℝ, 1000000 ≤ t → t < 992461989 → RtT 2 1 1 10 t) ∧ InvT 992461989
  992427881655553470 992430558793346590 ∧
    ((20715699255 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((992461989 : ℕ) : ℝ) ∧ Real.log
      ((992461989 : ℕ) : ℝ) ≤ ((20715699286 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2793
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2794 992038137 992002820897200735 992005497450137084 20715272094 20715272122 992461989
      992427881655553470 992430558793346590 20715699255 20715699286 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2794)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 992038137 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2795 : (∀ t : ℝ, 1000000 ≤ t → t < 992883301 → RtT 2 1 1 10 t) ∧ InvT 992883301
  992848497245090291 992851174957822090 ∧
    ((20716123679 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((992883301 : ℕ) : ℝ) ∧ Real.log
      ((992883301 : ℕ) : ℝ) ≤ ((20716123711 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2794
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2795 992461989 992427881655553470 992430558793346590 20715699255 20715699286 992883301
      992848497245090291 992851174957822090 20716123679 20716123711 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2795)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 992461989 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2796 : (∀ t : ℝ, 1000000 ≤ t → t < 993294159 → RtT 2 1 1 10 t) ∧ InvT 993294159
  993261870610779097 993264548913663839 ∧
    ((20716537396 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((993294159 : ℕ) : ℝ) ∧ Real.log
      ((993294159 : ℕ) : ℝ) ≤ ((20716537425 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2795
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2796 992883301 992848497245090291 992851174957822090 20716123679 20716123711 993294159
      993261870610779097 993264548913663839 20716537396 20716537425 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2796)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 992883301 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2797 : (∀ t : ℝ, 1000000 ≤ t → t < 993705150 → RtT 2 1 1 10 t) ∧ InvT 993705150
  993671005311596592 993673684198564799 ∧
    ((20716951076 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((993705150 : ℕ) : ℝ) ∧ Real.log
      ((993705150 : ℕ) : ℝ) ≤ ((20716951106 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2796
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2797 993294159 993261870610779097 993264548913663839 20716537396 20716537425 993705150
      993671005311596592 993673684198564799 20716951076 20716951106 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2797)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 993294159 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2798 : (∀ t : ℝ, 1000000 ≤ t → t < 994127233 → RtT 2 1 1 10 t) ∧ InvT 994127233
  994092184963191405 994094864426214166 ∧
    ((20717375741 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((994127233 : ℕ) : ℝ) ∧ Real.log
      ((994127233 : ℕ) : ℝ) ≤ ((20717375772 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2797
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2798 993705150 993671005311596592 993673684198564799 20716951076 20716951106 994127233
      994092184963191405 994094864426214166 20717375741 20717375772 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2798)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 993705150 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2799 : (∀ t : ℝ, 1000000 ≤ t → t < 994550817 → RtT 2 1 1 10 t) ∧ InvT 994550817
  994517081707645629 994519761753629542 ∧
    ((20717801737 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((994550817 : ℕ) : ℝ) ∧ Real.log
      ((994550817 : ℕ) : ℝ) ≤ ((20717801768 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2798
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2799 994127233 994092184963191405 994094864426214166 20717375741 20717375772 994550817
      994517081707645629 994519761753629542 20717801737 20717801768 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2799)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 994127233 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2800 : (∀ t : ℝ, 1000000 ≤ t → t < 994953690 → RtT 2 1 1 10 t) ∧ InvT 994953690
  994919466511970705 994922147120152810 ∧
    ((20718206737 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((994953690 : ℕ) : ℝ) ∧ Real.log
      ((994953690 : ℕ) : ℝ) ≤ ((20718206765 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2799
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2800 994550817 994517081707645629 994519761753629542 20717801737 20717801768 994953690
      994919466511970705 994922147120152810 20718206737 20718206765 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2800)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 994550817 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2801 : (∀ t : ℝ, 1000000 ≤ t → t < 995367532 → RtT 2 1 1 10 t) ∧ InvT 995367532
  995334145277686445 995336826481248278 ∧
    ((20718622592 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((995367532 : ℕ) : ℝ) ∧ Real.log
      ((995367532 : ℕ) : ℝ) ≤ ((20718622621 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2800
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2801 994953690 994919466511970705 994922147120152810 20718206737 20718206765 995367532
      995334145277686445 995336826481248278 20718622592 20718622621 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2801)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 994953690 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2802 : (∀ t : ℝ, 1000000 ≤ t → t < 995772556 → RtT 2 1 1 10 t) ∧ InvT 995772556
  995738265702855549 995740947473675800 ∧
    ((20719029418 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((995772556 : ℕ) : ℝ) ∧ Real.log
      ((995772556 : ℕ) : ℝ) ≤ ((20719029446 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2801
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2802 995367532 995334145277686445 995336826481248278 20718622592 20718622621 995772556
      995738265702855549 995740947473675800 20719029418 20719029446 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2802)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 995367532 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2803 : (∀ t : ℝ, 1000000 ≤ t → t < 996183762 → RtT 2 1 1 10 t) ∧ InvT 996183762
  996150930432338054 996153612791023394 ∧
    ((20719442283 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((996183762 : ℕ) : ℝ) ∧ Real.log
      ((996183762 : ℕ) : ℝ) ≤ ((20719442312 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2802
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2803 995772556 995738265702855549 995740947473675800 20719029418 20719029446 996183762
      996150930432338054 996153612791023394 20719442283 20719442312 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2803)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 995772556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2804 : (∀ t : ℝ, 1000000 ≤ t → t < 996604736 → RtT 2 1 1 10 t) ∧ InvT 996604736
  996572285008239229 996574967981058635 ∧
    ((20719864780 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((996604736 : ℕ) : ℝ) ∧ Real.log
      ((996604736 : ℕ) : ℝ) ≤ ((20719864810 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2803
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2804 996183762 996150930432338054 996153612791023394 20719442283 20719442312 996604736
      996572285008239229 996574967981058635 20719864780 20719864810 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2804)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 996183762 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2805 : (∀ t : ℝ, 1000000 ≤ t → t < 997005743 → RtT 2 1 1 10 t) ∧ InvT 997005743
  996973570224773196 996976253797346449 ∧
    ((20720267073 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((997005743 : ℕ) : ℝ) ∧ Real.log
      ((997005743 : ℕ) : ℝ) ≤ ((20720267102 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2804
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2805 996604736 996572285008239229 996574967981058635 20719864780 20719864810 997005743
      996973570224773196 996976253797346449 20720267073 20720267102 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2805)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 996604736 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2806 : (∀ t : ℝ, 1000000 ≤ t → t < 997431023 → RtT 2 1 1 10 t) ∧ InvT 997431023
  997398174001375839 997400858198593337 ∧
    ((20720693538 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((997431023 : ℕ) : ℝ) ∧ Real.log
      ((997431023 : ℕ) : ℝ) ≤ ((20720693567 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2805
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2806 997005743 996973570224773196 996976253797346449 20720267073 20720267102 997431023
      997398174001375839 997400858198593337 20720693538 20720693567 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2806)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 997005743 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2807 : (∀ t : ℝ, 1000000 ≤ t → t < 997861408 → RtT 2 1 1 10 t) ∧ InvT 997861408
  997830370413783593 997833055254219083 ∧
    ((20721124939 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((997861408 : ℕ) : ℝ) ∧ Real.log
      ((997861408 : ℕ) : ℝ) ≤ ((20721124969 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2806
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2807 997431023 997398174001375839 997400858198593337 20720693538 20720693567 997861408
      997830370413783593 997833055254219083 20721124939 20721124969 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2807)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 997431023 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2808 : (∀ t : ℝ, 1000000 ≤ t → t < 998267902 → RtT 2 1 1 10 t) ∧ InvT 998267902
  998237316279199386 998240001735280081 ∧
    ((20721532223 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((998267902 : ℕ) : ℝ) ∧ Real.log
      ((998267902 : ℕ) : ℝ) ≤ ((20721532251 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2807
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2808 997861408 997830370413783593 997833055254219083 20721124939 20721124969 998267902
      998237316279199386 998240001735280081 20721532223 20721532251 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2808)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 997861408 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2809 : (∀ t : ℝ, 1000000 ≤ t → t < 998676592 → RtT 2 1 1 10 t) ∧ InvT 998676592
  998649492057598517 998652178096086139 ∧
    ((20721941537 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((998676592 : ℕ) : ℝ) ∧ Real.log
      ((998676592 : ℕ) : ℝ) ≤ ((20721941567 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2808
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2809 998267902 998237316279199386 998240001735280081 20721532223 20721532251 998676592
      998649492057598517 998652178096086139 20721941537 20721941567 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2809)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 998267902 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2810 : (∀ t : ℝ, 1000000 ≤ t → t < 999088900 → RtT 2 1 1 10 t) ∧ InvT 999088900
  999061510247057972 999064196833045160 ∧
    ((20722354307 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((999088900 : ℕ) : ℝ) ∧ Real.log
      ((999088900 : ℕ) : ℝ) ≤ ((20722354336 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2809
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2810 998676592 998649492057598517 998652178096086139 20721941537 20721941567 999088900
      999061510247057972 999064196833045160 20722354307 20722354336 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2810)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 998676592 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2811 : (∀ t : ℝ, 1000000 ≤ t → t < 999516586 → RtT 2 1 1 10 t) ∧ InvT 999516586
  999488104746447205 999490791920163086 ∧
    ((20722782290 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((999516586 : ℕ) : ℝ) ∧ Real.log
      ((999516586 : ℕ) : ℝ) ≤ ((20722782322 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2810
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2811 999088900 999061510247057972 999064196833045160 20722354307 20722354336 999516586
      999488104746447205 999490791920163086 20722782290 20722782322 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2811)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 999088900 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2812 : (∀ t : ℝ, 1000000 ≤ t → t < 999917106 → RtT 2 1 1 10 t) ∧ InvT 999917106
  999884825242900282 999887513007110361 ∧
    ((20723182924 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((999917106 : ℕ) : ℝ) ∧ Real.log
      ((999917106 : ℕ) : ℝ) ≤ ((20723182953 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2811
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2812 999516586 999488104746447205 999490791920163086 20722782290 20722782322 999917106
      999884825242900282 999887513007110361 20723182924 20723182953 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2812)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 999516586 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2813 : (∀ t : ℝ, 1000000 ≤ t → t < 1000000000 → RtT 2 1 1 10 t) ∧ InvT 1000000000
  999967635190289132 999970323068320645 ∧
    ((20723265833 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1000000000 : ℕ) : ℝ) ∧ Real.log
      ((1000000000 : ℕ) : ℝ) ≤ ((20723265841 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2812
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2813 999917106 999884825242900282 999887513007110361 20723182924 20723182953 1000000000
      999967635190289132 999970323068320645 20723265833 20723265841 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2813)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 999917106 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
