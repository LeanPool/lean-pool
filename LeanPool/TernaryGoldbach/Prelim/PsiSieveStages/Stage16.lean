/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1920
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1925
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1930
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1935
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1940
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1945
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1950
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1955
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1960
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1965
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1970
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1975
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1980
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1985
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1990
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1995
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch2000
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch2005
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch2010
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch2015
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2020
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2021
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2022
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2023
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2024
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2025
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2026
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2027
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2028
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2029
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2030
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2031
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2032
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2033
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2034
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2035
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2036
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2037
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2038
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From2039
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage15

/-! Sieve estimates for checkpoints 1920 through 2039. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg1920 : (∀ t : ℝ, 1000000 ≤ t → t < 632631772 → RtT 2 1 1 10 t) ∧ InvT 632631772
  632606944087451019 632609108171921030 ∧
    ((20265399068 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((632631772 : ℕ) : ℝ) ∧ Real.log
      ((632631772 : ℕ) : ℝ) ≤ ((20265399115 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1919
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1920 632216698 632194266584875959 632196429925347802 20264742749 20264742791 632631772
      632606944087451019 632609108171921030 20265399068 20265399115 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1920)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 632216698 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1921 : (∀ t : ℝ, 1000000 ≤ t → t < 633032624 → RtT 2 1 1 10 t) ∧ InvT 633032624
  633006765997287923 633008930863349967 ∧
    ((20266032496 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((633032624 : ℕ) : ℝ) ∧ Real.log
      ((633032624 : ℕ) : ℝ) ≤ ((20266032539 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1920
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1921 632631772 632606944087451019 632609108171921030 20265399068 20265399115 633032624
      633006765997287923 633008930863349967 20266032496 20266032539 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1921)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 632631772 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1922 : (∀ t : ℝ, 1000000 ≤ t → t < 633455517 → RtT 2 1 1 10 t) ∧ InvT 633455517
  633428447838015326 633430613522232686 ∧
    ((20266700314 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((633455517 : ℕ) : ℝ) ∧ Real.log
      ((633455517 : ℕ) : ℝ) ≤ ((20266700362 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1921
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1922 633032624 633006765997287923 633008930863349967 20266032496 20266032539 633455517
      633428447838015326 633430613522232686 20266700314 20266700362 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1922)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 633032624 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1923 : (∀ t : ℝ, 1000000 ≤ t → t < 633862069 → RtT 2 1 1 10 t) ∧ InvT 633862069
  633834294590778528 633836460989389355 ∧
    ((20267341909 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((633862069 : ℕ) : ℝ) ∧ Real.log
      ((633862069 : ℕ) : ℝ) ≤ ((20267341955 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1922
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1923 633455517 633428447838015326 633430613522232686 20266700314 20266700362 633862069
      633834294590778528 633836460989389355 20267341909 20267341955 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1923)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 633455517 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1924 : (∀ t : ℝ, 1000000 ≤ t → t < 634267761 → RtT 2 1 1 10 t) ∧ InvT 634267761
  634241268841111883 634243435996392345 ∧
    ((20267981738 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((634267761 : ℕ) : ℝ) ∧ Real.log
      ((634267761 : ℕ) : ℝ) ≤ ((20267981781 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1923
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1924 633862069 633834294590778528 633836460989389355 20267341909 20267341955 634267761
      634241268841111883 634243435996392345 20267981738 20267981781 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1924)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 633862069 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1925 : (∀ t : ℝ, 1000000 ≤ t → t < 634668440 → RtT 2 1 1 10 t) ∧ InvT 634668440
  634641729503244504 634643897393091725 ∧
    ((20268613256 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((634668440 : ℕ) : ℝ) ∧ Real.log
      ((634668440 : ℕ) : ℝ) ≤ ((20268613300 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1924
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1925 634267761 634241268841111883 634243435996392345 20267981738 20267981781 634668440
      634641729503244504 634643897393091725 20268613256 20268613300 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1925)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 634267761 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1926 : (∀ t : ℝ, 1000000 ≤ t → t < 635086583 → RtT 2 1 1 10 t) ∧ InvT 635086583
  635060080118416930 635062248764352209 ∧
    ((20269271876 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((635086583 : ℕ) : ℝ) ∧ Real.log
      ((635086583 : ℕ) : ℝ) ≤ ((20269271922 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1925
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1926 634668440 634641729503244504 634643897393091725 20268613256 20268613300 635086583
      635060080118416930 635062248764352209 20269271876 20269271922 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1926)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 634668440 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1927 : (∀ t : ℝ, 1000000 ≤ t → t < 635497382 → RtT 2 1 1 10 t) ∧ InvT 635497382
  635468856686478054 635471026057952766 ∧
    ((20269918506 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((635497382 : ℕ) : ℝ) ∧ Real.log
      ((635497382 : ℕ) : ℝ) ≤ ((20269918551 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1926
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1927 635086583 635060080118416930 635062248764352209 20269271876 20269271922 635497382
      635468856686478054 635471026057952766 20269918506 20269918551 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1927)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 635086583 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1928 : (∀ t : ℝ, 1000000 ≤ t → t < 635913221 → RtT 2 1 1 10 t) ∧ InvT 635913221
  635887943648221294 635890113772559620 ∧
    ((20270572644 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((635913221 : ℕ) : ℝ) ∧ Real.log
      ((635913221 : ℕ) : ℝ) ≤ ((20270572691 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1927
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1928 635497382 635468856686478054 635471026057952766 20269918506 20269918551 635913221
      635887943648221294 635890113772559620 20270572644 20270572691 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1928)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 635497382 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1929 : (∀ t : ℝ, 1000000 ≤ t → t < 636332428 → RtT 2 1 1 10 t) ∧ InvT 636332428
  636308341486403363 636310512415279063 ∧
    ((20271231648 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((636332428 : ℕ) : ℝ) ∧ Real.log
      ((636332428 : ℕ) : ℝ) ≤ ((20271231692 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1928
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1929 635913221 635887943648221294 635890113772559620 20270572644 20270572691 636332428
      636308341486403363 636310512415279063 20271231648 20271231692 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1929)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 635913221 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1930 : (∀ t : ℝ, 1000000 ≤ t → t < 636733729 → RtT 2 1 1 10 t) ∧ InvT 636733729
  636708541983609789 636710713690859880 ∧
    ((20271862098 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((636733729 : ℕ) : ℝ) ∧ Real.log
      ((636733729 : ℕ) : ℝ) ≤ ((20271862140 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1929
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1930 636332428 636308341486403363 636310512415279063 20271231648 20271231692 636733729
      636708541983609789 636710713690859880 20271862098 20271862140 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1930)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 636332428 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1931 : (∀ t : ℝ, 1000000 ≤ t → t < 637154752 → RtT 2 1 1 10 t) ∧ InvT 637154752
  637130953259409219 637133125777535618 ∧
    ((20272523102 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((637154752 : ℕ) : ℝ) ∧ Real.log
      ((637154752 : ℕ) : ℝ) ≤ ((20272523143 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1930
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1931 636733729 636708541983609789 636710713690859880 20271862098 20271862140 637154752
      637130953259409219 637133125777535618 20272523102 20272523143 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1931)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 636733729 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1932 : (∀ t : ℝ, 1000000 ≤ t → t < 637575268 → RtT 2 1 1 10 t) ∧ InvT 637575268
  637553783788094763 637555957072637339 ∧
    ((20273182873 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((637575268 : ℕ) : ℝ) ∧ Real.log
      ((637575268 : ℕ) : ℝ) ≤ ((20273182916 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1931
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1932 637154752 637130953259409219 637133125777535618 20272523102 20272523143 637575268
      637553783788094763 637555957072637339 20273182873 20273182916 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1932)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 637154752 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1933 : (∀ t : ℝ, 1000000 ≤ t → t < 637976298 → RtT 2 1 1 10 t) ∧ InvT 637976298
  637952928063044880 637955102076673077 ∧
    ((20273811668 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((637976298 : ℕ) : ℝ) ∧ Real.log
      ((637976298 : ℕ) : ℝ) ≤ ((20273811714 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1932
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1933 637575268 637553783788094763 637555957072637339 20273182873 20273182916 637976298
      637952928063044880 637955102076673077 20273811668 20273811714 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1933)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 637575268 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1934 : (∀ t : ℝ, 1000000 ≤ t → t < 638400156 → RtT 2 1 1 10 t) ∧ InvT 638400156
  638376413981502416 638378588766502144 ∧
    ((20274475827 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((638400156 : ℕ) : ℝ) ∧ Real.log
      ((638400156 : ℕ) : ℝ) ≤ ((20274475871 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1933
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1934 637976298 637952928063044880 637955102076673077 20273811668 20273811714 638400156
      638376413981502416 638378588766502144 20274475827 20274475871 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1934)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 637976298 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1935 : (∀ t : ℝ, 1000000 ≤ t → t < 638804310 → RtT 2 1 1 10 t) ∧ InvT 638804310
  638779577830743607 638781753357110039 ∧
    ((20275108700 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((638804310 : ℕ) : ℝ) ∧ Real.log
      ((638804310 : ℕ) : ℝ) ≤ ((20275108743 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1934
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1935 638400156 638376413981502416 638378588766502144 20274475827 20274475871 638804310
      638779577830743607 638781753357110039 20275108700 20275108743 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1935)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 638400156 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1936 : (∀ t : ℝ, 1000000 ≤ t → t < 639207208 → RtT 2 1 1 10 t) ∧ InvT 639207208
  639182754255382521 639184930565868692 ∧
    ((20275739206 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((639207208 : ℕ) : ℝ) ∧ Real.log
      ((639207208 : ℕ) : ℝ) ≤ ((20275739252 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1935
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1936 638804310 638779577830743607 638781753357110039 20275108700 20275108743 639207208
      639182754255382521 639184930565868692 20275739206 20275739252 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1936)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 638804310 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1937 : (∀ t : ℝ, 1000000 ≤ t → t < 639631230 → RtT 2 1 1 10 t) ∧ InvT 639631230
  639606118211625001 639608295337263177 ∧
    ((20276402341 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((639631230 : ℕ) : ℝ) ∧ Real.log
      ((639631230 : ℕ) : ℝ) ≤ ((20276402388 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1936
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1937 639207208 639182754255382521 639184930565868692 20275739206 20275739252 639631230
      639606118211625001 639608295337263177 20276402341 20276402388 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1937)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 639207208 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1938 : (∀ t : ℝ, 1000000 ≤ t → t < 640053328 → RtT 2 1 1 10 t) ∧ InvT 640053328
  640028826844768367 640031004780038970 ∧
    ((20277062033 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((640053328 : ℕ) : ℝ) ∧ Real.log
      ((640053328 : ℕ) : ℝ) ≤ ((20277062080 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1937
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1938 639631230 639606118211625001 639608295337263177 20276402341 20276402388 640053328
      640028826844768367 640031004780038970 20277062033 20277062080 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1938)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 639631230 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1939 : (∀ t : ℝ, 1000000 ≤ t → t < 640461792 → RtT 2 1 1 10 t) ∧ InvT 640461792
  640438612056122683 640440790750838767 ∧
    ((20277700004 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((640461792 : ℕ) : ℝ) ∧ Real.log
      ((640461792 : ℕ) : ℝ) ≤ ((20277700046 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1938
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1939 640053328 640028826844768367 640031004780038970 20277062033 20277062080 640461792
      640438612056122683 640440790750838767 20277700004 20277700046 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1939)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 640053328 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1940 : (∀ t : ℝ, 1000000 ≤ t → t < 640881298 → RtT 2 1 1 10 t) ∧ InvT 640881298
  640859015752514511 640861195202371900 ∧
    ((20278354794 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((640881298 : ℕ) : ℝ) ∧ Real.log
      ((640881298 : ℕ) : ℝ) ≤ ((20278354839 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1939
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1940 640461792 640438612056122683 640440790750838767 20277700004 20277700046 640881298
      640859015752514511 640861195202371900 20278354794 20278354839 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1940)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 640461792 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1941 : (∀ t : ℝ, 1000000 ≤ t → t < 641299092 → RtT 2 1 1 10 t) ∧ InvT 641299092
  641275417805359559 641277597999332475 ∧
    ((20279006486 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((641299092 : ℕ) : ℝ) ∧ Real.log
      ((641299092 : ℕ) : ℝ) ≤ ((20279006529 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1940
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1941 640881298 640859015752514511 640861195202371900 20278354794 20278354839 641299092
      641275417805359559 641277597999332475 20279006486 20279006529 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1941)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 640881298 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1942 : (∀ t : ℝ, 1000000 ≤ t → t < 641720292 → RtT 2 1 1 10 t) ∧ InvT 641720292
  641698282103594240 641700463019502856 ∧
    ((20279663061 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((641720292 : ℕ) : ℝ) ∧ Real.log
      ((641720292 : ℕ) : ℝ) ≤ ((20279663109 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1941
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1942 641299092 641275417805359559 641277597999332475 20279006486 20279006529 641720292
      641698282103594240 641700463019502856 20279663061 20279663109 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1942)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 641299092 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1943 : (∀ t : ℝ, 1000000 ≤ t → t < 642139762 → RtT 2 1 1 10 t) ∧ InvT 642139762
  642115218029670145 642117399693684356 ∧
    ((20280316513 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((642139762 : ℕ) : ℝ) ∧ Real.log
      ((642139762 : ℕ) : ℝ) ≤ ((20280316558 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1942
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1943 641720292 641698282103594240 641700463019502856 20279663061 20279663109 642139762
      642115218029670145 642117399693684356 20280316513 20280316558 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1943)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 641720292 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1944 : (∀ t : ℝ, 1000000 ≤ t → t < 642558148 → RtT 2 1 1 10 t) ∧ InvT 642558148
  642534357673723771 642536540130293857 ∧
    ((20280967850 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((642558148 : ℕ) : ℝ) ∧ Real.log
      ((642558148 : ℕ) : ℝ) ≤ ((20280967896 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1943
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1944 642139762 642115218029670145 642117399693684356 20280316513 20280316558 642558148
      642534357673723771 642536540130293857 20280967850 20280967896 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1944)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 642139762 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1945 : (∀ t : ℝ, 1000000 ≤ t → t < 642975466 → RtT 2 1 1 10 t) ∧ InvT 642975466
  642950935033291391 642953118275217745 ∧
    ((20281617103 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((642975466 : ℕ) : ℝ) ∧ Real.log
      ((642975466 : ℕ) : ℝ) ≤ ((20281617147 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1944
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1945 642558148 642534357673723771 642536540130293857 20280967850 20280967896 642975466
      642950935033291391 642953118275217745 20281617103 20281617147 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1945)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 642558148 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1946 : (∀ t : ℝ, 1000000 ≤ t → t < 643399697 → RtT 2 1 1 10 t) ∧ InvT 643399697
  643374320266865453 643376504319374289 ∧
    ((20282276681 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((643399697 : ℕ) : ℝ) ∧ Real.log
      ((643399697 : ℕ) : ℝ) ≤ ((20282276723 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1945
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1946 642975466 642950935033291391 642953118275217745 20281617103 20281617147 643399697
      643374320266865453 643376504319374289 20282276681 20282276723 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1946)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 642975466 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1947 : (∀ t : ℝ, 1000000 ≤ t → t < 643814166 → RtT 2 1 1 10 t) ∧ InvT 643814166
  643788348591827588 643790533418345810 ∧
    ((20282920657 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((643814166 : ℕ) : ℝ) ∧ Real.log
      ((643814166 : ℕ) : ℝ) ≤ ((20282920703 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1946
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1947 643399697 643374320266865453 643376504319374289 20282276681 20282276723 643814166
      643788348591827588 643790533418345810 20282920657 20282920703 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1947)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 643399697 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1948 : (∀ t : ℝ, 1000000 ≤ t → t < 644221002 → RtT 2 1 1 10 t) ∧ InvT 644221002
  644193201623456683 644195387193072590 ∧
    ((20283552375 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((644221002 : ℕ) : ℝ) ∧ Real.log
      ((644221002 : ℕ) : ℝ) ≤ ((20283552417 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1947
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1948 643814166 643788348591827588 643790533418345810 20282920657 20282920703 644221002
      644193201623456683 644195387193072590 20283552375 20283552417 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1948)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 643814166 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1949 : (∀ t : ℝ, 1000000 ≤ t → t < 644628602 → RtT 2 1 1 10 t) ∧ InvT 644628602
  644597702200070935 644599888435289559 ∧
    ((20284184879 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((644628602 : ℕ) : ℝ) ∧ Real.log
      ((644628602 : ℕ) : ℝ) ≤ ((20284184921 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1948
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1949 644221002 644193201623456683 644195387193072590 20283552375 20283552417 644628602
      644597702200070935 644599888435289559 20284184879 20284184921 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1949)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 644221002 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1950 : (∀ t : ℝ, 1000000 ≤ t → t < 645039479 → RtT 2 1 1 10 t) ∧ InvT 645039479
  645008848461744983 645011035343423941 ∧
    ((20284822058 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((645039479 : ℕ) : ℝ) ∧ Real.log
      ((645039479 : ℕ) : ℝ) ≤ ((20284822100 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1949
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1950 644628602 644597702200070935 644599888435289559 20284184879 20284184921 645039479
      645008848461744983 645011035343423941 20284822058 20284822100 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1950)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 644628602 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1951 : (∀ t : ℝ, 1000000 ≤ t → t < 645444872 → RtT 2 1 1 10 t) ∧ InvT 645444872
  645415260863146717 645417448374967011 ∧
    ((20285450339 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((645444872 : ℕ) : ℝ) ∧ Real.log
      ((645444872 : ℕ) : ℝ) ≤ ((20285450384 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1950
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1951 645039479 645008848461744983 645011035343423941 20284822058 20284822100 645444872
      645415260863146717 645417448374967011 20285450339 20285450384 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1951)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 645039479 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1952 : (∀ t : ℝ, 1000000 ≤ t → t < 645860908 → RtT 2 1 1 10 t) ∧ InvT 645860908
  645833938531688408 645836126783496310 ∧
    ((20286094703 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((645860908 : ℕ) : ℝ) ∧ Real.log
      ((645860908 : ℕ) : ℝ) ≤ ((20286094748 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1951
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1952 645444872 645415260863146717 645417448374967011 20285450339 20285450384 645860908
      645833938531688408 645836126783496310 20286094703 20286094748 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1952)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 645444872 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1953 : (∀ t : ℝ, 1000000 ≤ t → t < 646272819 → RtT 2 1 1 10 t) ∧ InvT 646272819
  646245224878451179 646247413891203182 ∧
    ((20286732275 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((646272819 : ℕ) : ℝ) ∧ Real.log
      ((646272819 : ℕ) : ℝ) ≤ ((20286732313 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1952
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1953 645860908 645833938531688408 645836126783496310 20286094703 20286094748 646272819
      646245224878451179 646247413891203182 20286732275 20286732313 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1953)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 645860908 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1954 : (∀ t : ℝ, 1000000 ≤ t → t < 646679447 → RtT 2 1 1 10 t) ∧ InvT 646679447
  646653643337203811 646655833095782628 ∧
    ((20287361263 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((646679447 : ℕ) : ℝ) ∧ Real.log
      ((646679447 : ℕ) : ℝ) ≤ ((20287361306 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1953
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1954 646272819 646245224878451179 646247413891203182 20286732275 20286732313 646679447
      646653643337203811 646655833095782628 20287361263 20287361306 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1954)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 646272819 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1955 : (∀ t : ℝ, 1000000 ≤ t → t < 647102562 → RtT 2 1 1 10 t) ∧ InvT 647102562
  647075606620520053 647077797136209935 ∧
    ((20288015340 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((647102562 : ℕ) : ℝ) ∧ Real.log
      ((647102562 : ℕ) : ℝ) ≤ ((20288015382 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1954
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1955 646679447 646653643337203811 646655833095782628 20287361263 20287361306 647102562
      647075606620520053 647077797136209935 20288015340 20288015382 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1955)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 646679447 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1956 : (∀ t : ℝ, 1000000 ≤ t → t < 647513903 → RtT 2 1 1 10 t) ∧ InvT 647513903
  647487905751716061 647490097027609204 ∧
    ((20288650799 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((647513903 : ℕ) : ℝ) ∧ Real.log
      ((647513903 : ℕ) : ℝ) ≤ ((20288650844 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1955
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1956 647102562 647075606620520053 647077797136209935 20288015340 20288015382 647513903
      647487905751716061 647490097027609204 20288650799 20288650844 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1956)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 647102562 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1957 : (∀ t : ℝ, 1000000 ≤ t → t < 647934042 → RtT 2 1 1 10 t) ∧ InvT 647934042
  647908921898096967 647911113966632949 ∧
    ((20289299440 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((647934042 : ℕ) : ℝ) ∧ Real.log
      ((647934042 : ℕ) : ℝ) ≤ ((20289299486 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1956
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1957 647513903 647487905751716061 647490097027609204 20288650799 20288650844 647934042
      647908921898096967 647911113966632949 20289299440 20289299486 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1957)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 647513903 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1958 : (∀ t : ℝ, 1000000 ≤ t → t < 648335426 → RtT 2 1 1 10 t) ∧ InvT 648335426
  648309397827903038 648311590661050973 ∧
    ((20289918732 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((648335426 : ℕ) : ℝ) ∧ Real.log
      ((648335426 : ℕ) : ℝ) ≤ ((20289918774 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1957
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1958 647934042 647908921898096967 647911113966632949 20289299440 20289299486 648335426
      648309397827903038 648311590661050973 20289918732 20289918774 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1958)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 647934042 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1959 : (∀ t : ℝ, 1000000 ≤ t → t < 648739500 → RtT 2 1 1 10 t) ∧ InvT 648739500
  648714248392174698 648716442002852107 ∧
    ((20290541785 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((648739500 : ℕ) : ℝ) ∧ Real.log
      ((648739500 : ℕ) : ℝ) ≤ ((20290541830 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1958
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1959 648335426 648309397827903038 648311590661050973 20289918732 20289918774 648739500
      648714248392174698 648716442002852107 20290541785 20290541830 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1959)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 648335426 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1960 : (∀ t : ℝ, 1000000 ≤ t → t < 649159597 → RtT 2 1 1 10 t) ∧ InvT 649159597
  649132970310330355 649135164707440454 ∧
    ((20291189134 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((649159597 : ℕ) : ℝ) ∧ Real.log
      ((649159597 : ℕ) : ℝ) ≤ ((20291189180 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1959
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1960 648739500 648714248392174698 648716442002852107 20290541785 20290541830 649159597
      649132970310330355 649135164707440454 20291189134 20291189180 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1960)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 648739500 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1961 : (∀ t : ℝ, 1000000 ≤ t → t < 649579017 → RtT 2 1 1 10 t) ∧ InvT 649579017
  649553511511111775 649555706696355076 ∧
    ((20291835024 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((649579017 : ℕ) : ℝ) ∧ Real.log
      ((649579017 : ℕ) : ℝ) ≤ ((20291835066 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1960
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1961 649159597 649132970310330355 649135164707440454 20291189134 20291189180 649579017
      649553511511111775 649555706696355076 20291835024 20291835066 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1961)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 649159597 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1962 : (∀ t : ℝ, 1000000 ≤ t → t < 649982440 → RtT 2 1 1 10 t) ∧ InvT 649982440
  649956168165774240 649958364121575465 ∧
    ((20292455885 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((649982440 : ℕ) : ℝ) ∧ Real.log
      ((649982440 : ℕ) : ℝ) ≤ ((20292455928 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1961
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1962 649579017 649553511511111775 649555706696355076 20291835024 20291835066 649982440
      649956168165774240 649958364121575465 20292455885 20292455928 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1962)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 649579017 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1963 : (∀ t : ℝ, 1000000 ≤ t → t < 650402446 → RtT 2 1 1 10 t) ∧ InvT 650402446
  650378399606093487 650380596353262342 ∧
    ((20293101856 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((650402446 : ℕ) : ℝ) ∧ Real.log
      ((650402446 : ℕ) : ℝ) ≤ ((20293101899 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1962
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1963 649982440 649956168165774240 649958364121575465 20292455885 20292455928 650402446
      650378399606093487 650380596353262342 20293101856 20293101899 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1963)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 649982440 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1964 : (∀ t : ℝ, 1000000 ≤ t → t < 650803758 → RtT 2 1 1 10 t) ∧ InvT 650803758
  650781406084982371 650783603553590855 ∧
    ((20293718687 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((650803758 : ℕ) : ℝ) ∧ Real.log
      ((650803758 : ℕ) : ℝ) ≤ ((20293718729 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1963
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1964 650402446 650378399606093487 650380596353262342 20293101856 20293101899 650803758
      650781406084982371 650783603553590855 20293718687 20293718729 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1964)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 650402446 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1965 : (∀ t : ℝ, 1000000 ≤ t → t < 651208560 → RtT 2 1 1 10 t) ∧ InvT 651208560
  651185033691841205 651187231888522247 ∧
    ((20294340495 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((651208560 : ℕ) : ℝ) ∧ Real.log
      ((651208560 : ℕ) : ℝ) ≤ ((20294340540 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1964
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1965 650803758 650781406084982371 650783603553590855 20293718687 20293718729 651208560
      651185033691841205 651187231888522247 20294340495 20294340540 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1965)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 650803758 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1966 : (∀ t : ℝ, 1000000 ≤ t → t < 651628066 → RtT 2 1 1 10 t) ∧ InvT 651628066
  651604178964159469 651606377900969620 ∧
    ((20294984484 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((651628066 : ℕ) : ℝ) ∧ Real.log
      ((651628066 : ℕ) : ℝ) ≤ ((20294984529 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1965
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1966 651208560 651185033691841205 651187231888522247 20294340495 20294340540 651628066
      651604178964159469 651606377900969620 20294984484 20294984529 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1966)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 651208560 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1967 : (∀ t : ℝ, 1000000 ≤ t → t < 652030900 → RtT 2 1 1 10 t) ∧ InvT 652030900
  652005822452559184 652008022154343535 ∧
    ((20295602490 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((652030900 : ℕ) : ℝ) ∧ Real.log
      ((652030900 : ℕ) : ℝ) ≤ ((20295602531 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1966
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1967 651628066 651604178964159469 651606377900969620 20294984484 20294984529 652030900
      652005822452559184 652008022154343535 20295602490 20295602531 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1967)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 651628066 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1968 : (∀ t : ℝ, 1000000 ≤ t → t < 652432482 → RtT 2 1 1 10 t) ∧ InvT 652432482
  652405407941698099 652407608401818583 ∧
    ((20296218196 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((652432482 : ℕ) : ℝ) ∧ Real.log
      ((652432482 : ℕ) : ℝ) ≤ ((20296218236 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1967
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1968 652030900 652005822452559184 652008022154343535 20295602490 20295602531 652432482
      652405407941698099 652407608401818583 20296218196 20296218236 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1968)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 652030900 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1969 : (∀ t : ℝ, 1000000 ≤ t → t < 652855102 → RtT 2 1 1 10 t) ∧ InvT 652855102
  652830193865216153 652832395123333802 ∧
    ((20296865743 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((652855102 : ℕ) : ℝ) ∧ Real.log
      ((652855102 : ℕ) : ℝ) ≤ ((20296865789 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1968
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1969 652432482 652405407941698099 652407608401818583 20296218196 20296218236 652855102
      652830193865216153 652832395123333802 20296865743 20296865789 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1969)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 652432482 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1970 : (∀ t : ℝ, 1000000 ≤ t → t < 653259101 → RtT 2 1 1 10 t) ∧ InvT 653259101
  653233599842350618 653235801869402414 ∧
    ((20297484372 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((653259101 : ℕ) : ℝ) ∧ Real.log
      ((653259101 : ℕ) : ℝ) ≤ ((20297484413 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1969
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1970 652855102 652830193865216153 652832395123333802 20296865743 20296865789 653259101
      653233599842350618 653235801869402414 20297484372 20297484413 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1970)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 652855102 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1971 : (∀ t : ℝ, 1000000 ≤ t → t < 653663914 → RtT 2 1 1 10 t) ∧ InvT 653663914
  653638114201097824 653640317000255587 ∧
    ((20298103862 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((653663914 : ℕ) : ℝ) ∧ Real.log
      ((653663914 : ℕ) : ℝ) ≤ ((20298103905 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1970
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1971 653259101 653233599842350618 653235801869402414 20297484372 20297484413 653663914
      653638114201097824 653640317000255587 20298103862 20298103905 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1971)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 653259101 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1972 : (∀ t : ℝ, 1000000 ≤ t → t < 654078822 → RtT 2 1 1 10 t) ∧ InvT 654078822
  654055855319172175 654058058887752746 ∧
    ((20298738402 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((654078822 : ℕ) : ℝ) ∧ Real.log
      ((654078822 : ℕ) : ℝ) ≤ ((20298738448 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1971
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1972 653663914 653638114201097824 653640317000255587 20298103862 20298103905 654078822
      654055855319172175 654058058887752746 20298738402 20298738448 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1972)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 653663914 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1973 : (∀ t : ℝ, 1000000 ≤ t → t < 654487048 → RtT 2 1 1 10 t) ∧ InvT 654487048
  654463053887134894 654465258152175237 ∧
    ((20299362334 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((654487048 : ℕ) : ℝ) ∧ Real.log
      ((654487048 : ℕ) : ℝ) ≤ ((20299362375 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1972
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1973 654078822 654055855319172175 654058058887752746 20298738402 20298738448 654487048
      654463053887134894 654465258152175237 20299362334 20299362375 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1973)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 654078822 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1974 : (∀ t : ℝ, 1000000 ≤ t → t < 654896068 → RtT 2 1 1 10 t) ∧ InvT 654896068
  654871543855387123 654873748860755512 ∧
    ((20299987086 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((654896068 : ℕ) : ℝ) ∧ Real.log
      ((654896068 : ℕ) : ℝ) ≤ ((20299987128 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1973
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1974 654487048 654463053887134894 654465258152175237 20299362334 20299362375 654896068
      654871543855387123 654873748860755512 20299987086 20299987128 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1974)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 654487048 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1975 : (∀ t : ℝ, 1000000 ≤ t → t < 655303857 → RtT 2 1 1 10 t) ∧ InvT 655303857
  655278341157127463 655280546942592197 ∧
    ((20300609568 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((655303857 : ℕ) : ℝ) ∧ Real.log
      ((655303857 : ℕ) : ℝ) ≤ ((20300609613 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1974
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1975 654896068 654871543855387123 654873748860755512 20299987086 20299987128 655303857
      655278341157127463 655280546942592197 20300609568 20300609613 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1975)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 654896068 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1976 : (∀ t : ℝ, 1000000 ≤ t → t < 655723330 → RtT 2 1 1 10 t) ∧ InvT 655723330
  655694509808081131 655696716367022875 ∧
    ((20301249483 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((655723330 : ℕ) : ℝ) ∧ Real.log
      ((655723330 : ℕ) : ℝ) ≤ ((20301249525 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1975
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1976 655303857 655278341157127463 655280546942592197 20300609568 20300609613 655723330
      655694509808081131 655696716367022875 20301249483 20301249525 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1976)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 655303857 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1977 : (∀ t : ℝ, 1000000 ≤ t → t < 656132949 → RtT 2 1 1 10 t) ∧ InvT 656132949
  656107219874664759 656109427181984742 ∧
    ((20301873971 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((656132949 : ℕ) : ℝ) ∧ Real.log
      ((656132949 : ℕ) : ℝ) ≤ ((20301874012 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1976
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1977 655723330 655694509808081131 655696716367022875 20301249483 20301249525 656132949
      656107219874664759 656109427181984742 20301873971 20301874012 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1977)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 655723330 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1978 : (∀ t : ℝ, 1000000 ≤ t → t < 656539698 → RtT 2 1 1 10 t) ∧ InvT 656539698
  656512877405156478 656515085486914560 ∧
    ((20302493700 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((656539698 : ℕ) : ℝ) ∧ Real.log
      ((656539698 : ℕ) : ℝ) ≤ ((20302493737 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1977
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1978 656132949 656107219874664759 656109427181984742 20301873971 20301874012 656539698
      656512877405156478 656515085486914560 20302493700 20302493737 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1978)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 656132949 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1979 : (∀ t : ℝ, 1000000 ≤ t → t < 656944552 → RtT 2 1 1 10 t) ∧ InvT 656944552
  656919562437521733 656921771291603912 ∧
    ((20303110155 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((656944552 : ℕ) : ℝ) ∧ Real.log
      ((656944552 : ℕ) : ℝ) ≤ ((20303110196 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1978
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1979 656539698 656512877405156478 656515085486914560 20302493700 20302493737 656944552
      656919562437521733 656921771291603912 20303110155 20303110196 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1979)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 656539698 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1980 : (∀ t : ℝ, 1000000 ≤ t → t < 657346342 → RtT 2 1 1 10 t) ∧ InvT 657346342
  657322219410113361 657324429022651973 ∧
    ((20303721574 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((657346342 : ℕ) : ℝ) ∧ Real.log
      ((657346342 : ℕ) : ℝ) ≤ ((20303721615 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1979
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1980 656944552 656919562437521733 656921771291603912 20303110155 20303110196 657346342
      657322219410113361 657324429022651973 20303721574 20303721615 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1980)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 656944552 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1981 : (∀ t : ℝ, 1000000 ≤ t → t < 657754506 → RtT 2 1 1 10 t) ∧ InvT 657754506
  657730756462432356 657732966810220716 ∧
    ((20304342306 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((657754506 : ℕ) : ℝ) ∧ Real.log
      ((657754506 : ℕ) : ℝ) ≤ ((20304342349 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1980
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1981 657346342 657322219410113361 657324429022651973 20303721574 20303721615 657754506
      657730756462432356 657732966810220716 20304342306 20304342349 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1981)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 657346342 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1982 : (∀ t : ℝ, 1000000 ≤ t → t < 658159230 → RtT 2 1 1 10 t) ∧ InvT 658159230
  658134432822453447 658136643890661831 ∧
    ((20304957428 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((658159230 : ℕ) : ℝ) ∧ Real.log
      ((658159230 : ℕ) : ℝ) ≤ ((20304957475 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1981
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1982 657754506 657730756462432356 657732966810220716 20304342306 20304342349 658159230
      658134432822453447 658136643890661831 20304957428 20304957475 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1982)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 657754506 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1983 : (∀ t : ℝ, 1000000 ≤ t → t < 658582590 → RtT 2 1 1 10 t) ∧ InvT 658582590
  658557411681484552 658559623538308356 ∧
    ((20305600470 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((658582590 : ℕ) : ℝ) ∧ Real.log
      ((658582590 : ℕ) : ℝ) ≤ ((20305600514 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1982
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1983 658159230 658134432822453447 658136643890661831 20304957428 20304957475 658582590
      658557411681484552 658559623538308356 20305600470 20305600514 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1983)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 658159230 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1984 : (∀ t : ℝ, 1000000 ≤ t → t < 658984518 → RtT 2 1 1 10 t) ∧ InvT 658984518
  658960158660035777 658962371273716749 ∧
    ((20306210579 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((658984518 : ℕ) : ℝ) ∧ Real.log
      ((658984518 : ℕ) : ℝ) ≤ ((20306210620 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1983
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1984 658582590 658557411681484552 658559623538308356 20305600470 20305600514 658984518
      658960158660035777 658962371273716749 20306210579 20306210620 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1984)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 658582590 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1985 : (∀ t : ℝ, 1000000 ≤ t → t < 659395830 → RtT 2 1 1 10 t) ∧ InvT 659395830
  659373213276461884 659375426638405740 ∧
    ((20306834545 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((659395830 : ℕ) : ℝ) ∧ Real.log
      ((659395830 : ℕ) : ℝ) ≤ ((20306834587 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1984
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1985 658984518 658960158660035777 658962371273716749 20306210579 20306210620 659395830
      659373213276461884 659375426638405740 20306834545 20306834587 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1985)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 658984518 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1986 : (∀ t : ℝ, 1000000 ≤ t → t < 659813812 → RtT 2 1 1 10 t) ∧ InvT 659813812
  659790951330576989 659793165417297059 ∧
    ((20307468231 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((659813812 : ℕ) : ℝ) ∧ Real.log
      ((659813812 : ℕ) : ℝ) ≤ ((20307468271 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1985
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1986 659395830 659373213276461884 659375426638405740 20306834545 20306834587 659813812
      659790951330576989 659793165417297059 20307468231 20307468271 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1986)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 659395830 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1987 : (∀ t : ℝ, 1000000 ≤ t → t < 660225088 → RtT 2 1 1 10 t) ∧ InvT 660225088
  660201757040344004 660203971828024477 ∧
    ((20308091355 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((660225088 : ℕ) : ℝ) ∧ Real.log
      ((660225088 : ℕ) : ℝ) ≤ ((20308091399 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1986
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1987 659813812 659790951330576989 659793165417297059 20307468231 20307468271 660225088
      660201757040344004 660203971828024477 20308091355 20308091399 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1987)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 659813812 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1988 : (∀ t : ℝ, 1000000 ≤ t → t < 660637582 → RtT 2 1 1 10 t) ∧ InvT 660637582
  660614565591311219 660616781084847956 ∧
    ((20308715940 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((660637582 : ℕ) : ℝ) ∧ Real.log
      ((660637582 : ℕ) : ℝ) ≤ ((20308715981 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1987
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1988 660225088 660201757040344004 660203971828024477 20308091355 20308091399 660637582
      660614565591311219 660616781084847956 20308715940 20308715981 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1988)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 660225088 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1989 : (∀ t : ℝ, 1000000 ≤ t → t < 661041676 → RtT 2 1 1 10 t) ∧ InvT 661041676
  661020177030655411 661022393203280641 ∧
    ((20309327423 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((661041676 : ℕ) : ℝ) ∧ Real.log
      ((661041676 : ℕ) : ℝ) ≤ ((20309327465 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1988
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1989 660637582 660614565591311219 660616781084847956 20308715940 20308715981 661041676
      661020177030655411 661022393203280641 20309327423 20309327465 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1989)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 660637582 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1990 : (∀ t : ℝ, 1000000 ≤ t → t < 661447906 → RtT 2 1 1 10 t) ∧ InvT 661447906
  661426328765598001 661428545585395695 ∧
    ((20309941765 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((661447906 : ℕ) : ℝ) ∧ Real.log
      ((661447906 : ℕ) : ℝ) ≤ ((20309941809 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1989
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1990 661041676 661020177030655411 661022393203280641 20309327423 20309327465 661447906
      661426328765598001 661428545585395695 20309941765 20309941809 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1990)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 661041676 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1991 : (∀ t : ℝ, 1000000 ≤ t → t < 661860732 → RtT 2 1 1 10 t) ∧ InvT 661860732
  661840048292752412 661842265749427122 ∧
    ((20310565695 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((661860732 : ℕ) : ℝ) ∧ Real.log
      ((661860732 : ℕ) : ℝ) ≤ ((20310565738 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1990
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1991 661447906 661426328765598001 661428545585395695 20309941765 20309941809 661860732
      661840048292752412 661842265749427122 20310565695 20310565738 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1991)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 661447906 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1992 : (∀ t : ℝ, 1000000 ≤ t → t < 662269818 → RtT 2 1 1 10 t) ∧ InvT 662269818
  662250815119725421 662253033202331640 ∧
    ((20311183590 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((662269818 : ℕ) : ℝ) ∧ Real.log
      ((662269818 : ℕ) : ℝ) ≤ ((20311183632 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1991
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1992 661860732 661840048292752412 661842265749427122 20310565695 20310565738 662269818
      662250815119725421 662253033202331640 20311183590 20311183632 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1992)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 661860732 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1993 : (∀ t : ℝ, 1000000 ≤ t → t < 662672830 → RtT 2 1 1 10 t) ∧ InvT 662672830
  662652657299208549 662654875984187081 ∧
    ((20311791936 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((662672830 : ℕ) : ℝ) ∧ Real.log
      ((662672830 : ℕ) : ℝ) ≤ ((20311791978 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1992
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1993 662269818 662250815119725421 662253033202331640 20311183590 20311183632 662672830
      662652657299208549 662654875984187081 20311791936 20311791978 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1993)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 662269818 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1994 : (∀ t : ℝ, 1000000 ≤ t → t < 663076368 → RtT 2 1 1 10 t) ∧ InvT 663076368
  663054775537489941 663056994826359891 ∧
    ((20312400706 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((663076368 : ℕ) : ℝ) ∧ Real.log
      ((663076368 : ℕ) : ℝ) ≤ ((20312400746 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1993
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1994 662672830 662652657299208549 662654875984187081 20311791936 20311791978 663076368
      663054775537489941 663056994826359891 20312400706 20312400746 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1994)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 662672830 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1995 : (∀ t : ℝ, 1000000 ≤ t → t < 663496648 → RtT 2 1 1 10 t) ∧ InvT 663496648
  663476325028436566 663478544975521704 ∧
    ((20313034340 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((663496648 : ℕ) : ℝ) ∧ Real.log
      ((663496648 : ℕ) : ℝ) ≤ ((20313034383 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1994
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1995 663076368 663054775537489941 663056994826359891 20312400706 20312400746 663496648
      663476325028436566 663478544975521704 20313034340 20313034383 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1995)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 663076368 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1996 : (∀ t : ℝ, 1000000 ≤ t → t < 663900840 → RtT 2 1 1 10 t) ∧ InvT 663900840
  663881352388294974 663883572943084829 ∧
    ((20313643338 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((663900840 : ℕ) : ℝ) ∧ Real.log
      ((663900840 : ℕ) : ℝ) ≤ ((20313643378 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1995
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1996 663496648 663476325028436566 663478544975521704 20313034340 20313034383 663900840
      663881352388294974 663883572943084829 20313643338 20313643378 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1996)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 663496648 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1997 : (∀ t : ℝ, 1000000 ≤ t → t < 664309618 → RtT 2 1 1 10 t) ∧ InvT 664309618
  664291023548743937 664293244695319222 ∧
    ((20314258872 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((664309618 : ℕ) : ℝ) ∧ Real.log
      ((664309618 : ℕ) : ℝ) ≤ ((20314258913 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1996
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1997 663900840 663881352388294974 663883572943084829 20313643338 20313643378 664309618
      664291023548743937 664293244695319222 20314258872 20314258913 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1997)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 663900840 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1998 : (∀ t : ℝ, 1000000 ≤ t → t < 664713340 → RtT 2 1 1 10 t) ∧ InvT 664713340
  664692398378867432 664694620126608308 ∧
    ((20314866417 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((664713340 : ℕ) : ℝ) ∧ Real.log
      ((664713340 : ℕ) : ℝ) ≤ ((20314866456 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1997
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1998 664309618 664291023548743937 664293244695319222 20314258872 20314258913 664713340
      664692398378867432 664694620126608308 20314866417 20314866456 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1998)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 664309618 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1999 : (∀ t : ℝ, 1000000 ≤ t → t < 665121282 → RtT 2 1 1 10 t) ∧ InvT 665121282
  665099636030326493 665101858462824337 ∧
    ((20315479939 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((665121282 : ℕ) : ℝ) ∧ Real.log
      ((665121282 : ℕ) : ℝ) ≤ ((20315479984 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1998
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1999 664713340 664692398378867432 664694620126608308 20314866417 20314866456 665121282
      665099636030326493 665101858462824337 20315479939 20315479984 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1999)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 664713340 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2000 : (∀ t : ℝ, 1000000 ≤ t → t < 665537748 → RtT 2 1 1 10 t) ∧ InvT 665537748
  665515398382972843 665517621491138700 ∧
    ((20316105894 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((665537748 : ℕ) : ℝ) ∧ Real.log
      ((665537748 : ℕ) : ℝ) ≤ ((20316105939 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1999
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2000 665121282 665099636030326493 665101858462824337 20315479939 20315479984 665537748
      665515398382972843 665517621491138700 20316105894 20316105939 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2000)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 665121282 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2001 : (∀ t : ℝ, 1000000 ≤ t → t < 665948790 → RtT 2 1 1 10 t) ∧ InvT 665948790
  665928065061181466 665930288830378225 ∧
    ((20316723313 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((665948790 : ℕ) : ℝ) ∧ Real.log
      ((665948790 : ℕ) : ℝ) ≤ ((20316723354 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2000
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2001 665537748 665515398382972843 665517621491138700 20316105894 20316105939 665948790
      665928065061181466 665930288830378225 20316723313 20316723354 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2001)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 665537748 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2002 : (∀ t : ℝ, 1000000 ≤ t → t < 666365340 → RtT 2 1 1 10 t) ∧ InvT 666365340
  666343791928338842 666346016371759417 ∧
    ((20317348616 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((666365340 : ℕ) : ℝ) ∧ Real.log
      ((666365340 : ℕ) : ℝ) ≤ ((20317348658 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2001
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2002 665948790 665928065061181466 665930288830378225 20316723313 20316723354 666365340
      666343791928338842 666346016371759417 20317348616 20317348658 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2002)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 665948790 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2003 : (∀ t : ℝ, 1000000 ≤ t → t < 666767536 → RtT 2 1 1 10 t) ∧ InvT 666767536
  666746345221603268 666748570329755086 ∧
    ((20317952002 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((666767536 : ℕ) : ℝ) ∧ Real.log
      ((666767536 : ℕ) : ℝ) ≤ ((20317952042 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2002
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2003 666365340 666343791928338842 666346016371759417 20317348616 20317348658 666767536
      666746345221603268 666748570329755086 20317952002 20317952042 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2003)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 666365340 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2004 : (∀ t : ℝ, 1000000 ≤ t → t < 667181992 → RtT 2 1 1 10 t) ∧ InvT 667181992
  667160796819906140 667163022595715189 ∧
    ((20318573398 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((667181992 : ℕ) : ℝ) ∧ Real.log
      ((667181992 : ℕ) : ℝ) ≤ ((20318573440 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2003
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2004 666767536 666746345221603268 666748570329755086 20317952002 20317952042 667181992
      667160796819906140 667163022595715189 20318573398 20318573440 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2004)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 666767536 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2005 : (∀ t : ℝ, 1000000 ≤ t → t < 667584432 → RtT 2 1 1 10 t) ∧ InvT 667584432
  667564532559375480 667566758966509738 ∧
    ((20319176412 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((667584432 : ℕ) : ℝ) ∧ Real.log
      ((667584432 : ℕ) : ℝ) ≤ ((20319176452 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2004
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2005 667181992 667160796819906140 667163022595715189 20318573398 20318573440 667584432
      667564532559375480 667566758966509738 20319176412 20319176452 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2005)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 667181992 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2006 : (∀ t : ℝ, 1000000 ≤ t → t < 668008372 → RtT 2 1 1 10 t) ∧ InvT 668008372
  667984251676246283 667986478776767017 ∧
    ((20319811242 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((668008372 : ℕ) : ℝ) ∧ Real.log
      ((668008372 : ℕ) : ℝ) ≤ ((20319811287 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2005
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2006 667584432 667564532559375480 667566758966509738 20319176412 20319176452 668008372
      667984251676246283 667986478776767017 20319811242 20319811287 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2006)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 667584432 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2007 : (∀ t : ℝ, 1000000 ≤ t → t < 668409556 → RtT 2 1 1 10 t) ∧ InvT 668409556
  668387158497993602 668389386299540005 ∧
    ((20320411632 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((668409556 : ℕ) : ℝ) ∧ Real.log
      ((668409556 : ℕ) : ℝ) ≤ ((20320411674 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2006
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2007 668008372 667984251676246283 667986478776767017 20319811242 20319811287 668409556
      668387158497993602 668389386299540005 20320411632 20320411674 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2007)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 668008372 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2008 : (∀ t : ℝ, 1000000 ≤ t → t < 668816656 → RtT 2 1 1 10 t) ∧ InvT 668816656
  668793348936185839 668795577414661148 ∧
    ((20321020501 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((668816656 : ℕ) : ℝ) ∧ Real.log
      ((668816656 : ℕ) : ℝ) ≤ ((20321020546 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2007
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2008 668409556 668387158497993602 668389386299540005 20320411632 20320411674 668816656
      668793348936185839 668795577414661148 20321020501 20321020546 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2008)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 668409556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2009 : (∀ t : ℝ, 1000000 ≤ t → t < 669229240 → RtT 2 1 1 10 t) ∧ InvT 669229240
  669204855480329532 669207084693943427 ∧
    ((20321637198 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((669229240 : ℕ) : ℝ) ∧ Real.log
      ((669229240 : ℕ) : ℝ) ≤ ((20321637239 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2008
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2009 668816656 668793348936185839 668795577414661148 20321020501 20321020546 669229240
      669204855480329532 669207084693943427 20321637198 20321637239 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2009)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 668816656 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2010 : (∀ t : ℝ, 1000000 ≤ t → t < 669644556 → RtT 2 1 1 10 t) ∧ InvT 669644556
  669620235704914813 669622465665053185 ∧
    ((20322257596 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((669644556 : ℕ) : ℝ) ∧ Real.log
      ((669644556 : ℕ) : ℝ) ≤ ((20322257639 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2009
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2010 669229240 669204855480329532 669207084693943427 20321637198 20321637239 669644556
      669620235704914813 669622465665053185 20322257596 20322257639 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2010)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 669229240 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2011 : (∀ t : ℝ, 1000000 ≤ t → t < 670046370 → RtT 2 1 1 10 t) ∧ InvT 670046370
  670021321332873079 670023552033479028 ∧
    ((20322857458 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((670046370 : ℕ) : ℝ) ∧ Real.log
      ((670046370 : ℕ) : ℝ) ≤ ((20322857498 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2010
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2011 669644556 669620235704914813 669622465665053185 20322257596 20322257639 670046370
      670021321332873079 670023552033479028 20322857458 20322857498 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2011)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 669644556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2012 : (∀ t : ℝ, 1000000 ≤ t → t < 670467432 → RtT 2 1 1 10 t) ∧ InvT 670467432
  670443900640191524 670446132067628687 ∧
    ((20323485666 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((670467432 : ℕ) : ℝ) ∧ Real.log
      ((670467432 : ℕ) : ℝ) ≤ ((20323485710 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2011
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2012 670046370 670021321332873079 670023552033479028 20322857458 20322857498 670467432
      670443900640191524 670446132067628687 20323485666 20323485710 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2012)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 670046370 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2013 : (∀ t : ℝ, 1000000 ≤ t → t < 670888702 → RtT 2 1 1 10 t) ∧ InvT 670888702
  670866350784148803 670868582937598206 ∧
    ((20324113791 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((670888702 : ℕ) : ℝ) ∧ Real.log
      ((670888702 : ℕ) : ℝ) ≤ ((20324113832 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2012
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2013 670467432 670443900640191524 670446132067628687 20323485666 20323485710 670888702
      670866350784148803 670868582937598206 20324113791 20324113832 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2013)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 670467432 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2014 : (∀ t : ℝ, 1000000 ≤ t → t < 671310508 → RtT 2 1 1 10 t) ∧ InvT 671310508
  671288061982645774 671290294823097028 ∧
    ((20324742322 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((671310508 : ℕ) : ℝ) ∧ Real.log
      ((671310508 : ℕ) : ℝ) ≤ ((20324742365 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2013
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2014 670888702 670866350784148803 670868582937598206 20324113791 20324113832 671310508
      671288061982645774 671290294823097028 20324742322 20324742365 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2014)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 670888702 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2015 : (∀ t : ℝ, 1000000 ≤ t → t < 671715490 → RtT 2 1 1 10 t) ∧ InvT 671715490
  671691188553567115 671693422099221193 ∧
    ((20325345410 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((671715490 : ℕ) : ℝ) ∧ Real.log
      ((671715490 : ℕ) : ℝ) ≤ ((20325345452 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2014
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2015 671310508 671288061982645774 671290294823097028 20324742322 20324742365 671715490
      671691188553567115 671693422099221193 20325345410 20325345452 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2015)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 671310508 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2016 : (∀ t : ℝ, 1000000 ≤ t → t < 672139738 → RtT 2 1 1 10 t) ∧ InvT 672139738
  672115506678749024 672117741000304618 ∧
    ((20325976798 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((672139738 : ℕ) : ℝ) ∧ Real.log
      ((672139738 : ℕ) : ℝ) ≤ ((20325976842 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2015
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2016 671715490 671691188553567115 671693422099221193 20325345410 20325345452 672139738
      672115506678749024 672117741000304618 20325976798 20325976842 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2016)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 671715490 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2017 : (∀ t : ℝ, 1000000 ≤ t → t < 672547642 → RtT 2 1 1 10 t) ∧ InvT 672547642
  672522194544508469 672524429625271296 ∧
    ((20326583490 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((672547642 : ℕ) : ℝ) ∧ Real.log
      ((672547642 : ℕ) : ℝ) ≤ ((20326583531 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2016
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2017 672139738 672115506678749024 672117741000304618 20325976798 20325976842 672547642
      672522194544508469 672524429625271296 20326583490 20326583531 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2017)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 672139738 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2018 : (∀ t : ℝ, 1000000 ≤ t → t < 672958410 → RtT 2 1 1 10 t) ∧ InvT 672958410
  672935277202431495 672937513014376238 ∧
    ((20327194068 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((672958410 : ℕ) : ℝ) ∧ Real.log
      ((672958410 : ℕ) : ℝ) ≤ ((20327194109 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2017
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2018 672547642 672522194544508469 672524429625271296 20326583490 20326583531 672958410
      672935277202431495 672937513014376238 20327194068 20327194109 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2018)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 672547642 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2019 : (∀ t : ℝ, 1000000 ≤ t → t < 673360422 → RtT 2 1 1 10 t) ∧ InvT 673360422
  673338574314871248 673340810785696392 ∧
    ((20327791269 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((673360422 : ℕ) : ℝ) ∧ Real.log
      ((673360422 : ℕ) : ℝ) ≤ ((20327791312 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2018
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2019 672958410 672935277202431495 672937513014376238 20327194068 20327194109 673360422
      673338574314871248 673340810785696392 20327791269 20327791312 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2019)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 672958410 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2020 : (∀ t : ℝ, 1000000 ≤ t → t < 673764876 → RtT 2 1 1 10 t) ∧ InvT 673764876
  673742737102858348 673744974237455939 ∧
    ((20328391739 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((673764876 : ℕ) : ℝ) ∧ Real.log
      ((673764876 : ℕ) : ℝ) ≤ ((20328391781 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2019
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2020 673360422 673338574314871248 673340810785696392 20327791269 20327791312 673764876
      673742737102858348 673744974237455939 20328391739 20328391781 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2020)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 673360422 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2021 : (∀ t : ℝ, 1000000 ≤ t → t < 674181288 → RtT 2 1 1 10 t) ∧ InvT 674181288
  674158296058039522 674160533895138801 ∧
    ((20329009584 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((674181288 : ℕ) : ℝ) ∧ Real.log
      ((674181288 : ℕ) : ℝ) ≤ ((20329009628 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2020
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2021 673764876 673742737102858348 673744974237455939 20328391739 20328391781 674181288
      674158296058039522 674160533895138801 20329009584 20329009628 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2021)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 673764876 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2022 : (∀ t : ℝ, 1000000 ≤ t → t < 674584926 → RtT 2 1 1 10 t) ∧ InvT 674584926
  674560917690023684 674563156268865001 ∧
    ((20329608115 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((674584926 : ℕ) : ℝ) ∧ Real.log
      ((674584926 : ℕ) : ℝ) ≤ ((20329608156 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2021
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2022 674181288 674158296058039522 674160533895138801 20329009584 20329009628 674584926
      674560917690023684 674563156268865001 20329608115 20329608156 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2022)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 674181288 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2023 : (∀ t : ℝ, 1000000 ≤ t → t < 675001462 → RtT 2 1 1 10 t) ∧ InvT 675001462
  674977558638827476 674979797962398589 ∧
    ((20330225393 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((675001462 : ℕ) : ℝ) ∧ Real.log
      ((675001462 : ℕ) : ℝ) ≤ ((20330225433 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2022
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2023 674584926 674560917690023684 674563156268865001 20329608115 20329608156 675001462
      674977558638827476 674979797962398589 20330225393 20330225433 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2023)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 674584926 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2024 : (∀ t : ℝ, 1000000 ≤ t → t < 675406889 → RtT 2 1 1 10 t) ∧ InvT 675406889
  675380509281513698 675382749349839570 ∧
    ((20330825844 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((675406889 : ℕ) : ℝ) ∧ Real.log
      ((675406889 : ℕ) : ℝ) ≤ ((20330825886 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2023
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2024 675001462 674977558638827476 674979797962398589 20330225393 20330225433 675406889
      675380509281513698 675382749349839570 20330825844 20330825886 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2024)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 675001462 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2025 : (∀ t : ℝ, 1000000 ≤ t → t < 675818934 → RtT 2 1 1 10 t) ∧ InvT 675818934
  675791766991415778 675794007831333255 ∧
    ((20331435730 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((675818934 : ℕ) : ℝ) ∧ Real.log
      ((675818934 : ℕ) : ℝ) ≤ ((20331435769 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2024
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2025 675406889 675380509281513698 675382749349839570 20330825844 20330825886 675818934
      675791766991415778 675794007831333255 20331435730 20331435769 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2025)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 675406889 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2026 : (∀ t : ℝ, 1000000 ≤ t → t < 676220419 → RtT 2 1 1 10 t) ∧ InvT 676220419
  676193745310924366 676195986885286627 ∧
    ((20332029624 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((676220419 : ℕ) : ℝ) ∧ Real.log
      ((676220419 : ℕ) : ℝ) ≤ ((20332029668 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2025
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2026 675818934 675791766991415778 675794007831333255 20331435730 20331435769 676220419
      676193745310924366 676195986885286627 20332029624 20332029668 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2026)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 675818934 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2027 : (∀ t : ℝ, 1000000 ≤ t → t < 676640215 → RtT 2 1 1 10 t) ∧ InvT 676640215
  676612835135526056 676615077462900268 ∧
    ((20332650227 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((676640215 : ℕ) : ℝ) ∧ Real.log
      ((676640215 : ℕ) : ℝ) ≤ ((20332650268 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2026
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2027 676220419 676193745310924366 676195986885286627 20332029624 20332029668 676640215
      676612835135526056 676615077462900268 20332650227 20332650268 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2027)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 676220419 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2028 : (∀ t : ℝ, 1000000 ≤ t → t < 677047194 → RtT 2 1 1 10 t) ∧ InvT 677047194
  677018233157020480 677020476190164054 ∧
    ((20333251518 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((677047194 : ℕ) : ℝ) ∧ Real.log
      ((677047194 : ℕ) : ℝ) ≤ ((20333251560 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2027
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2028 676640215 676612835135526056 676615077462900268 20332650227 20332650268 677047194
      677018233157020480 677020476190164054 20333251518 20333251560 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2028)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 676640215 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2029 : (∀ t : ℝ, 1000000 ≤ t → t < 677453697 → RtT 2 1 1 10 t) ∧ InvT 677453697
  677423887182963681 677426130881910420 ∧
    ((20333851746 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((677453697 : ℕ) : ℝ) ∧ Real.log
      ((677453697 : ℕ) : ℝ) ≤ ((20333851785 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2028
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2029 677047194 677018233157020480 677020476190164054 20333251518 20333251560 677453697
      677423887182963681 677426130881910420 20333851746 20333851785 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2029)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 677047194 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2030 : (∀ t : ℝ, 1000000 ≤ t → t < 677859784 → RtT 2 1 1 10 t) ∧ InvT 677859784
  677830142906806797 677832387236552195 ∧
    ((20334450996 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((677859784 : ℕ) : ℝ) ∧ Real.log
      ((677859784 : ℕ) : ℝ) ≤ ((20334451037 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2029
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2030 677453697 677423887182963681 677426130881910420 20333851746 20333851785 677859784
      677830142906806797 677832387236552195 20334450996 20334451037 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2030)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 677453697 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2031 : (∀ t : ℝ, 1000000 ≤ t → t < 678264318 → RtT 2 1 1 10 t) ∧ InvT 678264318
  678236613904176400 678238858897916287 ∧
    ((20335047597 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((678264318 : ℕ) : ℝ) ∧ Real.log
      ((678264318 : ℕ) : ℝ) ≤ ((20335047637 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2030
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2031 677859784 677830142906806797 677832387236552195 20334450996 20334451037 678264318
      678236613904176400 678238858897916287 20335047597 20335047637 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2031)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 677859784 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2032 : (∀ t : ℝ, 1000000 ≤ t → t < 678686353 → RtT 2 1 1 10 t) ∧ InvT 678686353
  678657921524787915 678660167235219338 ∧
    ((20335669633 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((678686353 : ℕ) : ℝ) ∧ Real.log
      ((678686353 : ℕ) : ℝ) ≤ ((20335669677 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2031
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2032 678264318 678236613904176400 678238858897916287 20335047597 20335047637 678686353
      678657921524787915 678660167235219338 20335669633 20335669677 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2032)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 678264318 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2033 : (∀ t : ℝ, 1000000 ≤ t → t < 679104618 → RtT 2 1 1 10 t) ∧ InvT 679104618
  679076191575783951 679078437990817731 ∧
    ((20336285728 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((679104618 : ℕ) : ℝ) ∧ Real.log
      ((679104618 : ℕ) : ℝ) ≤ ((20336285772 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2032
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2033 678686353 678657921524787915 678660167235219338 20335669633 20335669677 679104618
      679076191575783951 679078437990817731 20336285728 20336285772 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2033)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 678686353 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2034 : (∀ t : ℝ, 1000000 ≤ t → t < 679514903 → RtT 2 1 1 10 t) ∧ InvT 679514903
  679487173315211026 679489420448821971 ∧
    ((20336889701 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((679514903 : ℕ) : ℝ) ∧ Real.log
      ((679514903 : ℕ) : ℝ) ≤ ((20336889745 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2033
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2034 679104618 679076191575783951 679078437990817731 20336285728 20336285772 679514903
      679487173315211026 679489420448821971 20336889701 20336889745 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2034)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 679104618 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2035 : (∀ t : ℝ, 1000000 ≤ t → t < 679933803 → RtT 2 1 1 10 t) ∧ InvT 679933803
  679907176759445268 679909424642754123 ∧
    ((20337505984 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((679933803 : ℕ) : ℝ) ∧ Real.log
      ((679933803 : ℕ) : ℝ) ≤ ((20337506022 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2034
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2035 679514903 679487173315211026 679489420448821971 20336889701 20336889745 679933803
      679907176759445268 679909424642754123 20337505984 20337506022 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2035)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 679514903 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2036 : (∀ t : ℝ, 1000000 ≤ t → t < 680351678 → RtT 2 1 1 10 t) ∧ InvT 680351678
  680324325292956326 680326573918767438 ∧
    ((20338120375 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((680351678 : ℕ) : ℝ) ∧ Real.log
      ((680351678 : ℕ) : ℝ) ≤ ((20338120418 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2035
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2036 679933803 679907176759445268 679909424642754123 20337505984 20337506022 680351678
      680324325292956326 680326573918767438 20338120375 20338120418 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2036)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 679933803 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2037 : (∀ t : ℝ, 1000000 ≤ t → t < 680752746 → RtT 2 1 1 10 t) ∧ InvT 680752746
  680722022308830251 680724271615092235 ∧
    ((20338709705 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((680752746 : ℕ) : ℝ) ∧ Real.log
      ((680752746 : ℕ) : ℝ) ≤ ((20338709743 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2036
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2037 680351678 680324325292956326 680326573918767438 20338120375 20338120418 680752746
      680722022308830251 680724271615092235 20338709705 20338709743 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2037)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 680351678 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2038 : (∀ t : ℝ, 1000000 ≤ t → t < 681163568 → RtT 2 1 1 10 t) ∧ InvT 681163568
  681133886977507759 681136136927508066 ∧
    ((20339313002 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((681163568 : ℕ) : ℝ) ∧ Real.log
      ((681163568 : ℕ) : ℝ) ≤ ((20339313043 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2037
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2038 680752746 680722022308830251 680724271615092235 20338709705 20338709743 681163568
      681133886977507759 681136136927508066 20339313002 20339313043 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2038)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 680752746 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2039 : (∀ t : ℝ, 1000000 ≤ t → t < 681573670 → RtT 2 1 1 10 t) ∧ InvT 681573670
  681544360439547618 681546611029970639 ∧
    ((20339914882 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((681573670 : ℕ) : ℝ) ∧ Real.log
      ((681573670 : ℕ) : ℝ) ≤ ((20339914923 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2038
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2039 681163568 681133886977507759 681136136927508066 20339313002 20339313043 681573670
      681544360439547618 681546611029970639 20339914882 20339914923 (by norm_num) I0 L0 H0
      (resEqT_spec chunk2039)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 681163568 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
