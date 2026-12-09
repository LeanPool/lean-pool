/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0720
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0736
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0752
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0768
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0784
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0800
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0816
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0832
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage05

/-! Sieve estimates for checkpoints 720 through 839. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg720 : (∀ t : ℝ, 1000000 ≤ t → t < 149853200 → RtT 2 1 1 10 t) ∧ InvT 149853200
  149840935594992784 149842028842289495 ∧
    ((18825166580 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((149853200 : ℕ) : ℝ) ∧ Real.log
      ((149853200 : ℕ) : ℝ) ≤ ((18825166829 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg719
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs720 149447470 149435546832944292 149436638359640228 18822455395 18822455638 149853200
      149840935594992784 149842028842289495 18825166580 18825166829 (by norm_num) I0 L0 H0
      (resEqT_spec chunk720)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 149447470 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg721 : (∀ t : ℝ, 1000000 ≤ t → t < 150261634 → RtT 2 1 1 10 t) ∧ InvT 150261634
  150249187954916344 150250282941153725 ∧
    ((18827888433 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((150261634 : ℕ) : ℝ) ∧ Real.log
      ((150261634 : ℕ) : ℝ) ≤ ((18827888687 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg720
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs721 149853200 149840935594992784 149842028842289495 18825166580 18825166829 150261634
      150249187954916344 150250282941153725 18827888433 18827888687 (by norm_num) I0 L0 H0
      (resEqT_spec chunk721)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 149853200 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg722 : (∀ t : ℝ, 1000000 ≤ t → t < 150672331 → RtT 2 1 1 10 t) ∧ InvT 150672331
  150659081122291298 150660177810548137 ∧
    ((18830617920 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((150672331 : ℕ) : ℝ) ∧ Real.log
      ((150672331 : ℕ) : ℝ) ≤ ((18830618164 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg721
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs722 150261634 150249187954916344 150250282941153725 18827888433 18827888687 150672331
      150659081122291298 150660177810548137 18830617920 18830618164 (by norm_num) I0 L0 H0
      (resEqT_spec chunk722)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 150261634 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg723 : (∀ t : ℝ, 1000000 ≤ t → t < 151076119 → RtT 2 1 1 10 t) ∧ InvT 151076119
  151061217950033514 151062316149658580 ∧
    ((18833294252 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((151076119 : ℕ) : ℝ) ∧ Real.log
      ((151076119 : ℕ) : ℝ) ≤ ((18833294480 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg722
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs723 150672331 150659081122291298 150660177810548137 18830617920 18830618164 151076119
      151061217950033514 151062316149658580 18833294252 18833294480 (by norm_num) I0 L0 H0
      (resEqT_spec chunk723)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 150672331 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg724 : (∀ t : ℝ, 1000000 ≤ t → t < 151468812 → RtT 2 1 1 10 t) ∧ InvT 151468812
  151454370572687923 151455470132085842 ∧
    ((18835890197 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((151468812 : ℕ) : ℝ) ∧ Real.log
      ((151468812 : ℕ) : ℝ) ≤ ((18835890406 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg723
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs724 151076119 151061217950033514 151062316149658580 18833294252 18833294480 151468812
      151454370572687923 151455470132085842 18835890197 18835890406 (by norm_num) I0 L0 H0
      (resEqT_spec chunk724)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 151076119 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg725 : (∀ t : ℝ, 1000000 ≤ t → t < 151856115 → RtT 2 1 1 10 t) ∧ InvT 151856115
  151841417249138078 151842518123761604 ∧
    ((18838443918 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((151856115 : ℕ) : ℝ) ∧ Real.log
      ((151856115 : ℕ) : ℝ) ≤ ((18838444120 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg724
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs725 151468812 151454370572687923 151455470132085842 18835890197 18835890406 151856115
      151841417249138078 151842518123761604 18838443918 18838444120 (by norm_num) I0 L0 H0
      (resEqT_spec chunk725)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 151468812 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg726 : (∀ t : ℝ, 1000000 ≤ t → t < 152203054 → RtT 2 1 1 10 t) ∧ InvT 152203054
  152185898547678545 152187000473582603 ∧
    ((18840725986 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((152203054 : ℕ) : ℝ) ∧ Real.log
      ((152203054 : ℕ) : ℝ) ≤ ((18840726154 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg725
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs726 151856115 151841417249138078 151842518123761604 18838443918 18838444120 152203054
      152185898547678545 152187000473582603 18840725986 18840726154 (by norm_num) I0 L0 H0
      (resEqT_spec chunk726)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 151856115 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg727 : (∀ t : ℝ, 1000000 ≤ t → t < 152478126 → RtT 2 1 1 10 t) ∧ InvT 152478126
  152459516347884630 152460618933189877 ∧
    ((18842531648 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((152478126 : ℕ) : ℝ) ∧ Real.log
      ((152478126 : ℕ) : ℝ) ≤ ((18842531771 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg726
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs727 152203054 152185898547678545 152187000473582603 18840725986 18840726154 152478126
      152459516347884630 152460618933189877 18842531648 18842531771 (by norm_num) I0 L0 H0
      (resEqT_spec chunk727)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 152203054 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg728 : (∀ t : ℝ, 1000000 ≤ t → t < 152753958 → RtT 2 1 1 10 t) ∧ InvT 152753958
  152737494386638556 152738597648572457 ∧
    ((18844339003 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((152753958 : ℕ) : ℝ) ∧ Real.log
      ((152753958 : ℕ) : ℝ) ≤ ((18844339128 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg727
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs728 152478126 152459516347884630 152460618933189877 18842531648 18842531771 152753958
      152737494386638556 152738597648572457 18844339003 18844339128 (by norm_num) I0 L0 H0
      (resEqT_spec chunk728)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 152478126 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg729 : (∀ t : ℝ, 1000000 ≤ t → t < 153071791 → RtT 2 1 1 10 t) ∧ InvT 153071791
  153055415521213522 153056519664119798 ∧
    ((18846417515 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((153071791 : ℕ) : ℝ) ∧ Real.log
      ((153071791 : ℕ) : ℝ) ≤ ((18846417668 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg728
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs729 152753958 152737494386638556 152738597648572457 18844339003 18844339128 153071791
      153055415521213522 153056519664119798 18846417515 18846417668 (by norm_num) I0 L0 H0
      (resEqT_spec chunk729)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 152753958 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg730 : (∀ t : ℝ, 1000000 ≤ t → t < 153410356 → RtT 2 1 1 10 t) ∧ InvT 153410356
  153393954210694393 153395059350142621 ∧
    ((18848626870 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((153410356 : ℕ) : ℝ) ∧ Real.log
      ((153410356 : ℕ) : ℝ) ≤ ((18848627035 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg729
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs730 153071791 153055415521213522 153056519664119798 18846417515 18846417668 153410356
      153393954210694393 153395059350142621 18848626870 18848627035 (by norm_num) I0 L0 H0
      (resEqT_spec chunk730)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 153071791 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg731 : (∀ t : ℝ, 1000000 ≤ t → t < 153741797 → RtT 2 1 1 10 t) ∧ InvT 153741797
  153725991356102760 153727097448032241 ∧
    ((18850785030 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((153741797 : ℕ) : ℝ) ∧ Real.log
      ((153741797 : ℕ) : ℝ) ≤ ((18850785187 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg730
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs731 153410356 153393954210694393 153395059350142621 18848626870 18848627035 153741797
      153725991356102760 153727097448032241 18850785030 18850785187 (by norm_num) I0 L0 H0
      (resEqT_spec chunk731)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 153410356 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg732 : (∀ t : ℝ, 1000000 ≤ t → t < 154115321 → RtT 2 1 1 10 t) ∧ InvT 154115321
  154099429946187382 154100537245597854 ∧
    ((18853211623 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((154115321 : ℕ) : ℝ) ∧ Real.log
      ((154115321 : ℕ) : ℝ) ≤ ((18853211814 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg731
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs732 153741797 153725991356102760 153727097448032241 18850785030 18850785187 154115321
      154099429946187382 154100537245597854 18853211623 18853211814 (by norm_num) I0 L0 H0
      (resEqT_spec chunk732)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 153741797 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg733 : (∀ t : ℝ, 1000000 ≤ t → t < 154448879 → RtT 2 1 1 10 t) ∧ InvT 154448879
  154432302043307572 154433410299109175 ∧
    ((18855373639 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((154448879 : ℕ) : ℝ) ∧ Real.log
      ((154448879 : ℕ) : ℝ) ≤ ((18855373798 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg732
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs733 154115321 154099429946187382 154100537245597854 18853211623 18853211814 154448879
      154432302043307572 154433410299109175 18855373639 18855373798 (by norm_num) I0 L0 H0
      (resEqT_spec chunk733)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 154115321 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg734 : (∀ t : ℝ, 1000000 ≤ t → t < 154815667 → RtT 2 1 1 10 t) ∧ InvT 154815667
  154799344309350982 154800453724232275 ∧
    ((18857745633 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((154815667 : ℕ) : ℝ) ∧ Real.log
      ((154815667 : ℕ) : ℝ) ≤ ((18857745816 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg733
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs734 154448879 154432302043307572 154433410299109175 18855373639 18855373798 154815667
      154799344309350982 154800453724232275 18857745633 18857745816 (by norm_num) I0 L0 H0
      (resEqT_spec chunk734)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 154448879 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg735 : (∀ t : ℝ, 1000000 ≤ t → t < 155167789 → RtT 2 1 1 10 t) ∧ InvT 155167789
  155151910575459971 155153021054405458 ∧
    ((18860017514 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((155167789 : ℕ) : ℝ) ∧ Real.log
      ((155167789 : ℕ) : ℝ) ≤ ((18860017687 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg734
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs735 154815667 154799344309350982 154800453724232275 18857745633 18857745816 155167789
      155151910575459971 155153021054405458 18860017514 18860017687 (by norm_num) I0 L0 H0
      (resEqT_spec chunk735)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 154815667 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg736 : (∀ t : ℝ, 1000000 ≤ t → t < 155504145 → RtT 2 1 1 10 t) ∧ InvT 155504145
  155487128441072682 155488239886033578 ∧
    ((18862182865 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((155504145 : ℕ) : ℝ) ∧ Real.log
      ((155504145 : ℕ) : ℝ) ≤ ((18862183023 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg735
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs736 155167789 155151910575459971 155153021054405458 18860017514 18860017687 155504145
      155487128441072682 155488239886033578 18862182865 18862183023 (by norm_num) I0 L0 H0
      (resEqT_spec chunk736)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 155167789 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg737 : (∀ t : ℝ, 1000000 ≤ t → t < 155863557 → RtT 2 1 1 10 t) ∧ InvT 155863557
  155848058946099293 155849171501687188 ∧
    ((18864491460 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((155863557 : ℕ) : ℝ) ∧ Real.log
      ((155863557 : ℕ) : ℝ) ≤ ((18864491639 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg736
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs737 155504145 155487128441072682 155488239886033578 18862182865 18862183023 155863557
      155848058946099293 155849171501687188 18864491460 18864491639 (by norm_num) I0 L0 H0
      (resEqT_spec chunk737)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 155504145 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg738 : (∀ t : ℝ, 1000000 ≤ t → t < 156268258 → RtT 2 1 1 10 t) ∧ InvT 156268258
  156253201000084916 156254314951707795 ∧
    ((18867084585 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((156268258 : ℕ) : ℝ) ∧ Real.log
      ((156268258 : ℕ) : ℝ) ≤ ((18867084791 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg737
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs738 155863557 155848058946099293 155849171501687188 18864491460 18864491639 156268258
      156253201000084916 156254314951707795 18867084585 18867084791 (by norm_num) I0 L0 H0
      (resEqT_spec chunk738)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 155863557 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg739 : (∀ t : ℝ, 1000000 ≤ t → t < 156669411 → RtT 2 1 1 10 t) ∧ InvT 156669411
  156654473768717613 156655589159101513 ∧
    ((18869648378 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((156669411 : ℕ) : ℝ) ∧ Real.log
      ((156669411 : ℕ) : ℝ) ≤ ((18869648586 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg738
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs739 156268258 156253201000084916 156254314951707795 18867084585 18867084791 156669411
      156654473768717613 156655589159101513 18869648378 18869648586 (by norm_num) I0 L0 H0
      (resEqT_spec chunk739)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 156268258 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg740 : (∀ t : ℝ, 1000000 ≤ t → t < 157073902 → RtT 2 1 1 10 t) ∧ InvT 157073902
  157059273482193619 157060390331413468 ∧
    ((18872226859 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((157073902 : ℕ) : ℝ) ∧ Real.log
      ((157073902 : ℕ) : ℝ) ≤ ((18872227071 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg739
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs740 156669411 156654473768717613 156655589159101513 18869648378 18869648586 157073902
      157059273482193619 157060390331413468 18872226859 18872227071 (by norm_num) I0 L0 H0
      (resEqT_spec chunk740)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 156669411 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg741 : (∀ t : ℝ, 1000000 ≤ t → t < 157483733 → RtT 2 1 1 10 t) ∧ InvT 157483733
  157469319135478186 157470437403489648 ∧
    ((18874832623 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((157483733 : ℕ) : ℝ) ∧ Real.log
      ((157483733 : ℕ) : ℝ) ≤ ((18874832834 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg740
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs741 157073902 157059273482193619 157060390331413468 18872226859 18872227071 157483733
      157469319135478186 157470437403489648 18874832623 18874832834 (by norm_num) I0 L0 H0
      (resEqT_spec chunk741)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 157073902 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg742 : (∀ t : ℝ, 1000000 ≤ t → t < 157891526 → RtT 2 1 1 10 t) ∧ InvT 157891526
  157876382064444298 157877501766711604 ∧
    ((18877418707 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((157891526 : ℕ) : ℝ) ∧ Real.log
      ((157891526 : ℕ) : ℝ) ≤ ((18877418916 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg741
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs742 157483733 157469319135478186 157470437403489648 18874832623 18874832834 157891526
      157876382064444298 157877501766711604 18877418707 18877418916 (by norm_num) I0 L0 H0
      (resEqT_spec chunk742)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 157483733 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg743 : (∀ t : ℝ, 1000000 ≤ t → t < 158297920 → RtT 2 1 1 10 t) ∧ InvT 158297920
  158282462260852650 158283583351154915 ∧
    ((18879989287 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((158297920 : ℕ) : ℝ) ∧ Real.log
      ((158297920 : ℕ) : ℝ) ≤ ((18879989490 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg742
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs743 157891526 157876382064444298 157877501766711604 18877418707 18877418916 158297920
      158282462260852650 158283583351154915 18879989287 18879989490 (by norm_num) I0 L0 H0
      (resEqT_spec chunk743)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 157891526 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg744 : (∀ t : ℝ, 1000000 ≤ t → t < 158667830 → RtT 2 1 1 10 t) ∧ InvT 158667830
  158650191016299456 158651313253588931 ∧
    ((18882323367 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((158667830 : ℕ) : ℝ) ∧ Real.log
      ((158667830 : ℕ) : ℝ) ≤ ((18882323545 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg743
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs744 158297920 158282462260852650 158283583351154915 18879989287 18879989490 158667830
      158650191016299456 158651313253588931 18882323367 18882323545 (by norm_num) I0 L0 H0
      (resEqT_spec chunk744)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 158297920 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg745 : (∀ t : ℝ, 1000000 ≤ t → t < 158946982 → RtT 2 1 1 10 t) ∧ InvT 158946982
  158929284475527293 158930407364297412 ∧
    ((18884081196 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((158946982 : ℕ) : ℝ) ∧ Real.log
      ((158946982 : ℕ) : ℝ) ≤ ((18884081314 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg744
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs745 158667830 158650191016299456 158651313253588931 18882323367 18882323545 158946982
      158929284475527293 158930407364297412 18884081196 18884081314 (by norm_num) I0 L0 H0
      (resEqT_spec chunk745)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 158667830 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg746 : (∀ t : ℝ, 1000000 ≤ t → t < 159274154 → RtT 2 1 1 10 t) ∧ InvT 159274154
  159256940633358238 159258064417879631 ∧
    ((18886137442 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((159274154 : ℕ) : ℝ) ∧ Real.log
      ((159274154 : ℕ) : ℝ) ≤ ((18886137588 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg745
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs746 158946982 158929284475527293 158930407364297412 18884081196 18884081314 159274154
      159256940633358238 159258064417879631 18886137442 18886137588 (by norm_num) I0 L0 H0
      (resEqT_spec chunk746)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 158946982 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg747 : (∀ t : ℝ, 1000000 ≤ t → t < 159603193 → RtT 2 1 1 10 t) ∧ InvT 159603193
  159585935768415495 159587060453845407 ∧
    ((18888201175 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((159603193 : ℕ) : ℝ) ∧ Real.log
      ((159603193 : ℕ) : ℝ) ≤ ((18888201322 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg746
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs747 159274154 159256940633358238 159258064417879631 18886137442 18886137588 159603193
      159585935768415495 159587060453845407 18888201175 18888201322 (by norm_num) I0 L0 H0
      (resEqT_spec chunk747)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 159274154 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg748 : (∀ t : ℝ, 1000000 ≤ t → t < 159913716 → RtT 2 1 1 10 t) ∧ InvT 159913716
  159897040093041523 159898165590594903 ∧
    ((18890144881 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((159913716 : ℕ) : ℝ) ∧ Real.log
      ((159913716 : ℕ) : ℝ) ≤ ((18890145021 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg747
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs748 159603193 159585935768415495 159587060453845407 18888201175 18888201322 159913716
      159897040093041523 159898165590594903 18890144881 18890145021 (by norm_num) I0 L0 H0
      (resEqT_spec chunk748)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 159603193 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg749 : (∀ t : ℝ, 1000000 ≤ t → t < 160285128 → RtT 2 1 1 10 t) ∧ InvT 160285128
  160269557153316333 160270683797618249 ∧
    ((18892464752 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((160285128 : ℕ) : ℝ) ∧ Real.log
      ((160285128 : ℕ) : ℝ) ≤ ((18892464926 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg748
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs749 159913716 159897040093041523 159898165590594903 18890144881 18890145021 160285128
      160269557153316333 160270683797618249 18892464752 18892464926 (by norm_num) I0 L0 H0
      (resEqT_spec chunk749)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 159913716 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg750 : (∀ t : ℝ, 1000000 ≤ t → t < 160669926 → RtT 2 1 1 10 t) ∧ InvT 160669926
  160654420499109982 160655548369563401 ∧
    ((18894862578 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((160669926 : ℕ) : ℝ) ∧ Real.log
      ((160669926 : ℕ) : ℝ) ≤ ((18894862764 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg749
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs750 160285128 160269557153316333 160270683797618249 18892464752 18892464926 160669926
      160654420499109982 160655548369563401 18894862578 18894862764 (by norm_num) I0 L0 H0
      (resEqT_spec chunk750)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 160285128 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg751 : (∀ t : ℝ, 1000000 ≤ t → t < 161073237 → RtT 2 1 1 10 t) ∧ InvT 161073237
  161059476895059864 161060606225777564 ∧
    ((18897369604 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((161073237 : ℕ) : ℝ) ∧ Real.log
      ((161073237 : ℕ) : ℝ) ≤ ((18897369812 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg750
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs751 160669926 160654420499109982 160655548369563401 18894862578 18894862764 161073237
      161059476895059864 161060606225777564 18897369604 18897369812 (by norm_num) I0 L0 H0
      (resEqT_spec chunk751)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 160669926 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg752 : (∀ t : ℝ, 1000000 ≤ t → t < 161480778 → RtT 2 1 1 10 t) ∧ InvT 161480778
  161464039139766393 161465169911138326 ∧
    ((18899896569 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((161480778 : ℕ) : ℝ) ∧ Real.log
      ((161480778 : ℕ) : ℝ) ≤ ((18899896775 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg751
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs752 161073237 161059476895059864 161060606225777564 18897369604 18897369812 161480778
      161464039139766393 161465169911138326 18899896569 18899896775 (by norm_num) I0 L0 H0
      (resEqT_spec chunk752)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 161073237 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg753 : (∀ t : ℝ, 1000000 ≤ t → t < 161839905 → RtT 2 1 1 10 t) ∧ InvT 161839905
  161823233331485550 161824365161081119 ∧
    ((18902118084 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((161839905 : ℕ) : ℝ) ∧ Real.log
      ((161839905 : ℕ) : ℝ) ≤ ((18902118247 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg752
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs753 161480778 161464039139766393 161465169911138326 18899896569 18899896775 161839905
      161823233331485550 161824365161081119 18902118084 18902118247 (by norm_num) I0 L0 H0
      (resEqT_spec chunk753)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 161480778 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg754 : (∀ t : ℝ, 1000000 ≤ t → t < 162157690 → RtT 2 1 1 10 t) ∧ InvT 162157690
  162139822050980994 162140954704772920 ∧
    ((18904079744 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((162157690 : ℕ) : ℝ) ∧ Real.log
      ((162157690 : ℕ) : ℝ) ≤ ((18904079881 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg753
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs754 161839905 161823233331485550 161824365161081119 18902118084 18902118247 162157690
      162139822050980994 162140954704772920 18904079744 18904079881 (by norm_num) I0 L0 H0
      (resEqT_spec chunk754)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 161839905 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg755 : (∀ t : ℝ, 1000000 ≤ t → t < 162479743 → RtT 2 1 1 10 t) ∧ InvT 162479743
  162462909312040616 162464042817658893 ∧
    ((18906063824 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((162479743 : ℕ) : ℝ) ∧ Real.log
      ((162479743 : ℕ) : ℝ) ≤ ((18906063963 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg754
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs755 162157690 162139822050980994 162140954704772920 18904079744 18904079881 162479743
      162462909312040616 162464042817658893 18906063824 18906063963 (by norm_num) I0 L0 H0
      (resEqT_spec chunk755)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 162157690 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg756 : (∀ t : ℝ, 1000000 ≤ t → t < 162798369 → RtT 2 1 1 10 t) ∧ InvT 162798369
  162780528348055524 162781662678904858 ∧
    ((18908022925 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((162798369 : ℕ) : ℝ) ∧ Real.log
      ((162798369 : ℕ) : ℝ) ≤ ((18908023061 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg755
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs756 162479743 162462909312040616 162464042817658893 18906063824 18906063963 162798369
      162780528348055524 162781662678904858 18908022925 18908023061 (by norm_num) I0 L0 H0
      (resEqT_spec chunk756)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 162479743 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg757 : (∀ t : ℝ, 1000000 ≤ t → t < 163124234 → RtT 2 1 1 10 t) ∧ InvT 163124234
  163106651800971347 163107786996719227 ∧
    ((18910022567 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((163124234 : ℕ) : ℝ) ∧ Real.log
      ((163124234 : ℕ) : ℝ) ≤ ((18910022713 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg756
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs757 162798369 162780528348055524 162781662678904858 18908022925 18908023061 163124234
      163106651800971347 163107786996719227 18910022567 18910022713 (by norm_num) I0 L0 H0
      (resEqT_spec chunk757)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 162798369 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg758 : (∀ t : ℝ, 1000000 ≤ t → t < 163471523 → RtT 2 1 1 10 t) ∧ InvT 163471523
  163455882352204255 163457018541568729 ∧
    ((18912149284 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((163471523 : ℕ) : ℝ) ∧ Real.log
      ((163471523 : ℕ) : ℝ) ≤ ((18912149441 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg757
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs758 163124234 163106651800971347 163107786996719227 18910022567 18910022713 163471523
      163455882352204255 163457018541568729 18912149284 18912149441 (by norm_num) I0 L0 H0
      (resEqT_spec chunk758)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 163124234 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg759 : (∀ t : ℝ, 1000000 ≤ t → t < 163873330 → RtT 2 1 1 10 t) ∧ InvT 163873330
  163859966025631823 163861103599937427 ∧
    ((18914604208 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((163873330 : ℕ) : ℝ) ∧ Real.log
      ((163873330 : ℕ) : ℝ) ≤ ((18914604408 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg758
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs759 163471523 163455882352204255 163457018541568729 18912149284 18912149441 163873330
      163859966025631823 163861103599937427 18914604208 18914604408 (by norm_num) I0 L0 H0
      (resEqT_spec chunk759)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 163471523 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg760 : (∀ t : ℝ, 1000000 ≤ t → t < 164279444 → RtT 2 1 1 10 t) ∧ InvT 164279444
  164263875247377145 164265014300065767 ∧
    ((18917079359 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((164279444 : ℕ) : ℝ) ∧ Real.log
      ((164279444 : ℕ) : ℝ) ≤ ((18917079562 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg759
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs760 163873330 163859966025631823 163861103599937427 18914604208 18914604408 164279444
      164263875247377145 164265014300065767 18917079359 18917079562 (by norm_num) I0 L0 H0
      (resEqT_spec chunk760)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 163873330 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg761 : (∀ t : ℝ, 1000000 ≤ t → t < 164688337 → RtT 2 1 1 10 t) ∧ InvT 164688337
  164673853544239103 164674993982607001 ∧
    ((18919565280 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((164688337 : ℕ) : ℝ) ∧ Real.log
      ((164688337 : ℕ) : ℝ) ≤ ((18919565476 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg760
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs761 164279444 164263875247377145 164265014300065767 18917079359 18917079562 164688337
      164673853544239103 164674993982607001 18919565280 18919565476 (by norm_num) I0 L0 H0
      (resEqT_spec chunk761)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 164279444 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg762 : (∀ t : ℝ, 1000000 ≤ t → t < 165096072 → RtT 2 1 1 10 t) ∧ InvT 165096072
  165079893314658429 165081035084545529 ∧
    ((18922038020 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((165096072 : ℕ) : ℝ) ∧ Real.log
      ((165096072 : ℕ) : ℝ) ≤ ((18922038215 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg761
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs762 164688337 164673853544239103 164674993982607001 18919565280 18919565476 165096072
      165079893314658429 165081035084545529 18922038020 18922038215 (by norm_num) I0 L0 H0
      (resEqT_spec chunk762)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 164688337 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg763 : (∀ t : ℝ, 1000000 ≤ t → t < 165458231 → RtT 2 1 1 10 t) ∧ InvT 165458231
  165440870480932610 165442013300841641 ∧
    ((18924229258 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((165458231 : ℕ) : ℝ) ∧ Real.log
      ((165458231 : ℕ) : ℝ) ≤ ((18924229419 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg762
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs763 165096072 165079893314658429 165081035084545529 18922038020 18922038215 165458231
      165440870480932610 165442013300841641 18924229258 18924229419 (by norm_num) I0 L0 H0
      (resEqT_spec chunk763)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 165096072 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg764 : (∀ t : ℝ, 1000000 ≤ t → t < 165767983 → RtT 2 1 1 10 t) ∧ InvT 165767983
  165749596310268054 165750739903914736 ∧
    ((18926099611 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((165767983 : ℕ) : ℝ) ∧ Real.log
      ((165767983 : ℕ) : ℝ) ≤ ((18926099740 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg763
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs764 165458231 165440870480932610 165442013300841641 18924229258 18924229419 165767983
      165749596310268054 165750739903914736 18926099611 18926099740 (by norm_num) I0 L0 H0
      (resEqT_spec chunk764)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 165458231 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg765 : (∀ t : ℝ, 1000000 ≤ t → t < 166056736 → RtT 2 1 1 10 t) ∧ InvT 166056736
  166038724401258582 166039868662265963 ∧
    ((18927840013 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((166056736 : ℕ) : ℝ) ∧ Real.log
      ((166056736 : ℕ) : ℝ) ≤ ((18927840134 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg764
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs765 165767983 165749596310268054 165750739903914736 18926099611 18926099740 166056736
      166038724401258582 166039868662265963 18927840013 18927840134 (by norm_num) I0 L0 H0
      (resEqT_spec chunk765)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 165767983 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg766 : (∀ t : ℝ, 1000000 ≤ t → t < 166343886 → RtT 2 1 1 10 t) ∧ InvT 166343886
  166326137574414853 166327282497704138 ∧
    ((18929567747 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((166343886 : ℕ) : ℝ) ∧ Real.log
      ((166343886 : ℕ) : ℝ) ≤ ((18929567863 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg765
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs766 166056736 166038724401258582 166039868662265963 18927840013 18927840134 166343886
      166326137574414853 166327282497704138 18929567747 18929567863 (by norm_num) I0 L0 H0
      (resEqT_spec chunk766)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 166056736 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg767 : (∀ t : ℝ, 1000000 ≤ t → t < 166694072 → RtT 2 1 1 10 t) ∧ InvT 166694072
  166677735474415424 166678881381446010 ∧
    ((18931670708 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((166694072 : ℕ) : ℝ) ∧ Real.log
      ((166694072 : ℕ) : ℝ) ≤ ((18931670863 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg766
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs767 166343886 166326137574414853 166327282497704138 18929567747 18929567863 166694072
      166677735474415424 166678881381446010 18931670708 18931670863 (by norm_num) I0 L0 H0
      (resEqT_spec chunk767)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 166343886 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg768 : (∀ t : ℝ, 1000000 ≤ t → t < 167045280 → RtT 2 1 1 10 t) ∧ InvT 167045280
  167028501607124172 167029648492184520 ∧
    ((18933775394 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((167045280 : ℕ) : ℝ) ∧ Real.log
      ((167045280 : ℕ) : ℝ) ≤ ((18933775547 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg767
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs768 166694072 166677735474415424 166678881381446010 18931670708 18931670863 167045280
      167028501607124172 167029648492184520 18933775394 18933775547 (by norm_num) I0 L0 H0
      (resEqT_spec chunk768)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 166694072 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg769 : (∀ t : ℝ, 1000000 ≤ t → t < 167420238 → RtT 2 1 1 10 t) ∧ InvT 167420238
  167403961114773080 167405109114054737 ∧
    ((18936017519 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((167420238 : ℕ) : ℝ) ∧ Real.log
      ((167420238 : ℕ) : ℝ) ≤ ((18936017687 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg768
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs769 167045280 167028501607124172 167029648492184520 18933775394 18933775547 167420238
      167403961114773080 167405109114054737 18936017519 18936017687 (by norm_num) I0 L0 H0
      (resEqT_spec chunk769)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 167045280 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg770 : (∀ t : ℝ, 1000000 ≤ t → t < 167810239 → RtT 2 1 1 10 t) ∧ InvT 167810239
  167793801304459248 167794950503647730 ∧
    ((18938344281 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((167810239 : ℕ) : ℝ) ∧ Real.log
      ((167810239 : ℕ) : ℝ) ≤ ((18938344457 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg769
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs770 167420238 167403961114773080 167405109114054737 18936017519 18936017687 167810239
      167793801304459248 167794950503647730 18938344281 18938344457 (by norm_num) I0 L0 H0
      (resEqT_spec chunk770)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 167420238 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg771 : (∀ t : ℝ, 1000000 ≤ t → t < 168210517 → RtT 2 1 1 10 t) ∧ InvT 168210517
  168195451428124820 168196601894387621 ∧
    ((18940726737 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((168210517 : ℕ) : ℝ) ∧ Real.log
      ((168210517 : ℕ) : ℝ) ≤ ((18940726922 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg770
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs771 167810239 167793801304459248 167794950503647730 18938344281 18938344457 168210517
      168195451428124820 168196601894387621 18940726737 18940726922 (by norm_num) I0 L0 H0
      (resEqT_spec chunk771)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 167810239 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg772 : (∀ t : ℝ, 1000000 ≤ t → t < 168603874 → RtT 2 1 1 10 t) ∧ InvT 168603874
  168587245016097050 168588396693354535 ∧
    ((18943062496 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((168603874 : ℕ) : ℝ) ∧ Real.log
      ((168603874 : ℕ) : ℝ) ≤ ((18943062671 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg771
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs772 168210517 168195451428124820 168196601894387621 18940726737 18940726922 168603874
      168587245016097050 168588396693354535 18943062496 18943062671 (by norm_num) I0 L0 H0
      (resEqT_spec chunk772)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 168210517 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg773 : (∀ t : ℝ, 1000000 ≤ t → t < 169005521 → RtT 2 1 1 10 t) ∧ InvT 169005521
  168989790727453195 168990943704043662 ∧
    ((18945441847 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((169005521 : ℕ) : ℝ) ∧ Real.log
      ((169005521 : ℕ) : ℝ) ≤ ((18945442032 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg772
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs773 168603874 168587245016097050 168588396693354535 18943062496 18943062671 169005521
      168989790727453195 168990943704043662 18945441847 18945442032 (by norm_num) I0 L0 H0
      (resEqT_spec chunk773)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 168603874 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg774 : (∀ t : ℝ, 1000000 ≤ t → t < 169417754 → RtT 2 1 1 10 t) ∧ InvT 169417754
  169404286181066296 169405440565710686 ∧
    ((18947878044 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((169417754 : ℕ) : ℝ) ∧ Real.log
      ((169417754 : ℕ) : ℝ) ≤ ((18947878237 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg773
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs774 169005521 168989790727453195 168990943704043662 18945441847 18945442032 169417754
      169404286181066296 169405440565710686 18947878044 18947878237 (by norm_num) I0 L0 H0
      (resEqT_spec chunk774)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 169005521 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg775 : (∀ t : ℝ, 1000000 ≤ t → t < 169821417 → RtT 2 1 1 10 t) ∧ InvT 169821417
  169807142508262753 169808298477235417 ∧
    ((18950257850 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((169821417 : ℕ) : ℝ) ∧ Real.log
      ((169821417 : ℕ) : ℝ) ≤ ((18950258061 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg774
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs775 169417754 169404286181066296 169405440565710686 18947878044 18947878237 169821417
      169807142508262753 169808298477235417 18950257850 18950258061 (by norm_num) I0 L0 H0
      (resEqT_spec chunk775)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 169417754 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg776 : (∀ t : ℝ, 1000000 ≤ t → t < 170227960 → RtT 2 1 1 10 t) ∧ InvT 170227960
  170215735103670808 170216892638916284 ∧
    ((18952648937 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((170227960 : ℕ) : ℝ) ∧ Real.log
      ((170227960 : ℕ) : ℝ) ≤ ((18952649143 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg775
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs776 169821417 169807142508262753 169808298477235417 18950257850 18950258061 170227960
      170215735103670808 170216892638916284 18952648937 18952649143 (by norm_num) I0 L0 H0
      (resEqT_spec chunk776)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 169821417 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg777 : (∀ t : ℝ, 1000000 ≤ t → t < 170637102 → RtT 2 1 1 10 t) ∧ InvT 170637102
  170623734862685332 170624894015350295 ∧
    ((18955049544 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((170637102 : ℕ) : ℝ) ∧ Real.log
      ((170637102 : ℕ) : ℝ) ≤ ((18955049754 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg776
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs777 170227960 170215735103670808 170216892638916284 18952648937 18952649143 170637102
      170623734862685332 170624894015350295 18955049544 18955049754 (by norm_num) I0 L0 H0
      (resEqT_spec chunk777)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 170227960 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg778 : (∀ t : ℝ, 1000000 ≤ t → t < 171046321 → RtT 2 1 1 10 t) ∧ InvT 171046321
  171032942711539637 171034103388626103 ∧
    ((18957444862 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((171046321 : ℕ) : ℝ) ∧ Real.log
      ((171046321 : ℕ) : ℝ) ≤ ((18957445060 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg777
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs778 170637102 170623734862685332 170624894015350295 18955049544 18955049754 171046321
      171032942711539637 171034103388626103 18957444862 18957445060 (by norm_num) I0 L0 H0
      (resEqT_spec chunk778)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 170637102 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg779 : (∀ t : ℝ, 1000000 ≤ t → t < 171457440 → RtT 2 1 1 10 t) ∧ InvT 171457440
  171445766401983674 171446928621697271 ∧
    ((18959845530 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((171457440 : ℕ) : ℝ) ∧ Real.log
      ((171457440 : ℕ) : ℝ) ≤ ((18959845734 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg778
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs779 171046321 171032942711539637 171034103388626103 18957444862 18957445060 171457440
      171445766401983674 171446928621697271 18959845530 18959845734 (by norm_num) I0 L0 H0
      (resEqT_spec chunk779)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 171046321 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg780 : (∀ t : ℝ, 1000000 ≤ t → t < 171861712 → RtT 2 1 1 10 t) ∧ InvT 171861712
  171850678373728064 171851842078694424 ∧
    ((18962200616 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((171861712 : ℕ) : ℝ) ∧ Real.log
      ((171861712 : ℕ) : ℝ) ≤ ((18962200809 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg779
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs780 171457440 171445766401983674 171446928621697271 18959845530 18959845734 171861712
      171850678373728064 171851842078694424 18962200616 18962200809 (by norm_num) I0 L0 H0
      (resEqT_spec chunk780)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 171457440 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg781 : (∀ t : ℝ, 1000000 ≤ t → t < 172264708 → RtT 2 1 1 10 t) ∧ InvT 172264708
  172253801100093964 172254966272514035 ∧
    ((18964542753 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((172264708 : ℕ) : ℝ) ∧ Real.log
      ((172264708 : ℕ) : ℝ) ≤ ((18964542949 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg780
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs781 171861712 171850678373728064 171851842078694424 18962200616 18962200809 172264708
      172253801100093964 172254966272514035 18964542753 18964542949 (by norm_num) I0 L0 H0
      (resEqT_spec chunk781)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 171861712 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg782 : (∀ t : ℝ, 1000000 ≤ t → t < 172669770 → RtT 2 1 1 10 t) ∧ InvT 172669770
  172658490907602346 172659657514404533 ∧
    ((18966891390 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((172669770 : ℕ) : ℝ) ∧ Real.log
      ((172669770 : ℕ) : ℝ) ≤ ((18966891576 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg781
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs782 172264708 172253801100093964 172254966272514035 18964542753 18964542949 172669770
      172658490907602346 172659657514404533 18966891390 18966891576 (by norm_num) I0 L0 H0
      (resEqT_spec chunk782)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 172264708 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg783 : (∀ t : ℝ, 1000000 ≤ t → t < 173073546 → RtT 2 1 1 10 t) ∧ InvT 173073546
  173061808081304122 173062976196499113 ∧
    ((18969227082 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((173073546 : ℕ) : ℝ) ∧ Real.log
      ((173073546 : ℕ) : ℝ) ≤ ((18969227282 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg782
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs783 172669770 172658490907602346 172659657514404533 18966891390 18966891576 173073546
      173061808081304122 173062976196499113 18969227082 18969227282 (by norm_num) I0 L0 H0
      (resEqT_spec chunk783)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 172669770 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg784 : (∀ t : ℝ, 1000000 ≤ t → t < 173480022 → RtT 2 1 1 10 t) ∧ InvT 173480022
  173468665555894858 173469835155054805 ∧
    ((18971572905 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((173480022 : ℕ) : ℝ) ∧ Real.log
      ((173480022 : ℕ) : ℝ) ≤ ((18971573100 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg783
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs784 173073546 173061808081304122 173062976196499113 18969227082 18969227282 173480022
      173468665555894858 173469835155054805 18971572905 18971573100 (by norm_num) I0 L0 H0
      (resEqT_spec chunk784)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 173073546 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg785 : (∀ t : ℝ, 1000000 ≤ t → t < 173886006 → RtT 2 1 1 10 t) ∧ InvT 173886006
  173874776352419624 173875947272191649 ∧
    ((18973910412 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((173886006 : ℕ) : ℝ) ∧ Real.log
      ((173886006 : ℕ) : ℝ) ≤ ((18973910596 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg784
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs785 173480022 173468665555894858 173469835155054805 18971572905 18971573100 173886006
      173874776352419624 173875947272191649 18973910412 18973910596 (by norm_num) I0 L0 H0
      (resEqT_spec chunk785)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 173480022 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg786 : (∀ t : ℝ, 1000000 ≤ t → t < 174292602 → RtT 2 1 1 10 t) ∧ InvT 174292602
  174282379357324500 174283551636624842 ∧
    ((18976245973 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((174292602 : ℕ) : ℝ) ∧ Real.log
      ((174292602 : ℕ) : ℝ) ≤ ((18976246159 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg785
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs786 173886006 173874776352419624 173875947272191649 18973910412 18973910596 174292602
      174282379357324500 174283551636624842 18976245973 18976246159 (by norm_num) I0 L0 H0
      (resEqT_spec chunk786)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 173886006 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg787 : (∀ t : ℝ, 1000000 ≤ t → t < 174702991 → RtT 2 1 1 10 t) ∧ InvT 174702991
  174689197591330644 174690371319101796 ∧
    ((18978597798 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((174702991 : ℕ) : ℝ) ∧ Real.log
      ((174702991 : ℕ) : ℝ) ≤ ((18978597996 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg786
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs787 174292602 174282379357324500 174283551636624842 18976245973 18976246159 174702991
      174689197591330644 174690371319101796 18978597798 18978597996 (by norm_num) I0 L0 H0
      (resEqT_spec chunk787)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 174292602 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg788 : (∀ t : ℝ, 1000000 ≤ t → t < 175107023 → RtT 2 1 1 10 t) ∧ InvT 175107023
  175093921002293033 175095096321387659 ∧
    ((18980907804 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((175107023 : ℕ) : ℝ) ∧ Real.log
      ((175107023 : ℕ) : ℝ) ≤ ((18980908004 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg787
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs788 174702991 174689197591330644 174690371319101796 18978597798 18978597996 175107023
      175093921002293033 175095096321387659 18980907804 18980908004 (by norm_num) I0 L0 H0
      (resEqT_spec chunk788)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 174702991 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg789 : (∀ t : ℝ, 1000000 ≤ t → t < 175508788 → RtT 2 1 1 10 t) ∧ InvT 175508788
  175498162103494184 175499338871768137 ∧
    ((18983199581 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((175508788 : ℕ) : ℝ) ∧ Real.log
      ((175508788 : ℕ) : ℝ) ≤ ((18983199766 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg788
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs789 175107023 175093921002293033 175095096321387659 18980907804 18980908004 175508788
      175498162103494184 175499338871768137 18983199581 18983199766 (by norm_num) I0 L0 H0
      (resEqT_spec chunk789)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 175107023 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg790 : (∀ t : ℝ, 1000000 ≤ t → t < 175913248 → RtT 2 1 1 10 t) ∧ InvT 175913248
  175902509146600823 175903687243682380 ∧
    ((18985501433 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((175913248 : ℕ) : ℝ) ∧ Real.log
      ((175913248 : ℕ) : ℝ) ≤ ((18985501614 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg789
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs790 175508788 175498162103494184 175499338871768137 18983199581 18983199766 175913248
      175902509146600823 175903687243682380 18985501433 18985501614 (by norm_num) I0 L0 H0
      (resEqT_spec chunk790)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 175508788 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg791 : (∀ t : ℝ, 1000000 ≤ t → t < 176320210 → RtT 2 1 1 10 t) ∧ InvT 176320210
  176308993809626440 176310173247191448 ∧
    ((18987812183 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((176320210 : ℕ) : ℝ) ∧ Real.log
      ((176320210 : ℕ) : ℝ) ≤ ((18987812366 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg790
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs791 175913248 175902509146600823 175903687243682380 18985501433 18985501614 176320210
      176308993809626440 176310173247191448 18987812183 18987812366 (by norm_num) I0 L0 H0
      (resEqT_spec chunk791)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 175913248 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg792 : (∀ t : ℝ, 1000000 ≤ t → t < 176728458 → RtT 2 1 1 10 t) ∧ InvT 176728458
  176716610288076020 176717791107648793 ∧
    ((18990124882 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((176728458 : ℕ) : ℝ) ∧ Real.log
      ((176728458 : ℕ) : ℝ) ≤ ((18990125068 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg791
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs792 176320210 176308993809626440 176310173247191448 18987812183 18987812366 176728458
      176716610288076020 176717791107648793 18990124882 18990125068 (by norm_num) I0 L0 H0
      (resEqT_spec chunk792)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 176320210 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg793 : (∀ t : ℝ, 1000000 ≤ t → t < 177129526 → RtT 2 1 1 10 t) ∧ InvT 177129526
  177120610696036208 177121792758598524 ∧
    ((18992391723 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((177129526 : ℕ) : ℝ) ∧ Real.log
      ((177129526 : ℕ) : ℝ) ≤ ((18992391894 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg792
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs793 176728458 176716610288076020 176717791107648793 18990124882 18990125068 177129526
      177120610696036208 177121792758598524 18992391723 18992391894 (by norm_num) I0 L0 H0
      (resEqT_spec chunk793)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 176728458 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg794 : (∀ t : ℝ, 1000000 ≤ t → t < 177516126 → RtT 2 1 1 10 t) ∧ InvT 177516126
  177506956620497459 177508139795842438 ∧
    ((18994571931 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((177516126 : ℕ) : ℝ) ∧ Real.log
      ((177516126 : ℕ) : ℝ) ≤ ((18994572093 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg793
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs794 177129526 177120610696036208 177121792758598524 18992391723 18992391894 177516126
      177506956620497459 177508139795842438 18994571931 18994572093 (by norm_num) I0 L0 H0
      (resEqT_spec chunk794)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 177129526 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg795 : (∀ t : ℝ, 1000000 ≤ t → t < 177904966 → RtT 2 1 1 10 t) ∧ InvT 177904966
  177896044357799584 177897228656803178 ∧
    ((18996759987 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((177904966 : ℕ) : ℝ) ∧ Real.log
      ((177904966 : ℕ) : ℝ) ≤ ((18996760148 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg794
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs795 177516126 177506956620497459 177508139795842438 18994571931 18994572093 177904966
      177896044357799584 177897228656803178 18996759987 18996760148 (by norm_num) I0 L0 H0
      (resEqT_spec chunk795)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 177516126 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg796 : (∀ t : ℝ, 1000000 ≤ t → t < 178217946 → RtT 2 1 1 10 t) ∧ InvT 178217946
  178211233818017908 178212418854193789 ∧
    ((18998517716 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((178217946 : ℕ) : ℝ) ∧ Real.log
      ((178217946 : ℕ) : ℝ) ≤ ((18998517836 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg795
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs796 177904966 177896044357799584 177897228656803178 18996759987 18996760148 178217946
      178211233818017908 178212418854193789 18998517716 18998517836 (by norm_num) I0 L0 H0
      (resEqT_spec chunk796)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 177904966 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg797 : (∀ t : ℝ, 1000000 ≤ t → t < 178557006 → RtT 2 1 1 10 t) ∧ InvT 178557006
  178548094027002457 178549279919499015 ∧
    ((19000418404 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((178557006 : ℕ) : ℝ) ∧ Real.log
      ((178557006 : ℕ) : ℝ) ≤ ((19000418534 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg796
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs797 178217946 178211233818017908 178212418854193789 18998517716 18998517836 178557006
      178548094027002457 178549279919499015 19000418404 19000418534 (by norm_num) I0 L0 H0
      (resEqT_spec chunk797)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 178217946 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg798 : (∀ t : ℝ, 1000000 ≤ t → t < 178927102 → RtT 2 1 1 10 t) ∧ InvT 178927102
  178918564916816094 178919751823942690 ∧
    ((19002488956 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((178927102 : ℕ) : ℝ) ∧ Real.log
      ((178927102 : ℕ) : ℝ) ≤ ((19002489102 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg797
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs798 178557006 178548094027002457 178549279919499015 19000418404 19000418534 178927102
      178918564916816094 178919751823942690 19002488956 19002489102 (by norm_num) I0 L0 H0
      (resEqT_spec chunk798)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 178557006 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg799 : (∀ t : ℝ, 1000000 ≤ t → t < 179276808 → RtT 2 1 1 10 t) ∧ InvT 179276808
  179268475296929360 179269663105129762 ∧
    ((19004441513 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((179276808 : ℕ) : ℝ) ∧ Real.log
      ((179276808 : ℕ) : ℝ) ≤ ((19004441651 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg798
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs799 178927102 178918564916816094 178919751823942690 19002488956 19002489102 179276808
      179268475296929360 179269663105129762 19004441513 19004441651 (by norm_num) I0 L0 H0
      (resEqT_spec chunk799)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 178927102 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg800 : (∀ t : ℝ, 1000000 ≤ t → t < 179614002 → RtT 2 1 1 10 t) ∧ InvT 179614002
  179606732707003357 179607921353715597 ∧
    ((19006320608 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((179614002 : ℕ) : ℝ) ∧ Real.log
      ((179614002 : ℕ) : ℝ) ≤ ((19006320739 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg799
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs800 179276808 179268475296929360 179269663105129762 19004441513 19004441651 179614002
      179606732707003357 179607921353715597 19006320608 19006320739 (by norm_num) I0 L0 H0
      (resEqT_spec chunk800)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 179276808 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg801 : (∀ t : ℝ, 1000000 ≤ t → t < 179878062 → RtT 2 1 1 10 t) ∧ InvT 179878062
  179872318037482130 179873507207376431 ∧
    ((19007789699 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((179878062 : ℕ) : ℝ) ∧ Real.log
      ((179878062 : ℕ) : ℝ) ≤ ((19007789796 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg800
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs801 179614002 179606732707003357 179607921353715597 19006320608 19006320739 179878062
      179872318037482130 179873507207376431 19007789699 19007789796 (by norm_num) I0 L0 H0
      (resEqT_spec chunk801)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 179614002 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg802 : (∀ t : ℝ, 1000000 ≤ t → t < 180115972 → RtT 2 1 1 10 t) ∧ InvT 180115972
  180110151568794725 180111341154121817 ∧
    ((19009111447 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((180115972 : ℕ) : ℝ) ∧ Real.log
      ((180115972 : ℕ) : ℝ) ≤ ((19009111533 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg801
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs802 179878062 179872318037482130 179873507207376431 19007789699 19007789796 180115972
      180110151568794725 180111341154121817 19009111447 19009111533 (by norm_num) I0 L0 H0
      (resEqT_spec chunk802)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 179878062 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg803 : (∀ t : ℝ, 1000000 ≤ t → t < 180372132 → RtT 2 1 1 10 t) ∧ InvT 180372132
  180365472253953054 180366662318436155 ∧
    ((19010532628 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((180372132 : ℕ) : ℝ) ∧ Real.log
      ((180372132 : ℕ) : ℝ) ≤ ((19010532722 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg802
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs803 180115972 180110151568794725 180111341154121817 19009111447 19009111533 180372132
      180365472253953054 180366662318436155 19010532628 19010532722 (by norm_num) I0 L0 H0
      (resEqT_spec chunk803)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 180115972 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg804 : (∀ t : ℝ, 1000000 ≤ t → t < 180676812 → RtT 2 1 1 10 t) ∧ InvT 180676812
  180667847834480498 180669038573753056 ∧
    ((19012220369 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((180676812 : ℕ) : ℝ) ∧ Real.log
      ((180676812 : ℕ) : ℝ) ≤ ((19012220480 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg803
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs804 180372132 180365472253953054 180366662318436155 19010532628 19010532722 180676812
      180667847834480498 180669038573753056 19012220369 19012220480 (by norm_num) I0 L0 H0
      (resEqT_spec chunk804)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 180372132 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg805 : (∀ t : ℝ, 1000000 ≤ t → t < 181042216 → RtT 2 1 1 10 t) ∧ InvT 181042216
  181032749253824266 181033940965818157 ∧
    ((19014240727 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((181042216 : ℕ) : ℝ) ∧ Real.log
      ((181042216 : ℕ) : ℝ) ≤ ((19014240873 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg804
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs805 180676812 180667847834480498 180669038573753056 19012220369 19012220480 181042216
      181032749253824266 181033940965818157 19014240727 19014240873 (by norm_num) I0 L0 H0
      (resEqT_spec chunk805)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 180676812 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg806 : (∀ t : ℝ, 1000000 ≤ t → t < 181440970 → RtT 2 1 1 10 t) ∧ InvT 181440970
  181430226323328485 181431419188945786 ∧
    ((19016440846 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((181440970 : ℕ) : ℝ) ∧ Real.log
      ((181440970 : ℕ) : ℝ) ≤ ((19016441005 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg805
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs806 181042216 181032749253824266 181033940965818157 19014240727 19014240873 181440970
      181430226323328485 181431419188945786 19016440846 19016441005 (by norm_num) I0 L0 H0
      (resEqT_spec chunk806)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 181042216 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg807 : (∀ t : ℝ, 1000000 ≤ t → t < 181847058 → RtT 2 1 1 10 t) ∧ InvT 181847058
  181836535871317434 181837730069396982 ∧
    ((19018676464 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((181847058 : ℕ) : ℝ) ∧ Real.log
      ((181847058 : ℕ) : ℝ) ≤ ((19018676640 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg806
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs807 181440970 181430226323328485 181431419188945786 19016440846 19016441005 181847058
      181836535871317434 181837730069396982 19018676464 19018676640 (by norm_num) I0 L0 H0
      (resEqT_spec chunk807)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 181440970 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg808 : (∀ t : ℝ, 1000000 ≤ t → t < 182250910 → RtT 2 1 1 10 t) ∧ InvT 182250910
  182238309162185160 182239504744401503 ∧
    ((19020894833 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((182250910 : ℕ) : ℝ) ∧ Real.log
      ((182250910 : ℕ) : ℝ) ≤ ((19020895012 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg807
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs808 181847058 181836535871317434 181837730069396982 19018676464 19018676640 182250910
      182238309162185160 182239504744401503 19020894833 19020895012 (by norm_num) I0 L0 H0
      (resEqT_spec chunk808)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 181847058 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg809 : (∀ t : ℝ, 1000000 ≤ t → t < 182654316 → RtT 2 1 1 10 t) ∧ InvT 182654316
  182641213424877382 182642410521803841 ∧
    ((19023105845 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((182654316 : ℕ) : ℝ) ∧ Real.log
      ((182654316 : ℕ) : ℝ) ≤ ((19023106036 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg808
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs809 182250910 182238309162185160 182239504744401503 19020894833 19020895012 182654316
      182641213424877382 182642410521803841 19023105845 19023106036 (by norm_num) I0 L0 H0
      (resEqT_spec chunk809)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 182250910 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg810 : (∀ t : ℝ, 1000000 ≤ t → t < 183061996 → RtT 2 1 1 10 t) ∧ InvT 183061996
  183046124369195221 183047322829414424 ∧
    ((19025335345 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((183061996 : ℕ) : ℝ) ∧ Real.log
      ((183061996 : ℕ) : ℝ) ≤ ((19025335518 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg809
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs810 182654316 182641213424877382 182642410521803841 19023105845 19023106036 183061996
      183046124369195221 183047322829414424 19025335345 19025335518 (by norm_num) I0 L0 H0
      (resEqT_spec chunk810)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 182654316 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg811 : (∀ t : ℝ, 1000000 ≤ t → t < 183464585 → RtT 2 1 1 10 t) ∧ InvT 183464585
  183447847859458530 183449047576489288 ∧
    ((19027532124 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((183464585 : ℕ) : ℝ) ∧ Real.log
      ((183464585 : ℕ) : ℝ) ≤ ((19027532293 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg810
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs811 183061996 183046124369195221 183047322829414424 19025335345 19025335518 183464585
      183447847859458530 183449047576489288 19027532124 19027532293 (by norm_num) I0 L0 H0
      (resEqT_spec chunk811)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 183061996 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg812 : (∀ t : ℝ, 1000000 ≤ t → t < 183875423 → RtT 2 1 1 10 t) ∧ InvT 183875423
  183861016101298697 183862217297486641 ∧
    ((19029768947 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((183875423 : ℕ) : ℝ) ∧ Real.log
      ((183875423 : ℕ) : ℝ) ≤ ((19029769132 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg811
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs812 183464585 183447847859458530 183449047576489288 19027532124 19027532293 183875423
      183861016101298697 183862217297486641 19029768947 19029769132 (by norm_num) I0 L0 H0
      (resEqT_spec chunk812)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 183464585 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg813 : (∀ t : ℝ, 1000000 ≤ t → t < 184278905 → RtT 2 1 1 10 t) ∧ InvT 184278905
  184265154878158588 184266357532323367 ∧
    ((19031960867 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((184278905 : ℕ) : ℝ) ∧ Real.log
      ((184278905 : ℕ) : ℝ) ≤ ((19031961046 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg812
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs813 183875423 183861016101298697 183862217297486641 19029768947 19029769132 184278905
      184265154878158588 184266357532323367 19031960867 19031961046 (by norm_num) I0 L0 H0
      (resEqT_spec chunk813)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 183875423 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg814 : (∀ t : ℝ, 1000000 ≤ t → t < 184685322 → RtT 2 1 1 10 t) ∧ InvT 184685322
  184673774976040297 184674979113531475 ∧
    ((19034163881 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((184685322 : ℕ) : ℝ) ∧ Real.log
      ((184685322 : ℕ) : ℝ) ≤ ((19034164063 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg813
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs814 184278905 184265154878158588 184266357532323367 19031960867 19031961046 184685322
      184673774976040297 184674979113531475 19034163881 19034164063 (by norm_num) I0 L0 H0
      (resEqT_spec chunk814)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 184278905 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg815 : (∀ t : ℝ, 1000000 ≤ t → t < 185088576 → RtT 2 1 1 10 t) ∧ InvT 185088576
  185076921918275565 185078127307908056 ∧
    ((19036344973 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((185088576 : ℕ) : ℝ) ∧ Real.log
      ((185088576 : ℕ) : ℝ) ≤ ((19036345139 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg814
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs815 184685322 184673774976040297 184674979113531475 19034163881 19034164063 185088576
      185076921918275565 185078127307908056 19036344973 19036345139 (by norm_num) I0 L0 H0
      (resEqT_spec chunk815)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 184685322 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg816 : (∀ t : ℝ, 1000000 ≤ t → t < 185490000 → RtT 2 1 1 10 t) ∧ InvT 185490000
  185480153026630762 185481359568421864 ∧
    ((19038511450 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((185490000 : ℕ) : ℝ) ∧ Real.log
      ((185490000 : ℕ) : ℝ) ≤ ((19038511610 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg815
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs816 185088576 185076921918275565 185078127307908056 19036344973 19036345139 185490000
      185480153026630762 185481359568421864 19038511450 19038511610 (by norm_num) I0 L0 H0
      (resEqT_spec chunk816)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 185088576 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg817 : (∀ t : ℝ, 1000000 ≤ t → t < 185899926 → RtT 2 1 1 10 t) ∧ InvT 185899926
  185889542262641582 185890750024732147 ∧
    ((19040718971 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((185899926 : ℕ) : ℝ) ∧ Real.log
      ((185899926 : ℕ) : ℝ) ≤ ((19040719136 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg816
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs817 185490000 185480153026630762 185481359568421864 19038511450 19038511610 185899926
      185889542262641582 185890750024732147 19040718971 19040719136 (by norm_num) I0 L0 H0
      (resEqT_spec chunk817)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 185490000 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg818 : (∀ t : ℝ, 1000000 ≤ t → t < 186300538 → RtT 2 1 1 10 t) ∧ InvT 186300538
  186289933494882524 186291142450898532 ∧
    ((19042871645 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((186300538 : ℕ) : ℝ) ∧ Real.log
      ((186300538 : ℕ) : ℝ) ≤ ((19042871802 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg817
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs818 185899926 185889542262641582 185890750024732147 19040718971 19040719136 186300538
      186289933494882524 186291142450898532 19042871645 19042871802 (by norm_num) I0 L0 H0
      (resEqT_spec chunk818)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 185899926 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg819 : (∀ t : ℝ, 1000000 ≤ t → t < 186708130 → RtT 2 1 1 10 t) ∧ InvT 186708130
  186698026044548631 186699236270791701 ∧
    ((19045057072 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((186708130 : ℕ) : ℝ) ∧ Real.log
      ((186708130 : ℕ) : ℝ) ≤ ((19045057239 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg818
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs819 186300538 186289933494882524 186291142450898532 19042871645 19042871802 186708130
      186698026044548631 186699236270791701 19045057072 19045057239 (by norm_num) I0 L0 H0
      (resEqT_spec chunk819)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 186300538 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg820 : (∀ t : ℝ, 1000000 ≤ t → t < 187108990 → RtT 2 1 1 10 t) ∧ InvT 187108990
  187097765595403448 187098977010683394 ∧
    ((19047201759 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((187108990 : ℕ) : ℝ) ∧ Real.log
      ((187108990 : ℕ) : ℝ) ≤ ((19047201922 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg819
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs820 186708130 186698026044548631 186699236270791701 19045057072 19045057239 187108990
      187097765595403448 187098977010683394 19047201759 19047201922 (by norm_num) I0 L0 H0
      (resEqT_spec chunk820)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 186708130 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg821 : (∀ t : ℝ, 1000000 ≤ t → t < 187497618 → RtT 2 1 1 10 t) ∧ InvT 187497618
  187489644501035161 187490856995454661 ∧
    ((19049276625 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((187497618 : ℕ) : ℝ) ∧ Real.log
      ((187497618 : ℕ) : ℝ) ≤ ((19049276775 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg820
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs821 187108990 187097765595403448 187098977010683394 19047201759 19047201922 187497618
      187489644501035161 187490856995454661 19049276625 19049276775 (by norm_num) I0 L0 H0
      (resEqT_spec chunk821)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 187108990 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg822 : (∀ t : ℝ, 1000000 ≤ t → t < 187904880 → RtT 2 1 1 10 t) ∧ InvT 187904880
  187894730930362676 187895944585895790 ∧
    ((19051446357 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((187904880 : ℕ) : ℝ) ∧ Real.log
      ((187904880 : ℕ) : ℝ) ≤ ((19051446516 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg821
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs822 187497618 187489644501035161 187490856995454661 19049276625 19049276775 187904880
      187894730930362676 187895944585895790 19051446357 19051446516 (by norm_num) I0 L0 H0
      (resEqT_spec chunk822)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 187497618 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg823 : (∀ t : ℝ, 1000000 ≤ t → t < 188291920 → RtT 2 1 1 10 t) ∧ InvT 188291920
  188281514635177092 188282729339766987 ∧
    ((19053504008 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((188291920 : ℕ) : ℝ) ∧ Real.log
      ((188291920 : ℕ) : ℝ) ≤ ((19053504156 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg822
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs823 187904880 187894730930362676 187895944585895790 19051446357 19051446516 188291920
      188281514635177092 188282729339766987 19053504008 19053504156 (by norm_num) I0 L0 H0
      (resEqT_spec chunk823)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 187904880 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg824 : (∀ t : ℝ, 1000000 ≤ t → t < 188702866 → RtT 2 1 1 10 t) ∧ InvT 188702866
  188691950001133673 188693165980559880 ∧
    ((19055684117 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((188702866 : ℕ) : ℝ) ∧ Real.log
      ((188702866 : ℕ) : ℝ) ≤ ((19055684283 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg823
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs824 188291920 188281514635177092 188282729339766987 19053504008 19053504156 188702866
      188691950001133673 188693165980559880 19055684117 19055684283 (by norm_num) I0 L0 H0
      (resEqT_spec chunk824)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 188291920 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg825 : (∀ t : ℝ, 1000000 ≤ t → t < 189102970 → RtT 2 1 1 10 t) ∧ InvT 189102970
  189091950466880291 189093167756414893 ∧
    ((19057802157 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((189102970 : ℕ) : ℝ) ∧ Real.log
      ((189102970 : ℕ) : ℝ) ≤ ((19057802324 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg824
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs825 188702866 188691950001133673 188693165980559880 19055684117 19055684283 189102970
      189091950466880291 189093167756414893 19057802157 19057802324 (by norm_num) I0 L0 H0
      (resEqT_spec chunk825)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 188702866 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg826 : (∀ t : ℝ, 1000000 ≤ t → t < 189501748 → RtT 2 1 1 10 t) ∧ InvT 189501748
  189491899938306405 189493118335648562 ∧
    ((19059908727 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((189501748 : ℕ) : ℝ) ∧ Real.log
      ((189501748 : ℕ) : ℝ) ≤ ((19059908882 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg825
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs826 189102970 189091950466880291 189093167756414893 19057802157 19057802324 189501748
      189491899938306405 189493118335648562 19059908727 19059908882 (by norm_num) I0 L0 H0
      (resEqT_spec chunk826)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 189102970 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg827 : (∀ t : ℝ, 1000000 ≤ t → t < 189904240 → RtT 2 1 1 10 t) ∧ InvT 189904240
  189893285311422709 189894504989902753 ∧
    ((19062030422 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((189904240 : ℕ) : ℝ) ∧ Real.log
      ((189904240 : ℕ) : ℝ) ≤ ((19062030588 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg826
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs827 189501748 189491899938306405 189493118335648562 19059908727 19059908882 189904240
      189893285311422709 189894504989902753 19062030422 19062030588 (by norm_num) I0 L0 H0
      (resEqT_spec chunk827)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 189501748 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg828 : (∀ t : ℝ, 1000000 ≤ t → t < 190312312 → RtT 2 1 1 10 t) ∧ InvT 190312312
  190301883253799706 190303104115445029 ∧
    ((19064176949 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((190312312 : ℕ) : ℝ) ∧ Real.log
      ((190312312 : ℕ) : ℝ) ≤ ((19064177106 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg827
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs828 189904240 189893285311422709 189894504989902753 19062030422 19062030588 190312312
      190301883253799706 190303104115445029 19064176949 19064177106 (by norm_num) I0 L0 H0
      (resEqT_spec chunk828)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 189904240 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg829 : (∀ t : ℝ, 1000000 ≤ t → t < 190717738 → RtT 2 1 1 10 t) ∧ InvT 190717738
  190706713988433475 190707936075989584 ∧
    ((19066305000 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((190717738 : ℕ) : ℝ) ∧ Real.log
      ((190717738 : ℕ) : ℝ) ≤ ((19066305162 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg828
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs829 190312312 190301883253799706 190303104115445029 19064176949 19064177106 190717738
      190706713988433475 190707936075989584 19066305000 19066305162 (by norm_num) I0 L0 H0
      (resEqT_spec chunk829)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 190312312 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg830 : (∀ t : ℝ, 1000000 ≤ t → t < 191126196 → RtT 2 1 1 10 t) ∧ InvT 191126196
  191114011565649623 191115235043482806 ∧
    ((19068444395 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((191126196 : ℕ) : ℝ) ∧ Real.log
      ((191126196 : ℕ) : ℝ) ≤ ((19068444568 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg829
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs830 190717738 190706713988433475 190707936075989584 19066305000 19066305162 191126196
      191114011565649623 191115235043482806 19068444395 19068444568 (by norm_num) I0 L0 H0
      (resEqT_spec chunk830)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 190717738 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg831 : (∀ t : ℝ, 1000000 ≤ t → t < 191528417 → RtT 2 1 1 10 t) ∧ InvT 191528417
  191513955393749157 191515180343781278 ∧
    ((19070546659 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((191528417 : ℕ) : ℝ) ∧ Real.log
      ((191528417 : ℕ) : ℝ) ≤ ((19070546839 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg830
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs831 191126196 191114011565649623 191115235043482806 19068444395 19068444568 191528417
      191513955393749157 191515180343781278 19070546659 19070546839 (by norm_num) I0 L0 H0
      (resEqT_spec chunk831)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 191126196 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg832 : (∀ t : ℝ, 1000000 ≤ t → t < 191928490 → RtT 2 1 1 10 t) ∧ InvT 191928490
  191911502075784270 191912728310651610 ∧
    ((19072633333 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((191928490 : ℕ) : ℝ) ∧ Real.log
      ((191928490 : ℕ) : ℝ) ≤ ((19072633491 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg831
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs832 191528417 191513955393749157 191515180343781278 19070546659 19070546839 191928490
      191911502075784270 191912728310651610 19072633333 19072633491 (by norm_num) I0 L0 H0
      (resEqT_spec chunk832)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 191528417 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg833 : (∀ t : ℝ, 1000000 ≤ t → t < 192332078 → RtT 2 1 1 10 t) ∧ InvT 192332078
  192315367697994148 192316595108360829 ∧
    ((19074733935 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((192332078 : ℕ) : ℝ) ∧ Real.log
      ((192332078 : ℕ) : ℝ) ≤ ((19074734088 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg832
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs833 191928490 191911502075784270 191912728310651610 19072633333 19072633491 192332078
      192315367697994148 192316595108360829 19074733935 19074734088 (by norm_num) I0 L0 H0
      (resEqT_spec chunk833)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 191928490 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg834 : (∀ t : ℝ, 1000000 ≤ t → t < 192732849 → RtT 2 1 1 10 t) ∧ InvT 192732849
  192717846890726631 192719075560508964 ∧
    ((19076815506 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((192732849 : ℕ) : ℝ) ∧ Real.log
      ((192732849 : ℕ) : ℝ) ≤ ((19076815666 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg833
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs834 192332078 192315367697994148 192316595108360829 19074733935 19074734088 192732849
      192717846890726631 192719075560508964 19076815506 19076815666 (by norm_num) I0 L0 H0
      (resEqT_spec chunk834)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 192332078 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg835 : (∀ t : ℝ, 1000000 ≤ t → t < 193136907 → RtT 2 1 1 10 t) ∧ InvT 193136907
  193122029758691689 193123259862075445 ∧
    ((19078909774 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((193136907 : ℕ) : ℝ) ∧ Real.log
      ((193136907 : ℕ) : ℝ) ≤ ((19078909946 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg834
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs835 192732849 192717846890726631 192719075560508964 19076815506 19076815666 193136907
      193122029758691689 193123259862075445 19078909774 19078909946 (by norm_num) I0 L0 H0
      (resEqT_spec chunk835)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 192732849 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg836 : (∀ t : ℝ, 1000000 ≤ t → t < 193547592 → RtT 2 1 1 10 t) ∧ InvT 193547592
  193532343961692268 193533575412323021 ∧
    ((19081033911 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((193547592 : ℕ) : ℝ) ∧ Real.log
      ((193547592 : ℕ) : ℝ) ≤ ((19081034074 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg835
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs836 193136907 193122029758691689 193123259862075445 19078909774 19078909946 193547592
      193532343961692268 193533575412323021 19081033911 19081034074 (by norm_num) I0 L0 H0
      (resEqT_spec chunk836)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 193136907 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg837 : (∀ t : ℝ, 1000000 ≤ t → t < 193951090 → RtT 2 1 1 10 t) ∧ InvT 193951090
  193938352539751855 193939585470368222 ∧
    ((19083116485 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((193951090 : ℕ) : ℝ) ∧ Real.log
      ((193951090 : ℕ) : ℝ) ≤ ((19083116659 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg836
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs837 193547592 193532343961692268 193533575412323021 19081033911 19081034074 193951090
      193938352539751855 193939585470368222 19083116485 19083116659 (by norm_num) I0 L0 H0
      (resEqT_spec chunk837)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 193547592 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg838 : (∀ t : ℝ, 1000000 ≤ t → t < 194361070 → RtT 2 1 1 10 t) ∧ InvT 194361070
  194348279871973452 194349514267937452 ∧
    ((19085228085 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((194361070 : ℕ) : ℝ) ∧ Real.log
      ((194361070 : ℕ) : ℝ) ≤ ((19085228258 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg837
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs838 193951090 193938352539751855 193939585470368222 19083116485 19083116659 194361070
      194348279871973452 194349514267937452 19085228085 19085228258 (by norm_num) I0 L0 H0
      (resEqT_spec chunk838)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 193951090 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg839 : (∀ t : ℝ, 1000000 ≤ t → t < 194761600 → RtT 2 1 1 10 t) ∧ InvT 194761600
  194748098064131632 194749333855175685 ∧
    ((19087286721 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((194761600 : ℕ) : ℝ) ∧ Real.log
      ((194761600 : ℕ) : ℝ) ≤ ((19087286889 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg838
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs839 194361070 194348279871973452 194349514267937452 19085228085 19085228258 194761600
      194748098064131632 194749333855175685 19087286721 19087286889 (by norm_num) I0 L0 H0
      (resEqT_spec chunk839)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 194361070 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
