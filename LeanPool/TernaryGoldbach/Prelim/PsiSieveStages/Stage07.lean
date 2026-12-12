/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieve3
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0840
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0850
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0854
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0855
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0857
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0858
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0859
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0860
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0861
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0862
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0863
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0864
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0865
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0866
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0867
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0868
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0869
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0870
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0871
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0872
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0874
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0875
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0876
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0877
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0879
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0880
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0881
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0882
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0883
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0884
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0885
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0886
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0887
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0888
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0889
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0890
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0891
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0893
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0895
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0896
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0897
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0898
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0899
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0900
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0901
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0902
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0903
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0904
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0905
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0906
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0907
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0908
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0909
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0910
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0911
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0912
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0913
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0915
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0917
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0918
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0919
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0920
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0921
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0922
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0923
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0924
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0925
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0926
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0927
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0928
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0929
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0930
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0931
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0932
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0933
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0934
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0935
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0936
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0937
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0938
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0939
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0940
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0941
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0942
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0943
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0944
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0945
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0946
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0947
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0948
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0949
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0954
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0958
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0959
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage06

/-! Sieve estimates for checkpoints 840 through 959. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg840 : (∀ t : ℝ, 1000000 ≤ t → t < 195164212 → RtT 2 1 1 10 t) ∧ InvT 195164212
  195153208755124694 195154445806517309 ∧
    ((19089351794 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((195164212 : ℕ) : ℝ) ∧ Real.log
      ((195164212 : ℕ) : ℝ) ≤ ((19089351953 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg839
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs840 194761600 194748098064131632 194749333855175685 19087286721 19087286889 195164212
      195153208755124694 195154445806517309 19089351794 19089351953 (by norm_num) I0 L0 H0
      (resEqT_spec chunk840)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 194761600 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg841 : (∀ t : ℝ, 1000000 ≤ t → t < 195566512 → RtT 2 1 1 10 t) ∧ InvT 195566512
  195554182520093577 195555420889916034 ∧
    ((19091411012 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((195566512 : ℕ) : ℝ) ∧ Real.log
      ((195566512 : ℕ) : ℝ) ≤ ((19091411176 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg840
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs841 195164212 195153208755124694 195154445806517309 19089351794 19089351953 195566512
      195554182520093577 195555420889916034 19091411012 19091411176 (by norm_num) I0 L0 H0
      (resEqT_spec chunk841)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 195164212 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg842 : (∀ t : ℝ, 1000000 ≤ t → t < 195975850 → RtT 2 1 1 10 t) ∧ InvT 195975850
  195963199540105847 195964439313285522 ∧
    ((19093501908 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((195975850 : ℕ) : ℝ) ∧ Real.log
      ((195975850 : ℕ) : ℝ) ≤ ((19093502080 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg841
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs842 195566512 195554182520093577 195555420889916034 19091411012 19091411176 195975850
      195963199540105847 195964439313285522 19093501908 19093502080 (by norm_num) I0 L0 H0
      (resEqT_spec chunk842)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 195566512 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg843 : (∀ t : ℝ, 1000000 ≤ t → t < 196385469 → RtT 2 1 1 10 t) ∧ InvT 196385469
  196370580909868027 196371822080275192 ∧
    ((19095589881 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((196385469 : ℕ) : ℝ) ∧ Real.log
      ((196385469 : ℕ) : ℝ) ≤ ((19095590047 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg842
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs843 195975850 195963199540105847 195964439313285522 19093501908 19093502080 196385469
      196370580909868027 196371822080275192 19095589881 19095590047 (by norm_num) I0 L0 H0
      (resEqT_spec chunk843)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 195975850 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg844 : (∀ t : ℝ, 1000000 ≤ t → t < 196798289 → RtT 2 1 1 10 t) ∧ InvT 196798289
  196783277640063953 196784520276901946 ∧
    ((19097689762 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((196798289 : ℕ) : ℝ) ∧ Real.log
      ((196798289 : ℕ) : ℝ) ≤ ((19097689938 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg843
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs844 196385469 196370580909868027 196371822080275192 19095589881 19095590047 196798289
      196783277640063953 196784520276901946 19097689762 19097689938 (by norm_num) I0 L0 H0
      (resEqT_spec chunk844)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 196385469 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg845 : (∀ t : ℝ, 1000000 ≤ t → t < 197200267 → RtT 2 1 1 10 t) ∧ InvT 197200267
  197185438437975406 197186682510184883 ∧
    ((19099730272 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((197200267 : ℕ) : ℝ) ∧ Real.log
      ((197200267 : ℕ) : ℝ) ≤ ((19099730438 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg844
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs845 196798289 196783277640063953 196784520276901946 19097689762 19097689938 197200267
      197185438437975406 197186682510184883 19099730272 19099730438 (by norm_num) I0 L0 H0
      (resEqT_spec chunk845)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 196798289 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg846 : (∀ t : ℝ, 1000000 ≤ t → t < 197608096 → RtT 2 1 1 10 t) ∧ InvT 197608096
  197590736775753819 197591982223026234 ∧
    ((19101796232 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((197608096 : ℕ) : ℝ) ∧ Real.log
      ((197608096 : ℕ) : ℝ) ≤ ((19101796395 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg845
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs846 197200267 197185438437975406 197186682510184883 19099730272 19099730438 197608096
      197590736775753819 197591982223026234 19101796232 19101796395 (by norm_num) I0 L0 H0
      (resEqT_spec chunk846)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 197200267 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg847 : (∀ t : ℝ, 1000000 ≤ t → t < 198012472 → RtT 2 1 1 10 t) ∧ InvT 198012472
  197993958542798726 197995205071484249 ∧
    ((19103840506 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((198012472 : ℕ) : ℝ) ∧ Real.log
      ((198012472 : ℕ) : ℝ) ≤ ((19103840649 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg846
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs847 197608096 197590736775753819 197591982223026234 19101796232 19101796395 198012472
      197993958542798726 197995205071484249 19103840506 19103840649 (by norm_num) I0 L0 H0
      (resEqT_spec chunk847)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 197608096 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg848 : (∀ t : ℝ, 1000000 ≤ t → t < 198362991 → RtT 2 1 1 10 t) ∧ InvT 198362991
  198343670174133934 198344917514438528 ∧
    ((19105609135 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((198362991 : ℕ) : ℝ) ∧ Real.log
      ((198362991 : ℕ) : ℝ) ≤ ((19105609255 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg847
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs848 198012472 197993958542798726 197995205071484249 19103840506 19103840649 198362991
      198343670174133934 198344917514438528 19105609135 19105609255 (by norm_num) I0 L0 H0
      (resEqT_spec chunk848)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 198012472 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg849 : (∀ t : ℝ, 1000000 ≤ t → t < 198768939 → RtT 2 1 1 10 t) ∧ InvT 198768939
  198751615281329123 198752863718773881 ∧
    ((19107653525 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((198768939 : ℕ) : ℝ) ∧ Real.log
      ((198768939 : ℕ) : ℝ) ≤ ((19107653671 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg848
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs849 198362991 198343670174133934 198344917514438528 19105609135 19105609255 198768939
      198751615281329123 198752863718773881 19107653525 19107653671 (by norm_num) I0 L0 H0
      (resEqT_spec chunk849)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 198362991 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg850 : (∀ t : ℝ, 1000000 ≤ t → t < 199154405 → RtT 2 1 1 10 t) ∧ InvT 199154405
  199135258640153514 199136508055678807 ∧
    ((19109590918 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((199154405 : ℕ) : ℝ) ∧ Real.log
      ((199154405 : ℕ) : ℝ) ≤ ((19109591052 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg849
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs850 198768939 198751615281329123 198752863718773881 19107653525 19107653671 199154405
      199135258640153514 199136508055678807 19109590918 19109591052 (by norm_num) I0 L0 H0
      (resEqT_spec chunk850)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 198768939 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg851 : (∀ t : ℝ, 1000000 ≤ t → t < 199545280 → RtT 2 1 1 10 t) ∧ InvT 199545280
  199527770169486267 199529020599765310 ∧
    ((19111551669 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((199545280 : ℕ) : ℝ) ∧ Real.log
      ((199545280 : ℕ) : ℝ) ≤ ((19111551807 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg850
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs851 199154405 199135258640153514 199136508055678807 19109590918 19109591052 199545280
      199527770169486267 199529020599765310 19111551669 19111551807 (by norm_num) I0 L0 H0
      (resEqT_spec chunk851)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 199154405 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg852 : (∀ t : ℝ, 1000000 ≤ t → t < 199929563 → RtT 2 1 1 10 t) ∧ InvT 199929563
  199910516924467065 199911768324655472 ∧
    ((19113475607 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((199929563 : ℕ) : ℝ) ∧ Real.log
      ((199929563 : ℕ) : ℝ) ≤ ((19113475742 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg851
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs852 199545280 199527770169486267 199529020599765310 19111551669 19111551807 199929563
      199910516924467065 199911768324655472 19113475607 19113475742 (by norm_num) I0 L0 H0
      (resEqT_spec chunk852)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 199545280 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg853 : (∀ t : ℝ, 1000000 ≤ t → t < 200000000 → RtT 2 1 1 10 t) ∧ InvT 200000000
  199981676966312095 199982928536639182 ∧
    ((19113827912 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((200000000 : ℕ) : ℝ) ∧ Real.log
      ((200000000 : ℕ) : ℝ) ≤ ((19113827937 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg852
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs853 199929563 199910516924467065 199911768324655472 19113475607 19113475742 200000000
      199981676966312095 199982928536639182 19113827912 19113827937 (by norm_num) I0 L0 H0
      (resEqT_spec chunk853)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 199929563 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg854 : (∀ t : ℝ, 1000000 ≤ t → t < 200402740 → RtT 2 1 1 10 t) ∧ InvT 200402740
  200385133026445542 200386385818414676 ∧
    ((19115839525 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((200402740 : ℕ) : ℝ) ∧ Real.log
      ((200402740 : ℕ) : ℝ) ≤ ((19115839677 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg853
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs854 200000000 199981676966312095 199982928536639182 19113827912 19113827937 200402740
      200385133026445542 200386385818414676 19115839525 19115839677 (by norm_num) I0 L0 H0
      (resEqT_spec chunk854)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 200000000 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg855 : (∀ t : ℝ, 1000000 ≤ t → t < 200812651 → RtT 2 1 1 10 t) ∧ InvT 200812651
  200795705261904647 200796959243618185 ∧
    ((19117882868 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((200812651 : ℕ) : ℝ) ∧ Real.log
      ((200812651 : ℕ) : ℝ) ≤ ((19117883022 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg854
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs855 200402740 200385133026445542 200386385818414676 19115839525 19115839677 200812651
      200795705261904647 200796959243618185 19117882868 19117883022 (by norm_num) I0 L0 H0
      (resEqT_spec chunk855)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 200402740 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg856 : (∀ t : ℝ, 1000000 ≤ t → t < 201219815 → RtT 2 1 1 10 t) ∧ InvT 201219815
  201203166645615263 201204421797292795 ∧
    ((19119908401 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((201219815 : ℕ) : ℝ) ∧ Real.log
      ((201219815 : ℕ) : ℝ) ≤ ((19119908551 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg855
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs856 200812651 200795705261904647 200796959243618185 19117882868 19117883022 201219815
      201203166645615263 201204421797292795 19119908401 19119908551 (by norm_num) I0 L0 H0
      (resEqT_spec chunk856)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 200812651 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg857 : (∀ t : ℝ, 1000000 ≤ t → t < 201622739 → RtT 2 1 1 10 t) ∧ InvT 201622739
  201605144981346993 201606401274545727 ∧
    ((19121908807 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((201622739 : ℕ) : ℝ) ∧ Real.log
      ((201622739 : ℕ) : ℝ) ≤ ((19121908953 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg856
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs857 201219815 201203166645615263 201204421797292795 19119908401 19119908551 201622739
      201605144981346993 201606401274545727 19121908807 19121908953 (by norm_num) I0 L0 H0
      (resEqT_spec chunk857)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 201219815 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg858 : (∀ t : ℝ, 1000000 ≤ t → t < 202024748 → RtT 2 1 1 10 t) ∧ InvT 202024748
  202008389165648407 202009646599186907 ∧
    ((19123900690 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((202024748 : ℕ) : ℝ) ∧ Real.log
      ((202024748 : ℕ) : ℝ) ≤ ((19123900834 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg857
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs858 201622739 201605144981346993 201606401274545727 19121908807 19121908953 202024748
      202008389165648407 202009646599186907 19123900690 19123900834 (by norm_num) I0 L0 H0
      (resEqT_spec chunk858)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 201622739 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg859 : (∀ t : ℝ, 1000000 ≤ t → t < 202435463 → RtT 2 1 1 10 t) ∧ InvT 202435463
  202418656317146029 202419914962965594 ∧
    ((19125931616 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((202435463 : ℕ) : ℝ) ∧ Real.log
      ((202435463 : ℕ) : ℝ) ≤ ((19125931768 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg858
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs859 202024748 202008389165648407 202009646599186907 19123900690 19123900834 202435463
      202418656317146029 202419914962965594 19125931616 19125931768 (by norm_num) I0 L0 H0
      (resEqT_spec chunk859)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 202024748 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg860 : (∀ t : ℝ, 1000000 ≤ t → t < 202843793 → RtT 2 1 1 10 t) ∧ InvT 202843793
  202825428470342218 202826688193432558 ∧
    ((19127946674 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((202843793 : ℕ) : ℝ) ∧ Real.log
      ((202843793 : ℕ) : ℝ) ≤ ((19127946820 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg859
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs860 202435463 202418656317146029 202419914962965594 19125931616 19125931768 202843793
      202825428470342218 202826688193432558 19127946674 19127946820 (by norm_num) I0 L0 H0
      (resEqT_spec chunk860)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 202435463 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg861 : (∀ t : ℝ, 1000000 ≤ t → t < 203245891 → RtT 2 1 1 10 t) ∧ InvT 203245891
  203227939071536388 203229199840070281 ∧
    ((19129927019 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((203245891 : ℕ) : ℝ) ∧ Real.log
      ((203245891 : ℕ) : ℝ) ≤ ((19129927159 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg860
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs861 202843793 202825428470342218 202826688193432558 19127946674 19127946820 203245891
      203227939071536388 203229199840070281 19129927019 19129927159 (by norm_num) I0 L0 H0
      (resEqT_spec chunk861)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 202843793 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg862 : (∀ t : ℝ, 1000000 ≤ t → t < 203646404 → RtT 2 1 1 10 t) ∧ InvT 203646404
  203627028405506687 203628290260516842 ∧
    ((19131895663 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((203646404 : ℕ) : ℝ) ∧ Real.log
      ((203646404 : ℕ) : ℝ) ≤ ((19131895807 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg861
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs862 203245891 203227939071536388 203229199840070281 19129927019 19129927159 203646404
      203627028405506687 203628290260516842 19131895663 19131895807 (by norm_num) I0 L0 H0
      (resEqT_spec chunk862)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 203245891 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg863 : (∀ t : ℝ, 1000000 ≤ t → t < 204047570 → RtT 2 1 1 10 t) ∧ InvT 204047570
  204030444638244703 204031707564409368 ∧
    ((19133863640 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((204047570 : ℕ) : ℝ) ∧ Real.log
      ((204047570 : ℕ) : ℝ) ≤ ((19133863783 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg862
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs863 203646404 203627028405506687 203628290260516842 19131895663 19131895807 204047570
      204030444638244703 204031707564409368 19133863640 19133863783 (by norm_num) I0 L0 H0
      (resEqT_spec chunk863)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 203646404 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg864 : (∀ t : ℝ, 1000000 ≤ t → t < 204451266 → RtT 2 1 1 10 t) ∧ InvT 204451266
  204433117951025826 204434381976377387 ∧
    ((19135840128 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((204451266 : ℕ) : ℝ) ∧ Real.log
      ((204451266 : ℕ) : ℝ) ≤ ((19135840269 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg863
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs864 204047570 204030444638244703 204031707564409368 19133863640 19133863783 204451266
      204433117951025826 204434381976377387 19135840128 19135840269 (by norm_num) I0 L0 H0
      (resEqT_spec chunk864)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 204047570 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg865 : (∀ t : ℝ, 1000000 ≤ t → t < 204863386 → RtT 2 1 1 10 t) ∧ InvT 204863386
  204846702908345071 204847968113450219 ∧
    ((19137853832 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((204863386 : ℕ) : ℝ) ∧ Real.log
      ((204863386 : ℕ) : ℝ) ≤ ((19137853981 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg864
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs865 204451266 204433117951025826 204434381976377387 19135840128 19135840269 204863386
      204846702908345071 204847968113450219 19137853832 19137853981 (by norm_num) I0 L0 H0
      (resEqT_spec chunk865)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 204451266 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg866 : (∀ t : ℝ, 1000000 ≤ t → t < 205269960 → RtT 2 1 1 10 t) ∧ InvT 205269960
  205252713777281619 205253980189241681 ∧
    ((19139836475 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((205269960 : ℕ) : ℝ) ∧ Real.log
      ((205269960 : ℕ) : ℝ) ≤ ((19139836624 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg865
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs866 204863386 204846702908345071 204847968113450219 19137853832 19137853981 205269960
      205252713777281619 205253980189241681 19139836475 19139836624 (by norm_num) I0 L0 H0
      (resEqT_spec chunk866)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 204863386 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg867 : (∀ t : ℝ, 1000000 ≤ t → t < 205678356 → RtT 2 1 1 10 t) ∧ InvT 205678356
  205660604220234790 205661871844639116 ∧
    ((19141824055 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((205678356 : ℕ) : ℝ) ∧ Real.log
      ((205678356 : ℕ) : ℝ) ≤ ((19141824202 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg866
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs867 205269960 205252713777281619 205253980189241681 19139836475 19139836624 205678356
      205660604220234790 205661871844639116 19141824055 19141824202 (by norm_num) I0 L0 H0
      (resEqT_spec chunk867)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 205269960 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg868 : (∀ t : ℝ, 1000000 ≤ t → t < 206079175 → RtT 2 1 1 10 t) ∧ InvT 206079175
  206060994372655191 206062263130158054 ∧
    ((19143770929 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((206079175 : ℕ) : ℝ) ∧ Real.log
      ((206079175 : ℕ) : ℝ) ≤ ((19143771069 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg867
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs868 205678356 205660604220234790 205661871844639116 19141824055 19141824202 206079175
      206060994372655191 206062263130158054 19143770929 19143771069 (by norm_num) I0 L0 H0
      (resEqT_spec chunk868)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 205678356 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg869 : (∀ t : ℝ, 1000000 ≤ t → t < 206483443 → RtT 2 1 1 10 t) ∧ InvT 206483443
  206465790416260096 206467060296488469 ∧
    ((19145730718 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((206483443 : ℕ) : ℝ) ∧ Real.log
      ((206483443 : ℕ) : ℝ) ≤ ((19145730861 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg868
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs869 206079175 206060994372655191 206062263130158054 19143770929 19143771069 206483443
      206465790416260096 206467060296488469 19145730718 19145730861 (by norm_num) I0 L0 H0
      (resEqT_spec chunk869)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 206079175 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg870 : (∀ t : ℝ, 1000000 ≤ t → t < 206885148 → RtT 2 1 1 10 t) ∧ InvT 206885148
  206868157832879215 206869428851043327 ∧
    ((19147674286 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((206885148 : ℕ) : ℝ) ∧ Real.log
      ((206885148 : ℕ) : ℝ) ≤ ((19147674429 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg869
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs870 206483443 206465790416260096 206467060296488469 19145730718 19145730861 206885148
      206868157832879215 206869428851043327 19147674286 19147674429 (by norm_num) I0 L0 H0
      (resEqT_spec chunk870)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 206483443 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg871 : (∀ t : ℝ, 1000000 ≤ t → t < 207292332 → RtT 2 1 1 10 t) ∧ InvT 207292332
  207275659849765004 207276932066697167 ∧
    ((19149640513 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((207292332 : ℕ) : ℝ) ∧ Real.log
      ((207292332 : ℕ) : ℝ) ≤ ((19149640662 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg870
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs871 206885148 206868157832879215 206869428851043327 19147674286 19147674429 207292332
      207275659849765004 207276932066697167 19149640513 19149640662 (by norm_num) I0 L0 H0
      (resEqT_spec chunk871)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 206885148 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg872 : (∀ t : ℝ, 1000000 ≤ t → t < 207696857 → RtT 2 1 1 10 t) ∧ InvT 207696857
  207681805485092707 207683078997916206 ∧
    ((19151590080 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((207696857 : ℕ) : ℝ) ∧ Real.log
      ((207696857 : ℕ) : ℝ) ≤ ((19151590231 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg871
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs872 207292332 207275659849765004 207276932066697167 19149640513 19149640662 207696857
      207681805485092707 207683078997916206 19151590080 19151590231 (by norm_num) I0 L0 H0
      (resEqT_spec chunk872)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 207292332 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg873 : (∀ t : ℝ, 1000000 ≤ t → t < 208106174 → RtT 2 1 1 10 t) ∧ InvT 208106174
  208089409877323834 208090684746044940 ∧
    ((19153558881 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((208106174 : ℕ) : ℝ) ∧ Real.log
      ((208106174 : ℕ) : ℝ) ≤ ((19153559036 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg872
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs873 207696857 207681805485092707 207683078997916206 19151590080 19151590231 208106174
      208089409877323834 208090684746044940 19153558881 19153559036 (by norm_num) I0 L0 H0
      (resEqT_spec chunk873)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 207696857 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg874 : (∀ t : ℝ, 1000000 ≤ t → t < 208509595 → RtT 2 1 1 10 t) ∧ InvT 208509595
  208491673468594193 208492949542165410 ∧
    ((19155495546 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((208509595 : ℕ) : ℝ) ∧ Real.log
      ((208509595 : ℕ) : ℝ) ≤ ((19155495692 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg873
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs874 208106174 208089409877323834 208090684746044940 19153558881 19153559036 208509595
      208491673468594193 208492949542165410 19155495546 19155495692 (by norm_num) I0 L0 H0
      (resEqT_spec chunk874)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 208106174 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg875 : (∀ t : ℝ, 1000000 ≤ t → t < 208912654 → RtT 2 1 1 10 t) ∧ InvT 208912654
  208894916446387016 208896193622433968 ∧
    ((19157426731 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((208912654 : ℕ) : ℝ) ∧ Real.log
      ((208912654 : ℕ) : ℝ) ≤ ((19157426870 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg874
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs875 208509595 208491673468594193 208492949542165410 19155495546 19155495692 208912654
      208894916446387016 208896193622433968 19157426731 19157426870 (by norm_num) I0 L0 H0
      (resEqT_spec chunk875)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 208509595 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg876 : (∀ t : ℝ, 1000000 ≤ t → t < 209313148 → RtT 2 1 1 10 t) ∧ InvT 209313148
  209294387410395369 209295665641070536 ∧
    ((19159341936 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((209313148 : ℕ) : ℝ) ∧ Real.log
      ((209313148 : ℕ) : ℝ) ≤ ((19159342071 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg875
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs876 208912654 208894916446387016 208896193622433968 19157426731 19157426870 209313148
      209294387410395369 209295665641070536 19159341936 19159342071 (by norm_num) I0 L0 H0
      (resEqT_spec chunk876)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 208912654 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg877 : (∀ t : ℝ, 1000000 ≤ t → t < 209721730 → RtT 2 1 1 10 t) ∧ InvT 209721730
  209707004282154206 209708283720993795 ∧
    ((19161292039 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((209721730 : ℕ) : ℝ) ∧ Real.log
      ((209721730 : ℕ) : ℝ) ≤ ((19161292186 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg876
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs877 209313148 209294387410395369 209295665641070536 19159341936 19159342071 209721730
      209707004282154206 209708283720993795 19161292039 19161292186 (by norm_num) I0 L0 H0
      (resEqT_spec chunk877)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 209313148 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg878 : (∀ t : ℝ, 1000000 ≤ t → t < 210126635 → RtT 2 1 1 10 t) ∧ InvT 210126635
  210110694814357689 210111975656504365 ∧
    ((19163220855 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((210126635 : ℕ) : ℝ) ∧ Real.log
      ((210126635 : ℕ) : ℝ) ≤ ((19163221007 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg877
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs878 209721730 209707004282154206 209708283720993795 19161292039 19161292186 210126635
      210110694814357689 210111975656504365 19163220855 19163221007 (by norm_num) I0 L0 H0
      (resEqT_spec chunk878)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 209721730 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg879 : (∀ t : ℝ, 1000000 ≤ t → t < 210531562 → RtT 2 1 1 10 t) ∧ InvT 210531562
  210514560114362500 210515842269083222 ∧
    ((19165146062 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((210531562 : ℕ) : ℝ) ∧ Real.log
      ((210531562 : ℕ) : ℝ) ≤ ((19165146211 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg878
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs879 210126635 210110694814357689 210111975656504365 19163220855 19163221007 210531562
      210514560114362500 210515842269083222 19165146062 19165146211 (by norm_num) I0 L0 H0
      (resEqT_spec chunk879)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 210126635 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg880 : (∀ t : ℝ, 1000000 ≤ t → t < 210939443 → RtT 2 1 1 10 t) ∧ InvT 210939443
  210921916127733004 210923199460285680 ∧
    ((19167081580 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((210939443 : ℕ) : ℝ) ∧ Real.log
      ((210939443 : ℕ) : ℝ) ≤ ((19167081723 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg879
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs880 210531562 210514560114362500 210515842269083222 19165146062 19165146211 210939443
      210921916127733004 210923199460285680 19167081580 19167081723 (by norm_num) I0 L0 H0
      (resEqT_spec chunk880)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 210531562 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg881 : (∀ t : ℝ, 1000000 ≤ t → t < 211342918 → RtT 2 1 1 10 t) ∧ InvT 211342918
  211325651982221104 211326936435992536 ∧
    ((19168992504 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((211342918 : ℕ) : ℝ) ∧ Real.log
      ((211342918 : ℕ) : ℝ) ≤ ((19168992646 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg880
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs881 210939443 210921916127733004 210923199460285680 19167081580 19167081723 211342918
      211325651982221104 211326936435992536 19168992504 19168992646 (by norm_num) I0 L0 H0
      (resEqT_spec chunk881)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 210939443 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg882 : (∀ t : ℝ, 1000000 ≤ t → t < 211751743 → RtT 2 1 1 10 t) ∧ InvT 211751743
  211736022628010924 211737308377232786 ∧
    ((19170925051 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((211751743 : ℕ) : ℝ) ∧ Real.log
      ((211751743 : ℕ) : ℝ) ≤ ((19170925199 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg881
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs882 211342918 211325651982221104 211326936435992536 19168992504 19168992646 211751743
      211736022628010924 211737308377232786 19170925051 19170925199 (by norm_num) I0 L0 H0
      (resEqT_spec chunk882)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 211342918 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg883 : (∀ t : ℝ, 1000000 ≤ t → t < 212157485 → RtT 2 1 1 10 t) ∧ InvT 212157485
  212139705181910920 212140992156636482 ∧
    ((19172839340 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((212157485 : ℕ) : ℝ) ∧ Real.log
      ((212157485 : ℕ) : ℝ) ≤ ((19172839484 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg882
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs883 211751743 211736022628010924 211737308377232786 19170925051 19170925199 212157485
      212139705181910920 212140992156636482 19172839340 19172839484 (by norm_num) I0 L0 H0
      (resEqT_spec chunk883)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 211751743 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg884 : (∀ t : ℝ, 1000000 ≤ t → t < 212567812 → RtT 2 1 1 10 t) ∧ InvT 212567812
  212550560936265413 212551849064541570 ∧
    ((19174771543 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((212567812 : ℕ) : ℝ) ∧ Real.log
      ((212567812 : ℕ) : ℝ) ≤ ((19174771679 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg883
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs884 212157485 212139705181910920 212140992156636482 19172839340 19172839484 212567812
      212550560936265413 212551849064541570 19174771543 19174771679 (by norm_num) I0 L0 H0
      (resEqT_spec chunk884)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 212157485 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg885 : (∀ t : ℝ, 1000000 ≤ t → t < 212971391 → RtT 2 1 1 10 t) ∧ InvT 212971391
  212953940889445300 212955230130501560 ∧
    ((19176668332 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((212971391 : ℕ) : ℝ) ∧ Real.log
      ((212971391 : ℕ) : ℝ) ≤ ((19176668468 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg884
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs885 212567812 212550560936265413 212551849064541570 19174771543 19174771679 212971391
      212953940889445300 212955230130501560 19176668332 19176668468 (by norm_num) I0 L0 H0
      (resEqT_spec chunk885)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 212567812 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg886 : (∀ t : ℝ, 1000000 ≤ t → t < 213372343 → RtT 2 1 1 10 t) ∧ InvT 213372343
  213355155025060847 213356445460708353 ∧
    ((19178549216 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((213372343 : ℕ) : ℝ) ∧ Real.log
      ((213372343 : ℕ) : ℝ) ≤ ((19178549357 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg885
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs886 212971391 212953940889445300 212955230130501560 19176668332 19176668468 213372343
      213355155025060847 213356445460708353 19178549216 19178549357 (by norm_num) I0 L0 H0
      (resEqT_spec chunk886)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 212971391 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg887 : (∀ t : ℝ, 1000000 ≤ t → t < 213774448 → RtT 2 1 1 10 t) ∧ InvT 213774448
  213754720766117613 213756012301100222 ∧
    ((19180431966 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((213774448 : ℕ) : ℝ) ∧ Real.log
      ((213774448 : ℕ) : ℝ) ≤ ((19180432105 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg886
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs887 213372343 213355155025060847 213356445460708353 19178549216 19178549357 213774448
      213754720766117613 213756012301100222 19180431966 19180432105 (by norm_num) I0 L0 H0
      (resEqT_spec chunk887)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 213372343 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg888 : (∀ t : ℝ, 1000000 ≤ t → t < 214149199 → RtT 2 1 1 10 t) ∧ InvT 214149199
  214129599840889543 214130892233305812 ∧
    ((19182183460 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((214149199 : ℕ) : ℝ) ∧ Real.log
      ((214149199 : ℕ) : ℝ) ≤ ((19182183581 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg887
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs888 213774448 213754720766117613 213756012301100222 19180431966 19180432105 214149199
      214129599840889543 214130892233305812 19182183460 19182183581 (by norm_num) I0 L0 H0
      (resEqT_spec chunk888)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 213774448 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg889 : (∀ t : ℝ, 1000000 ≤ t → t < 214515772 → RtT 2 1 1 10 t) ∧ InvT 214515772
  214495381626859739 214496674837702833 ∧
    ((19183893764 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((214515772 : ℕ) : ℝ) ∧ Real.log
      ((214515772 : ℕ) : ℝ) ≤ ((19183893879 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg888
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs889 214149199 214129599840889543 214130892233305812 19182183460 19182183581 214515772
      214495381626859739 214496674837702833 19183893764 19183893879 (by norm_num) I0 L0 H0
      (resEqT_spec chunk889)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 214149199 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg890 : (∀ t : ℝ, 1000000 ≤ t → t < 214915206 → RtT 2 1 1 10 t) ∧ InvT 214915206
  214897379947552163 214898674144837556 ∧
    ((19185754055 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((214915206 : ℕ) : ℝ) ∧ Real.log
      ((214915206 : ℕ) : ℝ) ≤ ((19185754184 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg889
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs890 214515772 214495381626859739 214496674837702833 19183893764 19183893879 214915206
      214897379947552163 214898674144837556 19185754055 19185754184 (by norm_num) I0 L0 H0
      (resEqT_spec chunk890)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 214515772 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg891 : (∀ t : ℝ, 1000000 ≤ t → t < 215318613 → RtT 2 1 1 10 t) ∧ InvT 215318613
  215303504053677551 215304799495844661 ∧
    ((19187629338 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((215318613 : ℕ) : ℝ) ∧ Real.log
      ((215318613 : ℕ) : ℝ) ≤ ((19187629482 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg890
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs891 214915206 214897379947552163 214898674144837556 19185754055 19185754184 215318613
      215303504053677551 215304799495844661 19187629338 19187629482 (by norm_num) I0 L0 H0
      (resEqT_spec chunk891)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 214915206 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg892 : (∀ t : ℝ, 1000000 ≤ t → t < 215723882 → RtT 2 1 1 10 t) ∧ InvT 215723882
  215707192586176210 215708489307728665 ∧
    ((19189509749 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((215723882 : ℕ) : ℝ) ∧ Real.log
      ((215723882 : ℕ) : ℝ) ≤ ((19189509897 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg891
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs892 215318613 215303504053677551 215304799495844661 19187629338 19187629482 215723882
      215707192586176210 215708489307728665 19189509749 19189509897 (by norm_num) I0 L0 H0
      (resEqT_spec chunk892)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 215318613 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg893 : (∀ t : ℝ, 1000000 ≤ t → t < 216130323 → RtT 2 1 1 10 t) ∧ InvT 216130323
  216113569009121195 216114866941609865 ∧
    ((19191392062 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((216130323 : ℕ) : ℝ) ∧ Real.log
      ((216130323 : ℕ) : ℝ) ≤ ((19191392200 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg892
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs893 215723882 215707192586176210 215708489307728665 19189509749 19189509897 216130323
      216113569009121195 216114866941609865 19191392062 19191392200 (by norm_num) I0 L0 H0
      (resEqT_spec chunk893)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 215723882 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg894 : (∀ t : ℝ, 1000000 ≤ t → t < 216534578 → RtT 2 1 1 10 t) ∧ InvT 216534578
  216518104210553665 216519403416300080 ∧
    ((19193260734 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((216534578 : ℕ) : ℝ) ∧ Real.log
      ((216534578 : ℕ) : ℝ) ≤ ((19193260877 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg893
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs894 216130323 216113569009121195 216114866941609865 19191392062 19191392200 216534578
      216518104210553665 216519403416300080 19193260734 19193260877 (by norm_num) I0 L0 H0
      (resEqT_spec chunk894)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 216130323 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg895 : (∀ t : ℝ, 1000000 ≤ t → t < 216938008 → RtT 2 1 1 10 t) ∧ InvT 216938008
  216920126066346427 216921426391823236 ∧
    ((19195122124 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((216938008 : ℕ) : ℝ) ∧ Real.log
      ((216938008 : ℕ) : ℝ) ≤ ((19195122263 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg894
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs895 216534578 216518104210553665 216519403416300080 19193260734 19193260877 216938008
      216920126066346427 216921426391823236 19195122124 19195122263 (by norm_num) I0 L0 H0
      (resEqT_spec chunk895)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 216534578 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg896 : (∀ t : ℝ, 1000000 ≤ t → t < 217339461 → RtT 2 1 1 10 t) ∧ InvT 217339461
  217321841297798320 217323142671294967 ∧
    ((19196970961 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((217339461 : ℕ) : ℝ) ∧ Real.log
      ((217339461 : ℕ) : ℝ) ≤ ((19196971094 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg895
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs896 216938008 216920126066346427 216921426391823236 19195122124 19195122263 217339461
      217321841297798320 217323142671294967 19196970961 19196971094 (by norm_num) I0 L0 H0
      (resEqT_spec chunk896)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 216938008 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg897 : (∀ t : ℝ, 1000000 ≤ t → t < 217741913 → RtT 2 1 1 10 t) ∧ InvT 217741913
  217722807964083099 217724110449762889 ∧
    ((19198820965 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((217741913 : ℕ) : ℝ) ∧ Real.log
      ((217741913 : ℕ) : ℝ) ≤ ((19198821101 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg896
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs897 217339461 217321841297798320 217323142671294967 19196970961 19196971094 217741913
      217722807964083099 217724110449762889 19198820965 19198821101 (by norm_num) I0 L0 H0
      (resEqT_spec chunk897)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 217339461 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg898 : (∀ t : ℝ, 1000000 ≤ t → t < 218136531 → RtT 2 1 1 10 t) ∧ InvT 218136531
  218118129947483379 218119433370347800 ∧
    ((19200631655 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((218136531 : ℕ) : ℝ) ∧ Real.log
      ((218136531 : ℕ) : ℝ) ≤ ((19200631776 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg897
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs898 217741913 217722807964083099 217724110449762889 19198820965 19198821101 218136531
      218118129947483379 218119433370347800 19200631655 19200631776 (by norm_num) I0 L0 H0
      (resEqT_spec chunk898)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 217741913 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg899 : (∀ t : ℝ, 1000000 ≤ t → t < 218544015 → RtT 2 1 1 10 t) ∧ InvT 218544015
  218523877610945061 218525182105721028 ∧
    ((19202497927 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((218544015 : ℕ) : ℝ) ∧ Real.log
      ((218544015 : ℕ) : ℝ) ≤ ((19202498061 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg898
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs899 218136531 218118129947483379 218119433370347800 19200631655 19200631776 218544015
      218523877610945061 218525182105721028 19202497927 19202498061 (by norm_num) I0 L0 H0
      (resEqT_spec chunk899)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 218136531 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg900 : (∀ t : ℝ, 1000000 ≤ t → t < 218934003 → RtT 2 1 1 10 t) ∧ InvT 218934003
  218915069432014089 218916374837023380 ∧
    ((19204280825 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((218934003 : ℕ) : ℝ) ∧ Real.log
      ((218934003 : ℕ) : ℝ) ≤ ((19204280948 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg899
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs900 218544015 218523877610945061 218525182105721028 19202497927 19202498061 218934003
      218915069432014089 218916374837023380 19204280825 19204280948 (by norm_num) I0 L0 H0
      (resEqT_spec chunk900)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 218544015 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg901 : (∀ t : ℝ, 1000000 ≤ t → t < 219341045 → RtT 2 1 1 10 t) ∧ InvT 219341045
  219322219402305157 219323525819486241 ∧
    ((19206138298 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((219341045 : ℕ) : ℝ) ∧ Real.log
      ((219341045 : ℕ) : ℝ) ≤ ((19206138423 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg900
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs901 218934003 218915069432014089 218916374837023380 19204280825 19204280948 219341045
      219322219402305157 219323525819486241 19206138298 19206138423 (by norm_num) I0 L0 H0
      (resEqT_spec chunk901)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 218934003 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg902 : (∀ t : ℝ, 1000000 ≤ t → t < 219737888 → RtT 2 1 1 10 t) ∧ InvT 219737888
  219718229780492086 219719537131414724 ∧
    ((19207945917 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((219737888 : ℕ) : ℝ) ∧ Real.log
      ((219737888 : ℕ) : ℝ) ≤ ((19207946040 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg901
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs902 219341045 219322219402305157 219323525819486241 19206138298 19206138423 219737888
      219718229780492086 219719537131414724 19207945917 19207946040 (by norm_num) I0 L0 H0
      (resEqT_spec chunk902)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 219341045 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg903 : (∀ t : ℝ, 1000000 ≤ t → t < 220090948 → RtT 2 1 1 10 t) ∧ InvT 220090948
  220069230891877135 220070538979882790 ∧
    ((19209551363 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((220090948 : ℕ) : ℝ) ∧ Real.log
      ((220090948 : ℕ) : ℝ) ≤ ((19209551473 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg902
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs903 219737888 219718229780492086 219719537131414724 19207945917 19207946040 220090948
      220069230891877135 220070538979882790 19209551363 19209551473 (by norm_num) I0 L0 H0
      (resEqT_spec chunk903)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 219737888 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg904 : (∀ t : ℝ, 1000000 ≤ t → t < 220412261 → RtT 2 1 1 10 t) ∧ InvT 220412261
  220390426472501394 220391735173057770 ∧
    ((19211010215 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((220412261 : ℕ) : ℝ) ∧ Real.log
      ((220412261 : ℕ) : ℝ) ≤ ((19211010313 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg903
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs904 220090948 220069230891877135 220070538979882790 19209551363 19209551473 220412261
      220390426472501394 220391735173057770 19211010215 19211010313 (by norm_num) I0 L0 H0
      (resEqT_spec chunk904)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 220090948 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg905 : (∀ t : ℝ, 1000000 ≤ t → t < 220717574 → RtT 2 1 1 10 t) ∧ InvT 220717574
  220695853863946831 220697163115909689 ∧
    ((19212394451 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((220717574 : ℕ) : ℝ) ∧ Real.log
      ((220717574 : ℕ) : ℝ) ≤ ((19212394544 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg904
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs905 220412261 220390426472501394 220391735173057770 19211010215 19211010313 220717574
      220695853863946831 220697163115909689 19212394451 19212394544 (by norm_num) I0 L0 H0
      (resEqT_spec chunk905)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 220412261 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg906 : (∀ t : ℝ, 1000000 ≤ t → t < 221001042 → RtT 2 1 1 10 t) ∧ InvT 221001042
  220978170006618010 220979479731406813 ∧
    ((19213677934 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((221001042 : ℕ) : ℝ) ∧ Real.log
      ((221001042 : ℕ) : ℝ) ≤ ((19213678016 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg905
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs906 220717574 220695853863946831 220697163115909689 19212394451 19212394544 221001042
      220978170006618010 220979479731406813 19213677934 19213678016 (by norm_num) I0 L0 H0
      (resEqT_spec chunk906)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 220717574 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg907 : (∀ t : ℝ, 1000000 ≤ t → t < 221314833 → RtT 2 1 1 10 t) ∧ InvT 221314833
  221293746804209428 221295057115074119 ∧
    ((19215096781 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((221314833 : ℕ) : ℝ) ∧ Real.log
      ((221314833 : ℕ) : ℝ) ≤ ((19215096879 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg906
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs907 221001042 220978170006618010 220979479731406813 19213677934 19213678016 221314833
      221293746804209428 221295057115074119 19215096781 19215096879 (by norm_num) I0 L0 H0
      (resEqT_spec chunk907)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 221001042 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg908 : (∀ t : ℝ, 1000000 ≤ t → t < 221637564 → RtT 2 1 1 10 t) ∧ InvT 221637564
  221615938268700175 221617249193484620 ∧
    ((19216553967 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((221637564 : ℕ) : ℝ) ∧ Real.log
      ((221637564 : ℕ) : ℝ) ≤ ((19216554058 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg907
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs908 221314833 221293746804209428 221295057115074119 19215096781 19215096879 221637564
      221615938268700175 221617249193484620 19216553967 19216554058 (by norm_num) I0 L0 H0
      (resEqT_spec chunk908)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 221314833 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg909 : (∀ t : ℝ, 1000000 ≤ t → t < 221947309 → RtT 2 1 1 10 t) ∧ InvT 221947309
  221926085266717444 221927396756560872 ∧
    ((19217950519 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((221947309 : ℕ) : ℝ) ∧ Real.log
      ((221947309 : ℕ) : ℝ) ≤ ((19217950609 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg908
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs909 221637564 221615938268700175 221617249193484620 19216553967 19216554058 221947309
      221926085266717444 221927396756560872 19217950519 19217950609 (by norm_num) I0 L0 H0
      (resEqT_spec chunk909)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 221637564 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg910 : (∀ t : ℝ, 1000000 ≤ t → t < 222313277 → RtT 2 1 1 10 t) ∧ InvT 222313277
  222293009695604929 222294321981165444 ∧
    ((19219598047 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((222313277 : ℕ) : ℝ) ∧ Real.log
      ((222313277 : ℕ) : ℝ) ≤ ((19219598157 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg909
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs910 221947309 221926085266717444 221927396756560872 19217950519 19217950609 222313277
      222293009695604929 222294321981165444 19219598047 19219598157 (by norm_num) I0 L0 H0
      (resEqT_spec chunk910)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 221947309 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg911 : (∀ t : ℝ, 1000000 ≤ t → t < 222679834 → RtT 2 1 1 10 t) ∧ InvT 222679834
  222660715272012422 222662028350406419 ∧
    ((19221245522 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((222679834 : ℕ) : ℝ) ∧ Real.log
      ((222679834 : ℕ) : ℝ) ≤ ((19221245632 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg910
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs911 222313277 222293009695604929 222294321981165444 19219598047 19219598157 222679834
      222660715272012422 222662028350406419 19221245522 19221245632 (by norm_num) I0 L0 H0
      (resEqT_spec chunk911)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 222313277 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg912 : (∀ t : ℝ, 1000000 ≤ t → t < 223074393 → RtT 2 1 1 10 t) ∧ InvT 223074393
  223054941563330054 223056255553179756 ∧
    ((19223015814 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((223074393 : ℕ) : ℝ) ∧ Real.log
      ((223074393 : ℕ) : ℝ) ≤ ((19223015933 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg911
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs912 222679834 222660715272012422 222662028350406419 19221245522 19221245632 223074393
      223054941563330054 223056255553179756 19223015814 19223015933 (by norm_num) I0 L0 H0
      (resEqT_spec chunk912)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 222679834 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg913 : (∀ t : ℝ, 1000000 ≤ t → t < 223476467 → RtT 2 1 1 10 t) ∧ InvT 223476467
  223459912069105306 223461227150910045 ∧
    ((19224816608 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((223476467 : ℕ) : ℝ) ∧ Real.log
      ((223476467 : ℕ) : ℝ) ≤ ((19224816739 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg912
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs913 223074393 223054941563330054 223056255553179756 19223015814 19223015933 223476467
      223459912069105306 223461227150910045 19224816608 19224816739 (by norm_num) I0 L0 H0
      (resEqT_spec chunk913)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 223074393 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg914 : (∀ t : ℝ, 1000000 ≤ t → t < 223886327 → RtT 2 1 1 10 t) ∧ InvT 223886327
  223869650136274344 223870966568248317 ∧
    ((19226648941 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((223886327 : ℕ) : ℝ) ∧ Real.log
      ((223886327 : ℕ) : ℝ) ≤ ((19226649085 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg913
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs914 223476467 223459912069105306 223461227150910045 19224816608 19224816739 223886327
      223869650136274344 223870966568248317 19226648941 19226649085 (by norm_num) I0 L0 H0
      (resEqT_spec chunk914)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 223476467 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg915 : (∀ t : ℝ, 1000000 ≤ t → t < 224295265 → RtT 2 1 1 10 t) ∧ InvT 224295265
  224278427579885929 224279745192232410 ∧
    ((19228473821 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((224295265 : ℕ) : ℝ) ∧ Real.log
      ((224295265 : ℕ) : ℝ) ≤ ((19228473960 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg914
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs915 223886327 223869650136274344 223870966568248317 19226648941 19226649085 224295265
      224278427579885929 224279745192232410 19228473821 19228473960 (by norm_num) I0 L0 H0
      (resEqT_spec chunk915)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 223886327 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg916 : (∀ t : ℝ, 1000000 ≤ t → t < 224696742 → RtT 2 1 1 10 t) ∧ InvT 224696742
  224679782238536779 224681101139588644 ∧
    ((19230262169 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((224696742 : ℕ) : ℝ) ∧ Real.log
      ((224696742 : ℕ) : ℝ) ≤ ((19230262305 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg915
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs916 224295265 224278427579885929 224279745192232410 19228473821 19228473960 224696742
      224679782238536779 224681101139588644 19230262169 19230262305 (by norm_num) I0 L0 H0
      (resEqT_spec chunk916)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 224295265 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg917 : (∀ t : ℝ, 1000000 ≤ t → t < 225097525 → RtT 2 1 1 10 t) ∧ InvT 225097525
  225080674329944055 225081994397047399 ∧
    ((19232044242 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((225097525 : ℕ) : ℝ) ∧ Real.log
      ((225097525 : ℕ) : ℝ) ≤ ((19232044375 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg916
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs917 224696742 224679782238536779 224681101139588644 19230262169 19230262305 225097525
      225080674329944055 225081994397047399 19232044242 19232044375 (by norm_num) I0 L0 H0
      (resEqT_spec chunk917)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 224696742 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg918 : (∀ t : ℝ, 1000000 ≤ t → t < 225498153 → RtT 2 1 1 10 t) ∧ InvT 225498153
  225478295443866937 225479616599265897 ∧
    ((19233822460 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((225498153 : ℕ) : ℝ) ∧ Real.log
      ((225498153 : ℕ) : ℝ) ≤ ((19233822592 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg917
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs918 225097525 225080674329944055 225081994397047399 19232044242 19232044375 225498153
      225478295443866937 225479616599265897 19233822460 19233822592 (by norm_num) I0 L0 H0
      (resEqT_spec chunk918)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 225097525 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg919 : (∀ t : ℝ, 1000000 ≤ t → t < 225897490 → RtT 2 1 1 10 t) ∧ InvT 225897490
  225878627010227935 225879949088933512 ∧
    ((19235591807 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((225897490 : ℕ) : ℝ) ∧ Real.log
      ((225897490 : ℕ) : ℝ) ≤ ((19235591931 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg918
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs919 225498153 225478295443866937 225479616599265897 19233822460 19233822592 225897490
      225878627010227935 225879949088933512 19235591807 19235591931 (by norm_num) I0 L0 H0
      (resEqT_spec chunk919)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 225498153 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg920 : (∀ t : ℝ, 1000000 ≤ t → t < 226303002 → RtT 2 1 1 10 t) ∧ InvT 226303002
  226284054713206641 226285377844520494 ∧
    ((19237385311 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((226303002 : ℕ) : ℝ) ∧ Real.log
      ((226303002 : ℕ) : ℝ) ≤ ((19237385440 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg919
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs920 225897490 225878627010227935 225879949088933512 19235591807 19235591931 226303002
      226284054713206641 226285377844520494 19237385311 19237385440 (by norm_num) I0 L0 H0
      (resEqT_spec chunk920)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 225897490 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg921 : (∀ t : ℝ, 1000000 ≤ t → t < 226704857 → RtT 2 1 1 10 t) ∧ InvT 226704857
  226686307257316712 226687631420889993 ∧
    ((19239159477 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((226704857 : ℕ) : ℝ) ∧ Real.log
      ((226704857 : ℕ) : ℝ) ≤ ((19239159602 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg920
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs921 226303002 226284054713206641 226285377844520494 19237385311 19237385440 226704857
      226686307257316712 226687631420889993 19239159477 19239159602 (by norm_num) I0 L0 H0
      (resEqT_spec chunk921)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 226303002 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg922 : (∀ t : ℝ, 1000000 ≤ t → t < 227108807 → RtT 2 1 1 10 t) ∧ InvT 227108807
  227090828751987768 227092154018469177 ∧
    ((19240939720 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((227108807 : ℕ) : ℝ) ∧ Real.log
      ((227108807 : ℕ) : ℝ) ≤ ((19240939851 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg921
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs922 226704857 226686307257316712 226687631420889993 19239159477 19239159602 227108807
      227090828751987768 227092154018469177 19240939720 19240939851 (by norm_num) I0 L0 H0
      (resEqT_spec chunk922)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 226704857 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg923 : (∀ t : ℝ, 1000000 ≤ t → t < 227520493 → RtT 2 1 1 10 t) ∧ InvT 227520493
  227502776818693674 227504103262142824 ∧
    ((19242750807 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((227520493 : ℕ) : ℝ) ∧ Real.log
      ((227520493 : ℕ) : ℝ) ≤ ((19242750938 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg922
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs923 227108807 227090828751987768 227092154018469177 19240939720 19240939851 227520493
      227502776818693674 227504103262142824 19242750807 19242750938 (by norm_num) I0 L0 H0
      (resEqT_spec chunk923)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 227108807 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg924 : (∀ t : ℝ, 1000000 ≤ t → t < 227922480 → RtT 2 1 1 10 t) ∧ InvT 227922480
  227901446780846401 227902774148573354 ∧
    ((19244516067 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((227922480 : ℕ) : ℝ) ∧ Real.log
      ((227922480 : ℕ) : ℝ) ≤ ((19244516191 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg923
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs924 227520493 227502776818693674 227504103262142824 19242750807 19242750938 227922480
      227901446780846401 227902774148573354 19244516067 19244516191 (by norm_num) I0 L0 H0
      (resEqT_spec chunk924)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 227520493 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg925 : (∀ t : ℝ, 1000000 ≤ t → t < 228266029 → RtT 2 1 1 10 t) ∧ InvT 228266029
  228245628900501110 228246956949641475 ∧
    ((19246022251 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((228266029 : ℕ) : ℝ) ∧ Real.log
      ((228266029 : ℕ) : ℝ) ≤ ((19246022349 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg924
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs925 227922480 227901446780846401 227902774148573354 19244516067 19244516191 228266029
      228245628900501110 228246956949641475 19246022251 19246022349 (by norm_num) I0 L0 H0
      (resEqT_spec chunk925)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 227922480 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg926 : (∀ t : ℝ, 1000000 ≤ t → t < 228638652 → RtT 2 1 1 10 t) ∧ InvT 228638652
  228618516798951578 228619845639516865 ∧
    ((19247653327 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((228638652 : ℕ) : ℝ) ∧ Real.log
      ((228638652 : ℕ) : ℝ) ≤ ((19247653429 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg925
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs926 228266029 228245628900501110 228246956949641475 19246022251 19246022349 228638652
      228618516798951578 228619845639516865 19247653327 19247653429 (by norm_num) I0 L0 H0
      (resEqT_spec chunk926)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 228266029 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg927 : (∀ t : ℝ, 1000000 ≤ t → t < 229041164 → RtT 2 1 1 10 t) ∧ InvT 229041164
  229022408296770132 229023738112253471 ∧
    ((19249412241 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((229041164 : ℕ) : ℝ) ∧ Real.log
      ((229041164 : ℕ) : ℝ) ≤ ((19249412363 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg926
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs927 228638652 228618516798951578 228619845639516865 19247653327 19247653429 229041164
      229022408296770132 229023738112253471 19249412241 19249412363 (by norm_num) I0 L0 H0
      (resEqT_spec chunk927)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 228638652 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg928 : (∀ t : ℝ, 1000000 ≤ t → t < 229443675 → RtT 2 1 1 10 t) ∧ InvT 229443675
  229422602147430287 229423932884029458 ∧
    ((19251168071 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((229443675 : ℕ) : ℝ) ∧ Real.log
      ((229443675 : ℕ) : ℝ) ≤ ((19251168191 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg927
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs928 229041164 229022408296770132 229023738112253471 19249412241 19249412363 229443675
      229422602147430287 229423932884029458 19251168071 19251168191 (by norm_num) I0 L0 H0
      (resEqT_spec chunk928)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 229041164 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg929 : (∀ t : ℝ, 1000000 ≤ t → t < 229808426 → RtT 2 1 1 10 t) ∧ InvT 229808426
  229788350601896729 229789682095282806 ∧
    ((19252756535 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((229808426 : ℕ) : ℝ) ∧ Real.log
      ((229808426 : ℕ) : ℝ) ≤ ((19252756643 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg928
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs929 229443675 229422602147430287 229423932884029458 19251168071 19251168191 229808426
      229788350601896729 229789682095282806 19252756535 19252756643 (by norm_num) I0 L0 H0
      (resEqT_spec chunk929)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 229443675 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg930 : (∀ t : ℝ, 1000000 ≤ t → t < 230219016 → RtT 2 1 1 10 t) ∧ InvT 230219016
  230199203752299989 230200536204490084 ∧
    ((19254541592 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((230219016 : ℕ) : ℝ) ∧ Real.log
      ((230219016 : ℕ) : ℝ) ≤ ((19254541718 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg929
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs930 229808426 229788350601896729 229789682095282806 19252756535 19252756643 230219016
      230199203752299989 230200536204490084 19254541592 19254541718 (by norm_num) I0 L0 H0
      (resEqT_spec chunk930)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 229808426 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg931 : (∀ t : ℝ, 1000000 ≤ t → t < 230624041 → RtT 2 1 1 10 t) ∧ InvT 230624041
  230604761020085164 230606094401254113 ∧
    ((19256299355 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((230624041 : ℕ) : ℝ) ∧ Real.log
      ((230624041 : ℕ) : ℝ) ≤ ((19256299475 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg930
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs931 230219016 230199203752299989 230200536204490084 19254541592 19254541718 230624041
      230604761020085164 230606094401254113 19256299355 19256299475 (by norm_num) I0 L0 H0
      (resEqT_spec chunk931)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 230219016 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg932 : (∀ t : ℝ, 1000000 ≤ t → t < 231029449 → RtT 2 1 1 10 t) ∧ InvT 231029449
  231011529775634435 231012864283102608 ∧
    ((19258055683 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((231029449 : ℕ) : ℝ) ∧ Real.log
      ((231029449 : ℕ) : ℝ) ≤ ((19258055810 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg931
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs932 230624041 230604761020085164 230606094401254113 19256299355 19256299475 231029449
      231011529775634435 231012864283102608 19258055683 19258055810 (by norm_num) I0 L0 H0
      (resEqT_spec chunk932)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 230624041 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg933 : (∀ t : ℝ, 1000000 ≤ t → t < 231433391 → RtT 2 1 1 10 t) ∧ InvT 231433391
  231416871935389041 231418207594954481 ∧
    ((19259802599 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((231433391 : ℕ) : ℝ) ∧ Real.log
      ((231433391 : ℕ) : ℝ) ≤ ((19259802724 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg932
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs933 231029449 231011529775634435 231012864283102608 19258055683 19258055810 231433391
      231416871935389041 231418207594954481 19259802599 19259802724 (by norm_num) I0 L0 H0
      (resEqT_spec chunk933)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 231029449 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg934 : (∀ t : ℝ, 1000000 ≤ t → t < 231844131 → RtT 2 1 1 10 t) ∧ InvT 231844131
  231825833527588575 231827170404709808 ∧
    ((19261575789 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((231844131 : ℕ) : ℝ) ∧ Real.log
      ((231844131 : ℕ) : ℝ) ≤ ((19261575919 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg933
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs934 231433391 231416871935389041 231418207594954481 19259802599 19259802724 231844131
      231825833527588575 231827170404709808 19261575789 19261575919 (by norm_num) I0 L0 H0
      (resEqT_spec chunk934)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 231433391 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg935 : (∀ t : ℝ, 1000000 ≤ t → t < 232256662 → RtT 2 1 1 10 t) ∧ InvT 232256662
  232238569710458796 232239907779879638 ∧
    ((19263353551 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((232256662 : ℕ) : ℝ) ∧ Real.log
      ((232256662 : ℕ) : ℝ) ≤ ((19263353687 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg934
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs935 231844131 231825833527588575 231827170404709808 19261575789 19261575919 232256662
      232238569710458796 232239907779879638 19263353551 19263353687 (by norm_num) I0 L0 H0
      (resEqT_spec chunk935)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 231844131 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg936 : (∀ t : ℝ, 1000000 ≤ t → t < 232664723 → RtT 2 1 1 10 t) ∧ InvT 232664723
  232645160052091582 232646499182809072 ∧
    ((19265108959 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((232664723 : ℕ) : ℝ) ∧ Real.log
      ((232664723 : ℕ) : ℝ) ≤ ((19265109080 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg935
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs936 232256662 232238569710458796 232239907779879638 19263353551 19263353687 232664723
      232645160052091582 232646499182809072 19265108959 19265109080 (by norm_num) I0 L0 H0
      (resEqT_spec chunk936)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 232256662 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg937 : (∀ t : ℝ, 1000000 ≤ t → t < 233067734 → RtT 2 1 1 10 t) ∧ InvT 233067734
  233048685290393950 233050025493381141 ∧
    ((19266839613 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((233067734 : ℕ) : ℝ) ∧ Real.log
      ((233067734 : ℕ) : ℝ) ≤ ((19266839737 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg936
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs937 232664723 232645160052091582 232646499182809072 19265108959 19265109080 233067734
      233048685290393950 233050025493381141 19266839613 19266839737 (by norm_num) I0 L0 H0
      (resEqT_spec chunk937)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 232664723 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg938 : (∀ t : ℝ, 1000000 ≤ t → t < 233472054 → RtT 2 1 1 10 t) ∧ InvT 233472054
  233450185298899198 233451526412455693 ∧
    ((19268572888 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((233472054 : ℕ) : ℝ) ∧ Real.log
      ((233472054 : ℕ) : ℝ) ≤ ((19268573004 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg937
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs938 233067734 233048685290393950 233050025493381141 19266839613 19266839737 233472054
      233450185298899198 233451526412455693 19268572888 19268573004 (by norm_num) I0 L0 H0
      (resEqT_spec chunk938)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 233067734 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg939 : (∀ t : ℝ, 1000000 ≤ t → t < 233833589 → RtT 2 1 1 10 t) ∧ InvT 233833589
  233810810693125281 233812152535451838 ∧
    ((19270120210 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((233833589 : ℕ) : ℝ) ∧ Real.log
      ((233833589 : ℕ) : ℝ) ≤ ((19270120312 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg938
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs939 233472054 233450185298899198 233451526412455693 19268572888 19268573004 233833589
      233810810693125281 233812152535451838 19270120210 19270120312 (by norm_num) I0 L0 H0
      (resEqT_spec chunk939)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 233472054 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg940 : (∀ t : ℝ, 1000000 ≤ t → t < 234103800 → RtT 2 1 1 10 t) ∧ InvT 234103800
  234080022172130415 234081364419412718 ∧
    ((19271275128 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((234103800 : ℕ) : ℝ) ∧ Real.log
      ((234103800 : ℕ) : ℝ) ≤ ((19271275205 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg939
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs940 233833589 233810810693125281 233812152535451838 19270120210 19270120312 234103800
      234080022172130415 234081364419412718 19271275128 19271275205 (by norm_num) I0 L0 H0
      (resEqT_spec chunk940)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 233833589 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg941 : (∀ t : ℝ, 1000000 ≤ t → t < 234383703 → RtT 2 1 1 10 t) ∧ InvT 234383703
  234359521901086456 234360864583472399 ∧
    ((19272470045 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((234383703 : ℕ) : ℝ) ∧ Real.log
      ((234383703 : ℕ) : ℝ) ≤ ((19272470125 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg940
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs941 234103800 234080022172130415 234081364419412718 19271275128 19271275205 234383703
      234359521901086456 234360864583472399 19272470045 19272470125 (by norm_num) I0 L0 H0
      (resEqT_spec chunk941)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 234103800 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg942 : (∀ t : ℝ, 1000000 ≤ t → t < 234641824 → RtT 2 1 1 10 t) ∧ InvT 234641824
  234617683826237119 234619026878231877 ∧
    ((19273570719 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((234641824 : ℕ) : ℝ) ∧ Real.log
      ((234641824 : ℕ) : ℝ) ≤ ((19273570793 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg941
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs942 234383703 234359521901086456 234360864583472399 19272470045 19272470125 234641824
      234617683826237119 234619026878231877 19273570719 19273570793 (by norm_num) I0 L0 H0
      (resEqT_spec chunk942)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 234383703 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg943 : (∀ t : ℝ, 1000000 ≤ t → t < 234951908 → RtT 2 1 1 10 t) ∧ InvT 234951908
  234929810427931952 234931154024319128 ∧
    ((19274891360 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((234951908 : ℕ) : ℝ) ∧ Real.log
      ((234951908 : ℕ) : ℝ) ≤ ((19274891449 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg942
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs943 234641824 234617683826237119 234619026878231877 19273570719 19273570793 234951908
      234929810427931952 234931154024319128 19274891360 19274891449 (by norm_num) I0 L0 H0
      (resEqT_spec chunk943)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 234641824 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg944 : (∀ t : ℝ, 1000000 ≤ t → t < 235322968 → RtT 2 1 1 10 t) ∧ InvT 235322968
  235303122179989978 235304466544147336 ∧
    ((19276469411 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((235322968 : ℕ) : ℝ) ∧ Real.log
      ((235322968 : ℕ) : ℝ) ≤ ((19276469512 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg943
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs944 234951908 234929810427931952 234931154024319128 19274891360 19274891449 235322968
      235303122179989978 235304466544147336 19276469411 19276469512 (by norm_num) I0 L0 H0
      (resEqT_spec chunk944)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 234951908 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg945 : (∀ t : ℝ, 1000000 ≤ t → t < 235730150 → RtT 2 1 1 10 t) ∧ InvT 235730150
  235709044478544867 235710389803864733 ∧
    ((19278198216 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((235730150 : ℕ) : ℝ) ∧ Real.log
      ((235730150 : ℕ) : ℝ) ≤ ((19278198336 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg944
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs945 235322968 235303122179989978 235304466544147336 19276469411 19276469512 235730150
      235709044478544867 235710389803864733 19278198216 19278198336 (by norm_num) I0 L0 H0
      (resEqT_spec chunk945)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 235322968 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg946 : (∀ t : ℝ, 1000000 ≤ t → t < 236105709 → RtT 2 1 1 10 t) ∧ InvT 236105709
  236084579639216807 236085925741498501 ∧
    ((19279790131 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((236105709 : ℕ) : ℝ) ∧ Real.log
      ((236105709 : ℕ) : ℝ) ≤ ((19279790235 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg945
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs946 235730150 235709044478544867 235710389803864733 19278198216 19278198336 236105709
      236084579639216807 236085925741498501 19279790131 19279790235 (by norm_num) I0 L0 H0
      (resEqT_spec chunk946)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 235730150 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg947 : (∀ t : ℝ, 1000000 ≤ t → t < 236514677 → RtT 2 1 1 10 t) ∧ InvT 236514677
  236493174725301858 236494521772474122 ∧
    ((19281520765 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((236514677 : ℕ) : ℝ) ∧ Real.log
      ((236514677 : ℕ) : ℝ) ≤ ((19281520884 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg946
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs947 236105709 236084579639216807 236085925741498501 19279790131 19279790235 236514677
      236493174725301858 236494521772474122 19281520765 19281520884 (by norm_num) I0 L0 H0
      (resEqT_spec chunk947)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 236105709 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg948 : (∀ t : ℝ, 1000000 ≤ t → t < 236923797 → RtT 2 1 1 10 t) ∧ InvT 236923797
  236903889050308688 236905237020731335 ∧
    ((19283249056 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((236923797 : ℕ) : ℝ) ∧ Real.log
      ((236923797 : ℕ) : ℝ) ≤ ((19283249176 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg947
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs948 236514677 236493174725301858 236494521772474122 19281520765 19281520884 236923797
      236903889050308688 236905237020731335 19283249056 19283249176 (by norm_num) I0 L0 H0
      (resEqT_spec chunk948)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 236514677 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg949 : (∀ t : ℝ, 1000000 ≤ t → t < 237335731 → RtT 2 1 1 10 t) ∧ InvT 237335731
  237317243519375923 237318592587711436 ∧
    ((19284986220 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((237335731 : ℕ) : ℝ) ∧ Real.log
      ((237335731 : ℕ) : ℝ) ≤ ((19284986346 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg948
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs949 236923797 236903889050308688 236905237020731335 19283249056 19283249176 237335731
      237317243519375923 237318592587711436 19284986220 19284986346 (by norm_num) I0 L0 H0
      (resEqT_spec chunk949)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 236923797 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg950 : (∀ t : ℝ, 1000000 ≤ t → t < 237739948 → RtT 2 1 1 10 t) ∧ InvT 237739948
  237722804805335590 237724155032853295 ∧
    ((19286687918 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((237739948 : ℕ) : ℝ) ∧ Real.log
      ((237739948 : ℕ) : ℝ) ≤ ((19286688043 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg949
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs950 237335731 237317243519375923 237318592587711436 19284986220 19284986346 237739948
      237722804805335590 237724155032853295 19286687918 19286688043 (by norm_num) I0 L0 H0
      (resEqT_spec chunk950)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 237335731 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg951 : (∀ t : ℝ, 1000000 ≤ t → t < 238150480 → RtT 2 1 1 10 t) ∧ InvT 238150480
  238135229899463835 238136581406174256 ∧
    ((19288413234 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((238150480 : ℕ) : ℝ) ∧ Real.log
      ((238150480 : ℕ) : ℝ) ≤ ((19288413368 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg950
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs951 237739948 237722804805335590 237724155032853295 19286687918 19286688043 238150480
      238135229899463835 238136581406174256 19288413234 19288413368 (by norm_num) I0 L0 H0
      (resEqT_spec chunk951)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 237739948 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg952 : (∀ t : ℝ, 1000000 ≤ t → t < 238550820 → RtT 2 1 1 10 t) ∧ InvT 238550820
  238536079196718315 238537431997982570 ∧
    ((19290092861 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((238550820 : ℕ) : ℝ) ∧ Real.log
      ((238550820 : ℕ) : ℝ) ≤ ((19290092991 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg951
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs952 238150480 238135229899463835 238136581406174256 19288413234 19288413368 238550820
      238536079196718315 238537431997982570 19290092861 19290092991 (by norm_num) I0 L0 H0
      (resEqT_spec chunk952)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 238150480 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg953 : (∀ t : ℝ, 1000000 ≤ t → t < 238954782 → RtT 2 1 1 10 t) ∧ InvT 238954782
  238939915034590938 238941269102780776 ∧
    ((19291784829 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((238954782 : ℕ) : ℝ) ∧ Real.log
      ((238954782 : ℕ) : ℝ) ≤ ((19291784961 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg952
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs953 238550820 238536079196718315 238537431997982570 19290092861 19290092991 238954782
      238939915034590938 238941269102780776 19291784829 19291784961 (by norm_num) I0 L0 H0
      (resEqT_spec chunk953)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 238550820 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg954 : (∀ t : ℝ, 1000000 ≤ t → t < 239359968 → RtT 2 1 1 10 t) ∧ InvT 239359968
  239343014613065530 239344369994315973 ∧
    ((19293479054 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((239359968 : ℕ) : ℝ) ∧ Real.log
      ((239359968 : ℕ) : ℝ) ≤ ((19293479188 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg953
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs954 238954782 238939915034590938 238941269102780776 19291784829 19291784961 239359968
      239343014613065530 239344369994315973 19293479054 19293479188 (by norm_num) I0 L0 H0
      (resEqT_spec chunk954)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 238954782 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg955 : (∀ t : ℝ, 1000000 ≤ t → t < 239760388 → RtT 2 1 1 10 t) ∧ InvT 239760388
  239744026961472912 239745383632539599 ∧
    ((19295150533 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((239760388 : ℕ) : ℝ) ∧ Real.log
      ((239760388 : ℕ) : ℝ) ≤ ((19295150665 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg954
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs955 239359968 239343014613065530 239344369994315973 19293479054 19293479188 239760388
      239744026961472912 239745383632539599 19295150533 19295150665 (by norm_num) I0 L0 H0
      (resEqT_spec chunk955)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 239359968 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg956 : (∀ t : ℝ, 1000000 ≤ t → t < 240168542 → RtT 2 1 1 10 t) ∧ InvT 240168542
  240152580499021649 240153938505824690 ∧
    ((19296851425 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((240168542 : ℕ) : ℝ) ∧ Real.log
      ((240168542 : ℕ) : ℝ) ≤ ((19296851559 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg955
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs956 239760388 239744026961472912 239745383632539599 19295150533 19295150665 240168542
      240152580499021649 240153938505824690 19296851425 19296851559 (by norm_num) I0 L0 H0
      (resEqT_spec chunk956)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 239760388 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg957 : (∀ t : ℝ, 1000000 ≤ t → t < 240573366 → RtT 2 1 1 10 t) ∧ InvT 240573366
  240560475190166648 240561834431483564 ∧
    ((19298535595 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((240573366 : ℕ) : ℝ) ∧ Real.log
      ((240573366 : ℕ) : ℝ) ≤ ((19298535720 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg956
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs957 240168542 240152580499021649 240153938505824690 19296851425 19296851559 240573366
      240560475190166648 240561834431483564 19298535595 19298535720 (by norm_num) I0 L0 H0
      (resEqT_spec chunk957)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 240168542 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg958 : (∀ t : ℝ, 1000000 ≤ t → t < 240978700 → RtT 2 1 1 10 t) ∧ InvT 240978700
  240966745825439293 240968106144987832 ∧
    ((19300219046 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((240978700 : ℕ) : ℝ) ∧ Real.log
      ((240978700 : ℕ) : ℝ) ≤ ((19300219166 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg957
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs958 240573366 240560475190166648 240561834431483564 19298535595 19298535720 240978700
      240966745825439293 240968106144987832 19300219046 19300219166 (by norm_num) I0 L0 H0
      (resEqT_spec chunk958)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 240573366 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg959 : (∀ t : ℝ, 1000000 ≤ t → t < 241384882 → RtT 2 1 1 10 t) ∧ InvT 241384882
  241371700835820455 241373062261697530 ∧
    ((19301903177 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((241384882 : ℕ) : ℝ) ∧ Real.log
      ((241384882 : ℕ) : ℝ) ≤ ((19301903298 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg958
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs959 240978700 240966745825439293 240968106144987832 19300219046 19300219166 241384882
      241371700835820455 241373062261697530 19301903177 19301903298 (by norm_num) I0 L0 H0
      (resEqT_spec chunk959)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 240978700 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
