/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0960
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0965
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0966
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From0967
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0972
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0977
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0982
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0987
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0992
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0997
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1002
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1007
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1011
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1012
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1013
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1015
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1019
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1020
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1022
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1027
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1032
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1033
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1034
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1035
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1036
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1037
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1038
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1039
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1044
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1049
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1054
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1059
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1064
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1069
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1070
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1071
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1075
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1077
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage07

/-! Sieve estimates for checkpoints 960 through 1079. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg960 : (∀ t : ℝ, 1000000 ≤ t → t < 241791258 → RtT 2 1 1 10 t) ∧ InvT 241791258
  241778042335012004 241779404944047255 ∧
    ((19303585279 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((241791258 : ℕ) : ℝ) ∧ Real.log
      ((241791258 : ℕ) : ℝ) ≤ ((19303585405 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg959
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs960 241384882 241371700835820455 241373062261697530 19301903177 19301903298 241791258
      241778042335012004 241779404944047255 19303585279 19303585405 (by norm_num) I0 L0 H0
      (resEqT_spec chunk960)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 241384882 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg961 : (∀ t : ℝ, 1000000 ≤ t → t < 242194128 → RtT 2 1 1 10 t) ∧ InvT 242194128
  242180403761197734 242181767611178385 ∧
    ((19305250082 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((242194128 : ℕ) : ℝ) ∧ Real.log
      ((242194128 : ℕ) : ℝ) ≤ ((19305250209 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg960
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs961 241791258 241778042335012004 241779404944047255 19303585279 19303585405 242194128
      242180403761197734 242181767611178385 19305250082 19305250209 (by norm_num) I0 L0 H0
      (resEqT_spec chunk961)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 241791258 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg962 : (∀ t : ℝ, 1000000 ≤ t → t < 242603524 → RtT 2 1 1 10 t) ∧ InvT 242603524
  242587066731843453 242588431901395592 ∧
    ((19306939016 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((242603524 : ℕ) : ℝ) ∧ Real.log
      ((242603524 : ℕ) : ℝ) ≤ ((19306939148 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg961
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs962 242194128 242180403761197734 242181767611178385 19305250082 19305250209 242603524
      242587066731843453 242588431901395592 19306939016 19306939148 (by norm_num) I0 L0 H0
      (resEqT_spec chunk962)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 242194128 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg963 : (∀ t : ℝ, 1000000 ≤ t → t < 243008529 → RtT 2 1 1 10 t) ∧ InvT 243008529
  242991119985243642 242992486319917671 ∧
    ((19308607039 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((243008529 : ℕ) : ℝ) ∧ Real.log
      ((243008529 : ℕ) : ℝ) ≤ ((19308607162 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg962
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs963 242603524 242587066731843453 242588431901395592 19306939016 19306939148 243008529
      242991119985243642 242992486319917671 19308607039 19308607162 (by norm_num) I0 L0 H0
      (resEqT_spec chunk963)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 242603524 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg964 : (∀ t : ℝ, 1000000 ≤ t → t < 243420270 → RtT 2 1 1 10 t) ∧ InvT 243420270
  243402526593660931 243403894133737095 ∧
    ((19310299950 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((243420270 : ℕ) : ℝ) ∧ Real.log
      ((243420270 : ℕ) : ℝ) ≤ ((19310300076 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg963
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs964 243008529 242991119985243642 242992486319917671 19308607039 19308607162 243420270
      243402526593660931 243403894133737095 19310299950 19310300076 (by norm_num) I0 L0 H0
      (resEqT_spec chunk964)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 243008529 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg965 : (∀ t : ℝ, 1000000 ≤ t → t < 243827952 → RtT 2 1 1 10 t) ∧ InvT 243827952
  243808619883991349 243809988561426068 ∧
    ((19311973354 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((243827952 : ℕ) : ℝ) ∧ Real.log
      ((243827952 : ℕ) : ℝ) ≤ ((19311973479 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg964
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs965 243420270 243402526593660931 243403894133737095 19310299950 19310300076 243827952
      243808619883991349 243809988561426068 19311973354 19311973479 (by norm_num) I0 L0 H0
      (resEqT_spec chunk965)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 243420270 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg966 : (∀ t : ℝ, 1000000 ≤ t → t < 244239649 → RtT 2 1 1 10 t) ∧ InvT 244239649
  244219924380208613 244221294120880864 ∧
    ((19313660410 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((244239649 : ℕ) : ℝ) ∧ Real.log
      ((244239649 : ℕ) : ℝ) ≤ ((19313660529 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg965
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs966 243827952 243808619883991349 243809988561426068 19311973354 19311973479 244239649
      244219924380208613 244221294120880864 19313660410 19313660529 (by norm_num) I0 L0 H0
      (resEqT_spec chunk966)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 243827952 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg967 : (∀ t : ℝ, 1000000 ≤ t → t < 244642400 → RtT 2 1 1 10 t) ∧ InvT 244642400
  244623770401920935 244625141188424909 ∧
    ((19315308051 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((244642400 : ℕ) : ℝ) ∧ Real.log
      ((244642400 : ℕ) : ℝ) ≤ ((19315308168 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg966
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs967 244239649 244219924380208613 244221294120880864 19313660410 19313660529 244642400
      244623770401920935 244625141188424909 19315308051 19315308168 (by norm_num) I0 L0 H0
      (resEqT_spec chunk967)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 244239649 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg968 : (∀ t : ℝ, 1000000 ≤ t → t < 245043972 → RtT 2 1 1 10 t) ∧ InvT 245043972
  245030470825455081 245031842849293491 ∧
    ((19316948164 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((245043972 : ℕ) : ℝ) ∧ Real.log
      ((245043972 : ℕ) : ℝ) ≤ ((19316948292 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg967
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs968 244642400 244623770401920935 244625141188424909 19315308051 19315308168 245043972
      245030470825455081 245031842849293491 19316948164 19316948292 (by norm_num) I0 L0 H0
      (resEqT_spec chunk968)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 244642400 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg969 : (∀ t : ℝ, 1000000 ≤ t → t < 245446906 → RtT 2 1 1 10 t) ∧ InvT 245446906
  245433651439078792 245435024647262326 ∧
    ((19318591150 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((245446906 : ℕ) : ℝ) ∧ Real.log
      ((245446906 : ℕ) : ℝ) ≤ ((19318591275 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg968
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs969 245043972 245030470825455081 245031842849293491 19316948164 19316948292 245446906
      245433651439078792 245435024647262326 19318591150 19318591275 (by norm_num) I0 L0 H0
      (resEqT_spec chunk969)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 245043972 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg970 : (∀ t : ℝ, 1000000 ≤ t → t < 245855218 → RtT 2 1 1 10 t) ∧ InvT 245855218
  245841754341290560 245843128723779012 ∧
    ((19320253313 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((245855218 : ℕ) : ℝ) ∧ Real.log
      ((245855218 : ℕ) : ℝ) ≤ ((19320253435 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg969
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs970 245446906 245433651439078792 245435024647262326 19318591150 19318591275 245855218
      245841754341290560 245843128723779012 19320253313 19320253435 (by norm_num) I0 L0 H0
      (resEqT_spec chunk970)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 245446906 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg971 : (∀ t : ℝ, 1000000 ≤ t → t < 246256969 → RtT 2 1 1 10 t) ∧ InvT 246256969
  246240076875552897 246241452508659841 ∧
    ((19321886075 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((246256969 : ℕ) : ℝ) ∧ Real.log
      ((246256969 : ℕ) : ℝ) ≤ ((19321886201 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg970
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs971 245855218 245841754341290560 245843128723779012 19320253313 19320253435 246256969
      246240076875552897 246241452508659841 19321886075 19321886201 (by norm_num) I0 L0 H0
      (resEqT_spec chunk971)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 245855218 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg972 : (∀ t : ℝ, 1000000 ≤ t → t < 246665688 → RtT 2 1 1 10 t) ∧ InvT 246665688
  246650703244832635 246652080185375213 ∧
    ((19323544422 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((246665688 : ℕ) : ℝ) ∧ Real.log
      ((246665688 : ℕ) : ℝ) ≤ ((19323544553 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg971
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs972 246256969 246240076875552897 246241452508659841 19321886075 19321886201 246665688
      246650703244832635 246652080185375213 19323544422 19323544553 (by norm_num) I0 L0 H0
      (resEqT_spec chunk972)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 246256969 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg973 : (∀ t : ℝ, 1000000 ≤ t → t < 247066344 → RtT 2 1 1 10 t) ∧ InvT 247066344
  247050484863053859 247051863096582226 ∧
    ((19325167396 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((247066344 : ℕ) : ℝ) ∧ Real.log
      ((247066344 : ℕ) : ℝ) ≤ ((19325167521 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg972
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs973 246665688 246650703244832635 246652080185375213 19323544422 19323544553 247066344
      247050484863053859 247051863096582226 19325167396 19325167521 (by norm_num) I0 L0 H0
      (resEqT_spec chunk973)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 246665688 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg974 : (∀ t : ℝ, 1000000 ≤ t → t < 247473644 → RtT 2 1 1 10 t) ∧ InvT 247473644
  247457953466407788 247459332989221091 ∧
    ((19326814580 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((247473644 : ℕ) : ℝ) ∧ Real.log
      ((247473644 : ℕ) : ℝ) ≤ ((19326814709 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg973
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs974 247066344 247050484863053859 247051863096582226 19325167396 19325167521 247473644
      247457953466407788 247459332989221091 19326814580 19326814709 (by norm_num) I0 L0 H0
      (resEqT_spec chunk974)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 247066344 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg975 : (∀ t : ℝ, 1000000 ≤ t → t < 247879278 → RtT 2 1 1 10 t) ∧ InvT 247879278
  247862402907992577 247863783702219162 ∧
    ((19328452339 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((247879278 : ℕ) : ℝ) ∧ Real.log
      ((247879278 : ℕ) : ℝ) ≤ ((19328452469 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg974
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs975 247473644 247457953466407788 247459332989221091 19326814580 19326814709 247879278
      247862402907992577 247863783702219162 19328452339 19328452469 (by norm_num) I0 L0 H0
      (resEqT_spec chunk975)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 247473644 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg976 : (∀ t : ℝ, 1000000 ≤ t → t < 248290276 → RtT 2 1 1 10 t) ∧ InvT 248290276
  248275082483194009 248276464543630428 ∧
    ((19330109025 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((248290276 : ℕ) : ℝ) ∧ Real.log
      ((248290276 : ℕ) : ℝ) ≤ ((19330109153 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg975
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs976 247879278 247862402907992577 247863783702219162 19328452339 19328452469 248290276
      248275082483194009 248276464543630428 19330109025 19330109153 (by norm_num) I0 L0 H0
      (resEqT_spec chunk976)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 247879278 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg977 : (∀ t : ℝ, 1000000 ≤ t → t < 248700340 → RtT 2 1 1 10 t) ∧ InvT 248700340
  248686482821543736 248687866185189379 ∧
    ((19331759212 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((248700340 : ℕ) : ℝ) ∧ Real.log
      ((248700340 : ℕ) : ℝ) ≤ ((19331759342 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg976
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs977 248290276 248275082483194009 248276464543630428 19330109025 19330109153 248700340
      248686482821543736 248687866185189379 19331759212 19331759342 (by norm_num) I0 L0 H0
      (resEqT_spec chunk977)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 248290276 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg978 : (∀ t : ℝ, 1000000 ≤ t → t < 249112936 → RtT 2 1 1 10 t) ∧ InvT 249112936
  249097937702436643 249099322375873708 ∧
    ((19333416843 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((249112936 : ℕ) : ℝ) ∧ Real.log
      ((249112936 : ℕ) : ℝ) ≤ ((19333416974 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg977
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs978 248700340 248686482821543736 248687866185189379 19331759212 19331759342 249112936
      249097937702436643 249099322375873708 19333416843 19333416974 (by norm_num) I0 L0 H0
      (resEqT_spec chunk978)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 248700340 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg979 : (∀ t : ℝ, 1000000 ≤ t → t < 249524058 → RtT 2 1 1 10 t) ∧ InvT 249524058
  249508983007261251 249510368934832462 ∧
    ((19335065831 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((249524058 : ℕ) : ℝ) ∧ Real.log
      ((249524058 : ℕ) : ℝ) ≤ ((19335065956 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg978
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs979 249112936 249097937702436643 249099322375873708 19333416843 19333416974 249524058
      249508983007261251 249510368934832462 19335065831 19335065956 (by norm_num) I0 L0 H0
      (resEqT_spec chunk979)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 249112936 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg980 : (∀ t : ℝ, 1000000 ≤ t → t < 249926136 → RtT 2 1 1 10 t) ∧ InvT 249926136
  249911284500393095 249912671670107042 ∧
    ((19336675913 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((249926136 : ℕ) : ℝ) ∧ Real.log
      ((249926136 : ℕ) : ℝ) ≤ ((19336676040 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg979
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs980 249524058 249508983007261251 249510368934832462 19335065831 19335065956 249926136
      249911284500393095 249912671670107042 19336675913 19336676040 (by norm_num) I0 L0 H0
      (resEqT_spec chunk980)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 249524058 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg981 : (∀ t : ℝ, 1000000 ≤ t → t < 250339992 → RtT 2 1 1 10 t) ∧ InvT 250339992
  250324913061002536 250326301543726336 ∧
    ((19338330458 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((250339992 : ℕ) : ℝ) ∧ Real.log
      ((250339992 : ℕ) : ℝ) ≤ ((19338330586 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg980
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs981 249926136 249911284500393095 249912671670107042 19336675913 19336676040 250339992
      250324913061002536 250326301543726336 19338330458 19338330586 (by norm_num) I0 L0 H0
      (resEqT_spec chunk981)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 249926136 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg982 : (∀ t : ℝ, 1000000 ≤ t → t < 250750890 → RtT 2 1 1 10 t) ∧ InvT 250750890
  250735733987686914 250737123762779080 ∧
    ((19339970470 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((250750890 : ℕ) : ℝ) ∧ Real.log
      ((250750890 : ℕ) : ℝ) ≤ ((19339970596 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg981
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs982 250339992 250324913061002536 250326301543726336 19338330458 19338330586 250750890
      250735733987686914 250737123762779080 19339970470 19339970596 (by norm_num) I0 L0 H0
      (resEqT_spec chunk982)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 250339992 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg983 : (∀ t : ℝ, 1000000 ≤ t → t < 251162580 → RtT 2 1 1 10 t) ∧ InvT 251162580
  251148040318483054 251149431345282944 ∧
    ((19341610954 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((251162580 : ℕ) : ℝ) ∧ Real.log
      ((251162580 : ℕ) : ℝ) ≤ ((19341611080 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg982
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs983 250750890 250735733987686914 250737123762779080 19339970470 19339970596 251162580
      251148040318483054 251149431345282944 19341610954 19341611080 (by norm_num) I0 L0 H0
      (resEqT_spec chunk983)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 250750890 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg984 : (∀ t : ℝ, 1000000 ≤ t → t < 251563690 → RtT 2 1 1 10 t) ∧ InvT 251563690
  251550768040671403 251552160215800126 ∧
    ((19343206695 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((251563690 : ℕ) : ℝ) ∧ Real.log
      ((251563690 : ℕ) : ℝ) ≤ ((19343206814 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg983
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs984 251162580 251148040318483054 251149431345282944 19341610954 19341611080 251563690
      251550768040671403 251552160215800126 19343206695 19343206814 (by norm_num) I0 L0 H0
      (resEqT_spec chunk984)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 251162580 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg985 : (∀ t : ℝ, 1000000 ≤ t → t < 251975371 → RtT 2 1 1 10 t) ∧ InvT 251975371
  251959119800936995 251960513217058465 ∧
    ((19344841845 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((251975371 : ℕ) : ℝ) ∧ Real.log
      ((251975371 : ℕ) : ℝ) ≤ ((19344841970 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg984
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs985 251563690 251550768040671403 251552160215800126 19343206695 19343206814 251975371
      251959119800936995 251960513217058465 19344841845 19344841970 (by norm_num) I0 L0 H0
      (resEqT_spec chunk985)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 251563690 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg986 : (∀ t : ℝ, 1000000 ≤ t → t < 252386398 → RtT 2 1 1 10 t) ∧ InvT 252386398
  252371007478905400 252372402182673432 ∧
    ((19346471731 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((252386398 : ℕ) : ℝ) ∧ Real.log
      ((252386398 : ℕ) : ℝ) ≤ ((19346471858 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg985
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs986 251975371 251959119800936995 251960513217058465 19344841845 19344841970 252386398
      252371007478905400 252372402182673432 19346471731 19346471858 (by norm_num) I0 L0 H0
      (resEqT_spec chunk986)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 251975371 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg987 : (∀ t : ℝ, 1000000 ≤ t → t < 252797779 → RtT 2 1 1 10 t) ∧ InvT 252797779
  252781382061967037 252782778047887758 ∧
    ((19348100370 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((252797779 : ℕ) : ℝ) ∧ Real.log
      ((252797779 : ℕ) : ℝ) ≤ ((19348100498 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg986
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs987 252386398 252371007478905400 252372402182673432 19346471731 19346471858 252797779
      252781382061967037 252782778047887758 19348100370 19348100498 (by norm_num) I0 L0 H0
      (resEqT_spec chunk987)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 252386398 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg988 : (∀ t : ℝ, 1000000 ≤ t → t < 253204787 → RtT 2 1 1 10 t) ∧ InvT 253204787
  253188114691033215 253189511979150558 ∧
    ((19349709094 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((253204787 : ℕ) : ℝ) ∧ Real.log
      ((253204787 : ℕ) : ℝ) ≤ ((19349709218 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg987
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs988 252797779 252781382061967037 252782778047887758 19348100370 19348100498 253204787
      253188114691033215 253189511979150558 19349709094 19349709218 (by norm_num) I0 L0 H0
      (resEqT_spec chunk988)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 252797779 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg989 : (∀ t : ℝ, 1000000 ≤ t → t < 253612950 → RtT 2 1 1 10 t) ∧ InvT 253612950
  253598441692836828 253599840247737982 ∧
    ((19351319782 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((253612950 : ℕ) : ℝ) ∧ Real.log
      ((253612950 : ℕ) : ℝ) ≤ ((19351319904 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg988
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs989 253204787 253188114691033215 253189511979150558 19349709094 19349709218 253612950
      253598441692836828 253599840247737982 19351319782 19351319904 (by norm_num) I0 L0 H0
      (resEqT_spec chunk989)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 253204787 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg990 : (∀ t : ℝ, 1000000 ≤ t → t < 254013972 → RtT 2 1 1 10 t) ∧ InvT 254013972
  253999184638070175 254000584453260844 ∧
    ((19352899768 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((254013972 : ℕ) : ℝ) ∧ Real.log
      ((254013972 : ℕ) : ℝ) ≤ ((19352899892 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg989
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs990 253612950 253598441692836828 253599840247737982 19351319782 19351319904 254013972
      253999184638070175 254000584453260844 19352899768 19352899892 (by norm_num) I0 L0 H0
      (resEqT_spec chunk990)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 253612950 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg991 : (∀ t : ℝ, 1000000 ≤ t → t < 254418186 → RtT 2 1 1 10 t) ∧ InvT 254418186
  254403385975634574 254404787069848405 ∧
    ((19354489808 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((254418186 : ℕ) : ℝ) ∧ Real.log
      ((254418186 : ℕ) : ℝ) ≤ ((19354489934 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg990
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs991 254013972 253999184638070175 254000584453260844 19352899768 19352899892 254418186
      254403385975634574 254404787069848405 19354489808 19354489934 (by norm_num) I0 L0 H0
      (resEqT_spec chunk991)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 254013972 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg992 : (∀ t : ℝ, 1000000 ≤ t → t < 254826936 → RtT 2 1 1 10 t) ∧ InvT 254826936
  254812072341657036 254813474648540998 ∧
    ((19356095131 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((254826936 : ℕ) : ℝ) ∧ Real.log
      ((254826936 : ℕ) : ℝ) ≤ ((19356095250 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg991
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs992 254418186 254403385975634574 254404787069848405 19354489808 19354489934 254826936
      254812072341657036 254813474648540998 19356095131 19356095250 (by norm_num) I0 L0 H0
      (resEqT_spec chunk992)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 254418186 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg993 : (∀ t : ℝ, 1000000 ≤ t → t < 255227766 → RtT 2 1 1 10 t) ∧ InvT 255227766
  255212778494163767 255214181964775756 ∧
    ((19357666844 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((255227766 : ℕ) : ℝ) ∧ Real.log
      ((255227766 : ℕ) : ℝ) ≤ ((19357666962 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg992
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs993 254826936 254812072341657036 254813474648540998 19356095131 19356095250 255227766
      255212778494163767 255214181964775756 19357666844 19357666962 (by norm_num) I0 L0 H0
      (resEqT_spec chunk993)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 254826936 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg994 : (∀ t : ℝ, 1000000 ≤ t → t < 255631972 → RtT 2 1 1 10 t) ∧ InvT 255631972
  255618453756958475 255619858414501923 ∧
    ((19359249299 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((255631972 : ℕ) : ℝ) ∧ Real.log
      ((255631972 : ℕ) : ℝ) ≤ ((19359249418 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg993
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs994 255227766 255212778494163767 255214181964775756 19357666844 19357666962 255631972
      255618453756958475 255619858414501923 19359249299 19359249418 (by norm_num) I0 L0 H0
      (resEqT_spec chunk994)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 255227766 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg995 : (∀ t : ℝ, 1000000 ≤ t → t < 256037850 → RtT 2 1 1 10 t) ∧ InvT 256037850
  256024530076211685 256025935809365490 ∧
    ((19360835786 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((256037850 : ℕ) : ℝ) ∧ Real.log
      ((256037850 : ℕ) : ℝ) ≤ ((19360835900 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg994
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs995 255631972 255618453756958475 255619858414501923 19359249299 19359249418 256037850
      256024530076211685 256025935809365490 19360835786 19360835900 (by norm_num) I0 L0 H0
      (resEqT_spec chunk995)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 255631972 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg996 : (∀ t : ℝ, 1000000 ≤ t → t < 256440762 → RtT 2 1 1 10 t) ∧ InvT 256440762
  256426089516579164 256427496341449427 ∧
    ((19362408190 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((256440762 : ℕ) : ℝ) ∧ Real.log
      ((256440762 : ℕ) : ℝ) ≤ ((19362408305 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg995
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs996 256037850 256024530076211685 256025935809365490 19360835786 19360835900 256440762
      256426089516579164 256427496341449427 19362408190 19362408305 (by norm_num) I0 L0 H0
      (resEqT_spec chunk996)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 256037850 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg997 : (∀ t : ℝ, 1000000 ≤ t → t < 256850535 → RtT 2 1 1 10 t) ∧ InvT 256850535
  256832851808583244 256834259877696744 ∧
    ((19364004837 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((256850535 : ℕ) : ℝ) ∧ Real.log
      ((256850535 : ℕ) : ℝ) ≤ ((19364004961 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg996
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs997 256440762 256426089516579164 256427496341449427 19362408190 19362408305 256850535
      256832851808583244 256834259877696744 19364004837 19364004961 (by norm_num) I0 L0 H0
      (resEqT_spec chunk997)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 256440762 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg998 : (∀ t : ℝ, 1000000 ≤ t → t < 257262976 → RtT 2 1 1 10 t) ∧ InvT 257262976
  257248051980748857 257249461326684433 ∧
    ((19365609311 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((257262976 : ℕ) : ℝ) ∧ Real.log
      ((257262976 : ℕ) : ℝ) ≤ ((19365609436 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg997
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs998 256850535 256832851808583244 256834259877696744 19364004837 19364004961 257262976
      257248051980748857 257249461326684433 19365609311 19365609436 (by norm_num) I0 L0 H0
      (resEqT_spec chunk998)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 256850535 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg999 : (∀ t : ℝ, 1000000 ≤ t → t < 257663182 → RtT 2 1 1 10 t) ∧ InvT 257663182
  257649574713309544 257650985255994826 ∧
    ((19367163736 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((257663182 : ℕ) : ℝ) ∧ Real.log
      ((257663182 : ℕ) : ℝ) ≤ ((19367163854 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg998
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs999 257262976 257248051980748857 257249461326684433 19365609311 19365609436 257663182
      257649574713309544 257650985255994826 19367163736 19367163854 (by norm_num) I0 L0 H0
      (resEqT_spec chunk999)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 257262976 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1000 : (∀ t : ℝ, 1000000 ≤ t → t < 258064798 → RtT 2 1 1 10 t) ∧ InvT 258064798
  258049367202294778 258050778937301481 ∧
    ((19368721205 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((258064798 : ℕ) : ℝ) ∧ Real.log
      ((258064798 : ℕ) : ℝ) ≤ ((19368721328 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg999
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1000 257663182 257649574713309544 257650985255994826 19367163736 19367163854 258064798
      258049367202294778 258050778937301481 19368721205 19368721328 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1000)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 257663182 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1001 : (∀ t : ℝ, 1000000 ≤ t → t < 258468702 → RtT 2 1 1 10 t) ∧ InvT 258468702
  258453317540940400 258454730485965647 ∧
    ((19370285109 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((258468702 : ℕ) : ℝ) ∧ Real.log
      ((258468702 : ℕ) : ℝ) ≤ ((19370285231 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1000
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1001 258064798 258049367202294778 258050778937301481 19368721205 19368721328 258468702
      258453317540940400 258454730485965647 19370285109 19370285231 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1001)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 258064798 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1002 : (∀ t : ℝ, 1000000 ≤ t → t < 258869670 → RtT 2 1 1 10 t) ∧ InvT 258869670
  258855343919373805 258856758057821479 ∧
    ((19371835229 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((258869670 : ℕ) : ℝ) ∧ Real.log
      ((258869670 : ℕ) : ℝ) ≤ ((19371835346 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1001
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1002 258468702 258453317540940400 258454730485965647 19370285109 19370285231 258869670
      258855343919373805 258856758057821479 19371835229 19371835346 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1002)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 258468702 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1003 : (∀ t : ℝ, 1000000 ≤ t → t < 259277988 → RtT 2 1 1 10 t) ∧ InvT 259277988
  259263524526215235 259264939897702639 ∧
    ((19373411298 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((259277988 : ℕ) : ℝ) ∧ Real.log
      ((259277988 : ℕ) : ℝ) ≤ ((19373411418 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1002
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1003 258869670 258855343919373805 258856758057821479 19371835229 19371835346 259277988
      259263524526215235 259264939897702639 19373411298 19373411418 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1003)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 258869670 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1004 : (∀ t : ℝ, 1000000 ≤ t → t < 259682542 → RtT 2 1 1 10 t) ∧ InvT 259682542
  259668153892796095 259669570389290888 ∧
    ((19374970394 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((259682542 : ℕ) : ℝ) ∧ Real.log
      ((259682542 : ℕ) : ℝ) ≤ ((19374970505 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1003
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1004 259277988 259263524526215235 259264939897702639 19373411298 19373411418 259682542
      259668153892796095 259669570389290888 19374970394 19374970505 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1004)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 259277988 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1005 : (∀ t : ℝ, 1000000 ≤ t → t < 260092926 → RtT 2 1 1 10 t) ∧ InvT 260092926
  260077291860559005 260078709641662920 ∧
    ((19376549471 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((260092926 : ℕ) : ℝ) ∧ Real.log
      ((260092926 : ℕ) : ℝ) ≤ ((19376549595 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1004
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1005 259682542 259668153892796095 259669570389290888 19374970394 19374970505 260092926
      260077291860559005 260078709641662920 19376549471 19376549595 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1005)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 259682542 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1006 : (∀ t : ℝ, 1000000 ≤ t → t < 260505158 → RtT 2 1 1 10 t) ∧ InvT 260505158
  260488924114802037 260490343191520462 ∧
    ((19378133158 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((260505158 : ℕ) : ℝ) ∧ Real.log
      ((260505158 : ℕ) : ℝ) ≤ ((19378133282 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1005
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1006 260092926 260077291860559005 260078709641662920 19376549471 19376549595 260505158
      260488924114802037 260490343191520462 19378133158 19378133282 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1006)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 260092926 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1007 : (∀ t : ℝ, 1000000 ≤ t → t < 260913156 → RtT 2 1 1 10 t) ∧ InvT 260913156
  260898206198534871 260899626548373153 ∧
    ((19379698113 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((260913156 : ℕ) : ℝ) ∧ Real.log
      ((260913156 : ℕ) : ℝ) ≤ ((19379698237 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1006
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1007 260505158 260488924114802037 260490343191520462 19378133158 19378133282 260913156
      260898206198534871 260899626548373153 19379698113 19379698237 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1007)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 260505158 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1008 : (∀ t : ℝ, 1000000 ≤ t → t < 261325230 → RtT 2 1 1 10 t) ∧ InvT 261325230
  261309614547385960 261311036139952765 ∧
    ((19381276221 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((261325230 : ℕ) : ℝ) ∧ Real.log
      ((261325230 : ℕ) : ℝ) ≤ ((19381276343 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1007
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1008 260913156 260898206198534871 260899626548373153 19379698113 19379698237 261325230
      261309614547385960 261311036139952765 19381276221 19381276343 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1008)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 260913156 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1009 : (∀ t : ℝ, 1000000 ≤ t → t < 261732126 → RtT 2 1 1 10 t) ∧ InvT 261732126
  261717993788398915 261719416515093056 ∧
    ((19382832061 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((261732126 : ℕ) : ℝ) ∧ Real.log
      ((261732126 : ℕ) : ℝ) ≤ ((19382832178 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1008
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1009 261325230 261309614547385960 261311036139952765 19381276221 19381276343 261732126
      261717993788398915 261719416515093056 19382832061 19382832178 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1009)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 261325230 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1010 : (∀ t : ℝ, 1000000 ≤ t → t < 262144450 → RtT 2 1 1 10 t) ∧ InvT 262144450
  262132007998405727 262133431887298256 ∧
    ((19384406189 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((262144450 : ℕ) : ℝ) ∧ Real.log
      ((262144450 : ℕ) : ℝ) ≤ ((19384406303 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1009
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1010 261732126 261717993788398915 261719416515093056 19382832061 19382832178 262144450
      262132007998405727 262133431887298256 19384406189 19384406303 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1010)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 261732126 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1011 : (∀ t : ℝ, 1000000 ≤ t → t < 262555296 → RtT 2 1 1 10 t) ∧ InvT 262555296
  262544388636935236 262545813454158433 ∧
    ((19385972214 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((262555296 : ℕ) : ℝ) ∧ Real.log
      ((262555296 : ℕ) : ℝ) ≤ ((19385972319 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1010
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1011 262144450 262132007998405727 262133431887298256 19384406189 19384406303 262555296
      262544388636935236 262545813454158433 19385972214 19385972319 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1011)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 262144450 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1012 : (∀ t : ℝ, 1000000 ≤ t → t < 262955886 → RtT 2 1 1 10 t) ∧ InvT 262955886
  262945616089647098 262947041785827959 ∧
    ((19387496792 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((262955886 : ℕ) : ℝ) ∧ Real.log
      ((262955886 : ℕ) : ℝ) ≤ ((19387496892 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1011
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1012 262555296 262544388636935236 262545813454158433 19385972214 19385972319 262955886
      262945616089647098 262947041785827959 19387496792 19387496892 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1012)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 262555296 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1013 : (∀ t : ℝ, 1000000 ≤ t → t < 263366538 → RtT 2 1 1 10 t) ∧ InvT 263366538
  263354572559788240 263355999149205147 ∧
    ((19389057248 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((263366538 : ℕ) : ℝ) ∧ Real.log
      ((263366538 : ℕ) : ℝ) ≤ ((19389057352 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1012
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1013 262955886 262945616089647098 262947041785827959 19387496792 19387496892 263366538
      263354572559788240 263355999149205147 19389057248 19389057352 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1013)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 262955886 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1014 : (∀ t : ℝ, 1000000 ≤ t → t < 263778012 → RtT 2 1 1 10 t) ∧ InvT 263778012
  263763852749378324 263765280444391763 ∧
    ((19390618386 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((263778012 : ℕ) : ℝ) ∧ Real.log
      ((263778012 : ℕ) : ℝ) ≤ ((19390618499 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1013
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1014 263366538 263354572559788240 263355999149205147 19389057248 19389057352 263778012
      263763852749378324 263765280444391763 19390618386 19390618499 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1014)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 263366538 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1015 : (∀ t : ℝ, 1000000 ≤ t → t < 264180210 → RtT 2 1 1 10 t) ∧ InvT 264180210
  264163915760132849 264165344666470506 ∧
    ((19392141984 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((264180210 : ℕ) : ℝ) ∧ Real.log
      ((264180210 : ℕ) : ℝ) ≤ ((19392142099 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1014
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1015 263778012 263763852749378324 263765280444391763 19390618386 19390618499 264180210
      264163915760132849 264165344666470506 19392141984 19392142099 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1015)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 263778012 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1016 : (∀ t : ℝ, 1000000 ≤ t → t < 264591421 → RtT 2 1 1 10 t) ∧ InvT 264591421
  264574540738996276 264575970914067622 ∧
    ((19393697325 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((264591421 : ℕ) : ℝ) ∧ Real.log
      ((264591421 : ℕ) : ℝ) ≤ ((19393697447 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1015
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1016 264180210 264163915760132849 264165344666470506 19392141984 19392142099 264591421
      264574540738996276 264575970914067622 19393697325 19393697447 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1016)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 264180210 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1017 : (∀ t : ℝ, 1000000 ≤ t → t < 265000660 → RtT 2 1 1 10 t) ∧ InvT 265000660
  264984461647248265 264985893080630618 ∧
    ((19395242813 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((265000660 : ℕ) : ℝ) ∧ Real.log
      ((265000660 : ℕ) : ℝ) ≤ ((19395242936 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1016
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1017 264591421 264574540738996276 264575970914067622 19393697325 19393697447 265000660
      264984461647248265 264985893080630618 19395242813 19395242936 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1017)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 264591421 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1018 : (∀ t : ℝ, 1000000 ≤ t → t < 265406418 → RtT 2 1 1 10 t) ∧ InvT 265406418
  265393038001277105 265394470679184583 ∧
    ((19396772802 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((265406418 : ℕ) : ℝ) ∧ Real.log
      ((265406418 : ℕ) : ℝ) ≤ ((19396772921 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1017
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1018 265000660 264984461647248265 264985893080630618 19395242813 19395242936 265406418
      265393038001277105 265394470679184583 19396772802 19396772921 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1018)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 265000660 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1019 : (∀ t : ℝ, 1000000 ≤ t → t < 265817602 → RtT 2 1 1 10 t) ∧ InvT 265817602
  265806438027931736 265807871708344081 ∧
    ((19398320873 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((265817602 : ℕ) : ℝ) ∧ Real.log
      ((265817602 : ℕ) : ℝ) ≤ ((19398320977 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1018
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1019 265406418 265393038001277105 265394470679184583 19396772802 19396772921 265817602
      265806438027931736 265807871708344081 19398320873 19398320977 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1019)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 265406418 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1020 : (∀ t : ℝ, 1000000 ≤ t → t < 266225652 → RtT 2 1 1 10 t) ∧ InvT 266225652
  266213449816800122 266214884418070353 ∧
    ((19399854771 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((266225652 : ℕ) : ℝ) ∧ Real.log
      ((266225652 : ℕ) : ℝ) ≤ ((19399854876 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1019
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1020 265817602 265806438027931736 265807871708344081 19398320873 19398320977 266225652
      266213449816800122 266214884418070353 19399854771 19399854876 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1020)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 265817602 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1021 : (∀ t : ℝ, 1000000 ≤ t → t < 266635468 → RtT 2 1 1 10 t) ∧ InvT 266635468
  266619892322540059 266621328010214065 ∧
    ((19401392937 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((266635468 : ℕ) : ℝ) ∧ Real.log
      ((266635468 : ℕ) : ℝ) ≤ ((19401393050 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1020
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1021 266225652 266213449816800122 266214884418070353 19399854771 19399854876 266635468
      266619892322540059 266621328010214065 19401392937 19401393050 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1021)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 266225652 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1022 : (∀ t : ℝ, 1000000 ≤ t → t < 267040900 → RtT 2 1 1 10 t) ∧ InvT 267040900
  267025493711188297 267026930622528398 ∧
    ((19402912331 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((267040900 : ℕ) : ℝ) ∧ Real.log
      ((267040900 : ℕ) : ℝ) ≤ ((19402912443 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1021
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1022 266635468 266619892322540059 266621328010214065 19401392937 19401393050 267040900
      267025493711188297 267026930622528398 19402912331 19402912443 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1022)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 266635468 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1023 : (∀ t : ℝ, 1000000 ≤ t → t < 267442158 → RtT 2 1 1 10 t) ∧ InvT 267442158
  267425674239694774 267427112391414080 ∧
    ((19404413809 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((267442158 : ℕ) : ℝ) ∧ Real.log
      ((267442158 : ℕ) : ℝ) ≤ ((19404413928 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1022
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1023 267040900 267025493711188297 267026930622528398 19402912331 19402912443 267442158
      267425674239694774 267427112391414080 19404413809 19404413928 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1023)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 267040900 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1024 : (∀ t : ℝ, 1000000 ≤ t → t < 267842567 → RtT 2 1 1 10 t) ∧ InvT 267842567
  267826176769463828 267827616157702399 ∧
    ((19405909872 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((267842567 : ℕ) : ℝ) ∧ Real.log
      ((267842567 : ℕ) : ℝ) ≤ ((19405909988 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1023
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1024 267442158 267425674239694774 267427112391414080 19404413809 19404413928 267842567
      267826176769463828 267827616157702399 19405909872 19405909988 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1024)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 267442158 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1025 : (∀ t : ℝ, 1000000 ≤ t → t < 268257622 → RtT 2 1 1 10 t) ∧ InvT 268257622
  268240178855098042 268241619515412124 ∧
    ((19407458294 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((268257622 : ℕ) : ℝ) ∧ Real.log
      ((268257622 : ℕ) : ℝ) ≤ ((19407458413 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1024
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1025 267842567 267826176769463828 267827616157702399 19405909872 19405909988 268257622
      268240178855098042 268241619515412124 19407458294 19407458413 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1025)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 267842567 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1026 : (∀ t : ℝ, 1000000 ≤ t → t < 268669152 → RtT 2 1 1 10 t) ∧ InvT 268669152
  268653418134660312 268654860052067187 ∧
    ((19408991205 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((268669152 : ℕ) : ℝ) ∧ Real.log
      ((268669152 : ℕ) : ℝ) ≤ ((19408991321 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1025
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1026 268257622 268240178855098042 268241619515412124 19407458294 19407458413 268669152
      268653418134660312 268654860052067187 19408991205 19408991321 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1026)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 268257622 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1027 : (∀ t : ℝ, 1000000 ≤ t → t < 269081676 → RtT 2 1 1 10 t) ∧ InvT 269081676
  269066573627102749 269068016756914475 ∧
    ((19410525461 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((269081676 : ℕ) : ℝ) ∧ Real.log
      ((269081676 : ℕ) : ℝ) ≤ ((19410525575 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1026
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1027 268669152 268653418134660312 268654860052067187 19408991205 19408991321 269081676
      269066573627102749 269068016756914475 19410525461 19410525575 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1027)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 268669152 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1028 : (∀ t : ℝ, 1000000 ≤ t → t < 269494236 → RtT 2 1 1 10 t) ∧ InvT 269494236
  269480150004063324 269481594263045223 ∧
    ((19412057505 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((269494236 : ℕ) : ℝ) ∧ Real.log
      ((269494236 : ℕ) : ℝ) ≤ ((19412057614 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1027
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1028 269081676 269066573627102749 269068016756914475 19410525461 19410525575 269494236
      269480150004063324 269481594263045223 19412057505 19412057614 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1028)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 269081676 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1029 : (∀ t : ℝ, 1000000 ≤ t → t < 269896835 → RtT 2 1 1 10 t) ∧ InvT 269896835
  269879043729507895 269880489171982639 ∧
    ((19413550294 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((269896835 : ℕ) : ℝ) ∧ Real.log
      ((269896835 : ℕ) : ℝ) ≤ ((19413550406 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1028
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1029 269494236 269480150004063324 269481594263045223 19412057505 19412057614 269896835
      269879043729507895 269880489171982639 19413550294 19413550406 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1029)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 269494236 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1030 : (∀ t : ℝ, 1000000 ≤ t → t < 270297646 → RtT 2 1 1 10 t) ∧ InvT 270297646
  270279598852047361 270281045430287221 ∧
    ((19415034246 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((270297646 : ℕ) : ℝ) ∧ Real.log
      ((270297646 : ℕ) : ℝ) ≤ ((19415034356 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1029
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1030 269896835 269879043729507895 269880489171982639 19413550294 19413550406 270297646
      270279598852047361 270281045430287221 19415034246 19415034356 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1030)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 269896835 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1031 : (∀ t : ℝ, 1000000 ≤ t → t < 270700352 → RtT 2 1 1 10 t) ∧ InvT 270700352
  270683427094494572 270684874823355387 ∧
    ((19416523001 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((270700352 : ℕ) : ℝ) ∧ Real.log
      ((270700352 : ℕ) : ℝ) ≤ ((19416523110 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1030
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1031 270297646 270279598852047361 270281045430287221 19415034246 19415034356 270700352
      270683427094494572 270684874823355387 19416523001 19416523110 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1031)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 270297646 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1032 : (∀ t : ℝ, 1000000 ≤ t → t < 271101089 → RtT 2 1 1 10 t) ∧ InvT 271101089
  271080820194075700 271082269049365500 ∧
    ((19418002277 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((271101089 : ℕ) : ℝ) ∧ Real.log
      ((271101089 : ℕ) : ℝ) ≤ ((19418002384 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1031
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1032 270700352 270683427094494572 270684874823355387 19416523001 19416523110 271101089
      271080820194075700 271082269049365500 19418002277 19418002384 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1032)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 270700352 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1033 : (∀ t : ℝ, 1000000 ≤ t → t < 271510324 → RtT 2 1 1 10 t) ∧ InvT 271510324
  271488400037153918 271489849799562865 ∧
    ((19419510671 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((271510324 : ℕ) : ℝ) ∧ Real.log
      ((271510324 : ℕ) : ℝ) ≤ ((19419510773 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1032
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1033 271101089 271080820194075700 271082269049365500 19418002277 19418002384 271510324
      271488400037153918 271489849799562865 19419510671 19419510773 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1033)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 271101089 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1034 : (∀ t : ℝ, 1000000 ≤ t → t < 271922076 → RtT 2 1 1 10 t) ∧ InvT 271922076
  271901915357700183 271903366048145827 ∧
    ((19421026046 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((271922076 : ℕ) : ℝ) ∧ Real.log
      ((271922076 : ℕ) : ℝ) ≤ ((19421026151 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1033
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1034 271510324 271488400037153918 271489849799562865 19419510671 19419510773 271922076
      271901915357700183 271903366048145827 19421026046 19421026151 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1034)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 271510324 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1035 : (∀ t : ℝ, 1000000 ≤ t → t < 272333259 → RtT 2 1 1 10 t) ∧ InvT 272333259
  272311733948828243 272313185553060688 ∧
    ((19422537039 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((272333259 : ℕ) : ℝ) ∧ Real.log
      ((272333259 : ℕ) : ℝ) ≤ ((19422537140 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1034
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1035 271922076 271901915357700183 271903366048145827 19421026046 19421026151 272333259
      272311733948828243 272313185553060688 19422537039 19422537140 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1035)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 271922076 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1036 : (∀ t : ℝ, 1000000 ≤ t → t < 272742784 → RtT 2 1 1 10 t) ∧ InvT 272742784
  272723079818744866 272724532421865625 ∧
    ((19424039672 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((272742784 : ℕ) : ℝ) ∧ Real.log
      ((272742784 : ℕ) : ℝ) ≤ ((19424039780 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1035
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1036 272333259 272311733948828243 272313185553060688 19422537039 19422537140 272742784
      272723079818744866 272724532421865625 19424039672 19424039780 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1036)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 272333259 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1037 : (∀ t : ℝ, 1000000 ≤ t → t < 273152923 → RtT 2 1 1 10 t) ∧ InvT 273152923
  273131912940440422 273133366503425401 ∧
    ((19425542305 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((273152923 : ℕ) : ℝ) ∧ Real.log
      ((273152923 : ℕ) : ℝ) ≤ ((19425542408 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1036
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1037 272742784 272723079818744866 272724532421865625 19424039672 19424039780 273152923
      273131912940440422 273133366503425401 19425542305 19425542408 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1037)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 272742784 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1038 : (∀ t : ℝ, 1000000 ≤ t → t < 273558936 → RtT 2 1 1 10 t) ∧ InvT 273558936
  273538446376913348 273539900857592442 ∧
    ((19427027593 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((273558936 : ℕ) : ℝ) ∧ Real.log
      ((273558936 : ℕ) : ℝ) ≤ ((19427027694 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1037
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1038 273152923 273131912940440422 273133366503425401 19425542305 19425542408 273558936
      273538446376913348 273539900857592442 19427027593 19427027694 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1038)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 273152923 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1039 : (∀ t : ℝ, 1000000 ≤ t → t < 273969410 → RtT 2 1 1 10 t) ∧ InvT 273969410
  273949867986390500 273951323431081501 ∧
    ((19428526963 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((273969410 : ℕ) : ℝ) ∧ Real.log
      ((273969410 : ℕ) : ℝ) ≤ ((19428527067 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1038
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1039 273558936 273538446376913348 273539900857592442 19427027593 19427027694 273969410
      273949867986390500 273951323431081501 19428526963 19428527067 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1039)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 273558936 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1040 : (∀ t : ℝ, 1000000 ≤ t → t < 274374008 → RtT 2 1 1 10 t) ∧ InvT 274374008
  274355939059536646 274357395608353357 ∧
    ((19430002672 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((274374008 : ℕ) : ℝ) ∧ Real.log
      ((274374008 : ℕ) : ℝ) ≤ ((19430002782 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1039
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1040 273969410 273949867986390500 273951323431081501 19428526963 19428527067 274374008
      274355939059536646 274357395608353357 19430002672 19430002782 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1040)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 273969410 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1041 : (∀ t : ℝ, 1000000 ≤ t → t < 274777121 → RtT 2 1 1 10 t) ∧ InvT 274777121
  274759806259789464 274761264031394500 ∧
    ((19431470802 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((274777121 : ℕ) : ℝ) ∧ Real.log
      ((274777121 : ℕ) : ℝ) ≤ ((19431470915 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1040
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1041 274374008 274355939059536646 274357395608353357 19430002672 19430002782 274777121
      274759806259789464 274761264031394500 19431470802 19431470915 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1041)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 274374008 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1042 : (∀ t : ℝ, 1000000 ≤ t → t < 275191672 → RtT 2 1 1 10 t) ∧ InvT 275191672
  275173517736077917 275174976698873296 ∧
    ((19432978346 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((275191672 : ℕ) : ℝ) ∧ Real.log
      ((275191672 : ℕ) : ℝ) ≤ ((19432978458 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1041
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1042 274777121 274759806259789464 274761264031394500 19431470802 19431470915 275191672
      275173517736077917 275174976698873296 19432978346 19432978458 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1042)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 274777121 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1043 : (∀ t : ℝ, 1000000 ≤ t → t < 275601898 → RtT 2 1 1 10 t) ∧ InvT 275601898
  275586036790652473 275587496971423486 ∧
    ((19434467929 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((275601898 : ℕ) : ℝ) ∧ Real.log
      ((275601898 : ℕ) : ℝ) ≤ ((19434468040 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1042
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1043 275191672 275173517736077917 275174976698873296 19432978346 19432978458 275601898
      275586036790652473 275587496971423486 19434467929 19434468040 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1043)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 275191672 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1044 : (∀ t : ℝ, 1000000 ≤ t → t < 276008086 → RtT 2 1 1 10 t) ∧ InvT 276008086
  275991959861348610 275993421273765406 ∧
    ((19435940665 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((276008086 : ℕ) : ℝ) ∧ Real.log
      ((276008086 : ℕ) : ℝ) ≤ ((19435940775 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1043
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1044 275601898 275586036790652473 275587496971423486 19434467929 19434468040 276008086
      275991959861348610 275993421273765406 19435940665 19435940775 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1044)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 275601898 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1045 : (∀ t : ℝ, 1000000 ≤ t → t < 276413534 → RtT 2 1 1 10 t) ∧ InvT 276413534
  276396047733672484 276397510368376521 ∧
    ((19437408559 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((276413534 : ℕ) : ℝ) ∧ Real.log
      ((276413534 : ℕ) : ℝ) ≤ ((19437408671 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1044
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1045 276008086 275991959861348610 275993421273765406 19435940665 19435940775 276413534
      276396047733672484 276397510368376521 19437408559 19437408671 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1045)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 276008086 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1046 : (∀ t : ℝ, 1000000 ≤ t → t < 276818532 → RtT 2 1 1 10 t) ∧ InvT 276818532
  276802595987047672 276804059760747829 ∧
    ((19438872677 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((276818532 : ℕ) : ℝ) ∧ Real.log
      ((276818532 : ℕ) : ℝ) ≤ ((19438872784 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1045
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1046 276413534 276396047733672484 276397510368376521 19437408559 19437408671 276818532
      276802595987047672 276804059760747829 19438872677 19438872784 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1046)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 276413534 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1047 : (∀ t : ℝ, 1000000 ≤ t → t < 277222197 → RtT 2 1 1 10 t) ∧ InvT 277222197
  277205014528450484 277206479510079106 ∧
    ((19440329844 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((277222197 : ℕ) : ℝ) ∧ Real.log
      ((277222197 : ℕ) : ℝ) ≤ ((19440329953 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1046
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1047 276818532 276802595987047672 276804059760747829 19438872677 19438872784 277222197
      277205014528450484 277206479510079106 19440329844 19440329953 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1047)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 276818532 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1048 : (∀ t : ℝ, 1000000 ≤ t → t < 277635730 → RtT 2 1 1 10 t) ∧ InvT 277635730
  277621500084417327 277622966297795412 ∧
    ((19441820432 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((277635730 : ℕ) : ℝ) ∧ Real.log
      ((277635730 : ℕ) : ℝ) ≤ ((19441820545 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1047
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1048 277222197 277205014528450484 277206479510079106 19440329844 19440329953 277635730
      277621500084417327 277622966297795412 19441820432 19441820545 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1048)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 277222197 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1049 : (∀ t : ℝ, 1000000 ≤ t → t < 278042298 → RtT 2 1 1 10 t) ∧ InvT 278042298
  278027421128515728 278028888435329778 ∧
    ((19443283758 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((278042298 : ℕ) : ℝ) ∧ Real.log
      ((278042298 : ℕ) : ℝ) ≤ ((19443283861 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1048
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1049 277635730 277621500084417327 277622966297795412 19441820432 19441820545 278042298
      278027421128515728 278028888435329778 19443283758 19443283861 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1049)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 277635730 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1050 : (∀ t : ℝ, 1000000 ≤ t → t < 278447332 → RtT 2 1 1 10 t) ∧ InvT 278447332
  278432011543274349 278433479973639436 ∧
    ((19444739433 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((278447332 : ℕ) : ℝ) ∧ Real.log
      ((278447332 : ℕ) : ℝ) ≤ ((19444739540 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1049
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1050 278042298 278027421128515728 278028888435329778 19443283758 19443283861 278447332
      278432011543274349 278433479973639436 19444739433 19444739540 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1050)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 278042298 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1051 : (∀ t : ℝ, 1000000 ≤ t → t < 278857117 → RtT 2 1 1 10 t) ∧ InvT 278857117
  278839724225037847 278841193890225207 ∧
    ((19446210025 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((278857117 : ℕ) : ℝ) ∧ Real.log
      ((278857117 : ℕ) : ℝ) ≤ ((19446210139 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1050
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1051 278447332 278432011543274349 278433479973639436 19444739433 19444739540 278857117
      278839724225037847 278841193890225207 19446210025 19446210139 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1051)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 278447332 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1052 : (∀ t : ℝ, 1000000 ≤ t → t < 279271807 → RtT 2 1 1 10 t) ∧ InvT 279271807
  279253340897611879 279254811735293376 ∧
    ((19447696030 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((279271807 : ℕ) : ℝ) ∧ Real.log
      ((279271807 : ℕ) : ℝ) ≤ ((19447696141 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1051
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1052 278857117 278839724225037847 278841193890225207 19446210025 19446210139 279271807
      279253340897611879 279254811735293376 19447696030 19447696141 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1052)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 278857117 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1053 : (∀ t : ℝ, 1000000 ≤ t → t < 279684916 → RtT 2 1 1 10 t) ∧ InvT 279684916
  279668058778861981 279669530787019321 ∧
    ((19449174176 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((279684916 : ℕ) : ℝ) ∧ Real.log
      ((279684916 : ℕ) : ℝ) ≤ ((19449174282 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1052
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1053 279271807 279253340897611879 279254811735293376 19447696030 19447696141 279684916
      279668058778861981 279669530787019321 19449174176 19449174282 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1053)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 279271807 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1054 : (∀ t : ℝ, 1000000 ≤ t → t < 280088326 → RtT 2 1 1 10 t) ∧ InvT 280088326
  280072188067363103 280073661275343029 ∧
    ((19450615506 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((280088326 : ℕ) : ℝ) ∧ Real.log
      ((280088326 : ℕ) : ℝ) ≤ ((19450615614 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1053
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1054 279684916 279668058778861981 279669530787019321 19449174176 19449174282 280088326
      280072188067363103 280073661275343029 19450615506 19450615614 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1054)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 279684916 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1055 : (∀ t : ℝ, 1000000 ≤ t → t < 280500082 → RtT 2 1 1 10 t) ∧ InvT 280500082
  280484225395995114 280485699803414029 ∧
    ((19452084520 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((280500082 : ℕ) : ℝ) ∧ Real.log
      ((280500082 : ℕ) : ℝ) ≤ ((19452084629 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1054
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1055 280088326 280072188067363103 280073661275343029 19450615506 19450615614 280500082
      280484225395995114 280485699803414029 19452084520 19452084629 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1055)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 280088326 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1056 : (∀ t : ℝ, 1000000 ≤ t → t < 280902756 → RtT 2 1 1 10 t) ∧ InvT 280902756
  280886722682192420 280888198190865823 ∧
    ((19453519052 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((280902756 : ℕ) : ℝ) ∧ Real.log
      ((280902756 : ℕ) : ℝ) ≤ ((19453519154 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1055
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1056 280500082 280484225395995114 280485699803414029 19452084520 19452084629 280902756
      280886722682192420 280888198190865823 19453519052 19453519154 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1056)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 280500082 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1057 : (∀ t : ℝ, 1000000 ≤ t → t < 281313366 → RtT 2 1 1 10 t) ∧ InvT 281313366
  281298957667683323 281300434369560777 ∧
    ((19454979732 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((281313366 : ℕ) : ℝ) ∧ Real.log
      ((281313366 : ℕ) : ℝ) ≤ ((19454979841 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1056
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1057 280902756 280886722682192420 280888198190865823 19453519052 19453519154 281313366
      281298957667683323 281300434369560777 19454979732 19454979841 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1057)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 280902756 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1058 : (∀ t : ℝ, 1000000 ≤ t → t < 281724396 → RtT 2 1 1 10 t) ∧ InvT 281724396
  281710562144567530 281712039951195210 ∧
    ((19456439779 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((281724396 : ℕ) : ℝ) ∧ Real.log
      ((281724396 : ℕ) : ℝ) ≤ ((19456439881 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1057
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1058 281313366 281298957667683323 281300434369560777 19454979732 19454979841 281724396
      281710562144567530 281712039951195210 19456439779 19456439881 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1058)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 281313366 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1059 : (∀ t : ℝ, 1000000 ≤ t → t < 282128298 → RtT 2 1 1 10 t) ∧ InvT 282128298
  282112779916678064 282114258783410211 ∧
    ((19457872431 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((282128298 : ℕ) : ℝ) ∧ Real.log
      ((282128298 : ℕ) : ℝ) ≤ ((19457872534 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1058
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1059 281724396 281710562144567530 281712039951195210 19456439779 19456439881 282128298
      282112779916678064 282114258783410211 19457872431 19457872534 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1059)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 281724396 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1060 : (∀ t : ℝ, 1000000 ≤ t → t < 282539890 → RtT 2 1 1 10 t) ∧ InvT 282539890
  282524523347194522 282526003402083252 ∧
    ((19459330246 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((282539890 : ℕ) : ℝ) ∧ Real.log
      ((282539890 : ℕ) : ℝ) ≤ ((19459330356 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1059
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1060 282128298 282112779916678064 282114258783410211 19457872431 19457872534 282539890
      282524523347194522 282526003402083252 19459330246 19459330356 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1060)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 282128298 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1061 : (∀ t : ℝ, 1000000 ≤ t → t < 282949222 → RtT 2 1 1 10 t) ∧ InvT 282949222
  282933417399107960 282934898583039411 ∧
    ((19460777958 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((282949222 : ℕ) : ℝ) ∧ Real.log
      ((282949222 : ℕ) : ℝ) ≤ ((19460778062 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1060
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1061 282539890 282524523347194522 282526003402083252 19459330246 19459330356 282949222
      282933417399107960 282934898583039411 19460777958 19460778062 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1061)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 282539890 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1062 : (∀ t : ℝ, 1000000 ≤ t → t < 283355992 → RtT 2 1 1 10 t) ∧ InvT 283355992
  283339403100212705 283340885484404774 ∧
    ((19462214535 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((283355992 : ℕ) : ℝ) ∧ Real.log
      ((283355992 : ℕ) : ℝ) ≤ ((19462214643 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1061
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1062 282949222 282933417399107960 282934898583039411 19460777958 19460778062 283355992
      283339403100212705 283340885484404774 19462214535 19462214643 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1062)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 282949222 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1063 : (∀ t : ℝ, 1000000 ≤ t → t < 283757338 → RtT 2 1 1 10 t) ∧ InvT 283757338
  283742830028311120 283744313588492835 ∧
    ((19463629932 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((283757338 : ℕ) : ℝ) ∧ Real.log
      ((283757338 : ℕ) : ℝ) ≤ ((19463630038 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1062
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1063 283355992 283339403100212705 283340885484404774 19462214535 19462214643 283757338
      283742830028311120 283744313588492835 19463629932 19463630038 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1063)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 283355992 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1064 : (∀ t : ℝ, 1000000 ≤ t → t < 284161390 → RtT 2 1 1 10 t) ∧ InvT 284161390
  284145371515731457 284146856210688790 ∧
    ((19465052858 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((284161390 : ℕ) : ℝ) ∧ Real.log
      ((284161390 : ℕ) : ℝ) ≤ ((19465052963 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1063
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1064 283757338 283742830028311120 283744313588492835 19463629932 19463630038 284161390
      284145371515731457 284146856210688790 19465052858 19465052963 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1064)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 283757338 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1065 : (∀ t : ℝ, 1000000 ≤ t → t < 284570837 → RtT 2 1 1 10 t) ∧ InvT 284570837
  284552653263348899 284554139165613038 ∧
    ((19466492714 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((284570837 : ℕ) : ℝ) ∧ Real.log
      ((284570837 : ℕ) : ℝ) ≤ ((19466492821 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1064
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1065 284161390 284145371515731457 284146856210688790 19465052858 19465052963 284570837
      284552653263348899 284554139165613038 19466492714 19466492821 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1065)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 284161390 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1066 : (∀ t : ℝ, 1000000 ≤ t → t < 284982007 → RtT 2 1 1 10 t) ∧ InvT 284982007
  284962729500553423 284964216574193444 ∧
    ((19467936548 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((284982007 : ℕ) : ℝ) ∧ Real.log
      ((284982007 : ℕ) : ℝ) ≤ ((19467936657 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1065
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1066 284570837 284552653263348899 284554139165613038 19466492714 19466492821 284982007
      284962729500553423 284964216574193444 19467936548 19467936657 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1066)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 284570837 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1067 : (∀ t : ℝ, 1000000 ≤ t → t < 285394357 → RtT 2 1 1 10 t) ∧ InvT 285394357
  285374121303236767 285375609367854887 ∧
    ((19469382441 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((285394357 : ℕ) : ℝ) ∧ Real.log
      ((285394357 : ℕ) : ℝ) ≤ ((19469382540 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1066
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1067 284982007 284962729500553423 284964216574193444 19467936548 19467936657 285394357
      285374121303236767 285375609367854887 19469382441 19469382540 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1067)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 284982007 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1068 : (∀ t : ℝ, 1000000 ≤ t → t < 285799318 → RtT 2 1 1 10 t) ∧ InvT 285799318
  285779059827660482 285780548844924360 ∧
    ((19470800389 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((285799318 : ℕ) : ℝ) ∧ Real.log
      ((285799318 : ℕ) : ℝ) ≤ ((19470800487 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1067
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1068 285394357 285374121303236767 285375609367854887 19469382441 19469382540 285799318
      285779059827660482 285780548844924360 19470800389 19470800487 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1068)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 285394357 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1069 : (∀ t : ℝ, 1000000 ≤ t → t < 286205419 → RtT 2 1 1 10 t) ∧ InvT 286205419
  286185020851338686 286186510858374415 ∧
    ((19472220309 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((286205419 : ℕ) : ℝ) ∧ Real.log
      ((286205419 : ℕ) : ℝ) ≤ ((19472220409 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1068
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1069 285799318 285779059827660482 285780548844924360 19470800389 19470800487 286205419
      286185020851338686 286186510858374415 19472220309 19472220409 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1069)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 285799318 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1070 : (∀ t : ℝ, 1000000 ≤ t → t < 286608726 → RtT 2 1 1 10 t) ∧ InvT 286608726
  286587428411385183 286588919329443125 ∧
    ((19473628472 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((286608726 : ℕ) : ℝ) ∧ Real.log
      ((286608726 : ℕ) : ℝ) ≤ ((19473628568 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1069
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1070 286205419 286185020851338686 286186510858374415 19472220309 19472220409 286608726
      286587428411385183 286588919329443125 19473628472 19473628568 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1070)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 286205419 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1071 : (∀ t : ℝ, 1000000 ≤ t → t < 287009179 → RtT 2 1 1 10 t) ∧ InvT 287009179
  286987002251537311 286988494014115548 ∧
    ((19475024709 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((287009179 : ℕ) : ℝ) ∧ Real.log
      ((287009179 : ℕ) : ℝ) ≤ ((19475024802 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1070
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1071 286608726 286587428411385183 286588919329443125 19473628472 19473628568 287009179
      286987002251537311 286988494014115548 19475024709 19475024802 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1071)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 286608726 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1072 : (∀ t : ℝ, 1000000 ≤ t → t < 287420140 → RtT 2 1 1 10 t) ∧ InvT 287420140
  287399848454339661 287401341199659087 ∧
    ((19476455555 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((287420140 : ℕ) : ℝ) ∧ Real.log
      ((287420140 : ℕ) : ℝ) ≤ ((19476455655 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1071
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1072 287009179 286987002251537311 286988494014115548 19475024709 19475024802 287420140
      287399848454339661 287401341199659087 19476455555 19476455655 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1072)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 287009179 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1073 : (∀ t : ℝ, 1000000 ≤ t → t < 287827800 → RtT 2 1 1 10 t) ∧ InvT 287827800
  287807154410652593 287808648146366956 ∧
    ((19477872895 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((287827800 : ℕ) : ℝ) ∧ Real.log
      ((287827800 : ℕ) : ℝ) ≤ ((19477872994 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1072
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1073 287420140 287399848454339661 287401341199659087 19476455555 19476455655 287827800
      287807154410652593 287808648146366956 19477872895 19477872994 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1073)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 287420140 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1074 : (∀ t : ℝ, 1000000 ≤ t → t < 288230893 → RtT 2 1 1 10 t) ∧ InvT 288230893
  288209698084014429 288211192785616290 ∧
    ((19479272380 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((288230893 : ℕ) : ℝ) ∧ Real.log
      ((288230893 : ℕ) : ℝ) ≤ ((19479272479 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1073
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1074 287827800 287807154410652593 287808648146366956 19477872895 19477872994 288230893
      288209698084014429 288211192785616290 19479272380 19479272479 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1074)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 287827800 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1075 : (∀ t : ℝ, 1000000 ≤ t → t < 288640677 → RtT 2 1 1 10 t) ∧ InvT 288640677
  288621192827649779 288622688471178943 ∧
    ((19480693090 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((288640677 : ℕ) : ℝ) ∧ Real.log
      ((288640677 : ℕ) : ℝ) ≤ ((19480693190 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1074
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1075 288230893 288209698084014429 288211192785616290 19479272380 19479272479 288640677
      288621192827649779 288622688471178943 19480693090 19480693190 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1075)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 288230893 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1076 : (∀ t : ℝ, 1000000 ≤ t → t < 289051504 → RtT 2 1 1 10 t) ∧ InvT 289051504
  289033029203008048 289034525921822016 ∧
    ((19482115394 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((289051504 : ℕ) : ℝ) ∧ Real.log
      ((289051504 : ℕ) : ℝ) ≤ ((19482115496 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1075
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1076 288640677 288621192827649779 288622688471178943 19480693090 19480693190 289051504
      289033029203008048 289034525921822016 19482115394 19482115496 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1076)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 288640677 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1077 : (∀ t : ℝ, 1000000 ≤ t → t < 289465556 → RtT 2 1 1 10 t) ∧ InvT 289465556
  289445831007495800 289447328740072235 ∧
    ((19483546822 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((289465556 : ℕ) : ℝ) ∧ Real.log
      ((289465556 : ℕ) : ℝ) ≤ ((19483546922 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1076
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1077 289051504 289033029203008048 289034525921822016 19482115394 19482115496 289465556
      289445831007495800 289447328740072235 19483546822 19483546922 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1077)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 289051504 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1078 : (∀ t : ℝ, 1000000 ≤ t → t < 289874339 → RtT 2 1 1 10 t) ∧ InvT 289874339
  289856928714603229 289858427556371003 ∧
    ((19484958021 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((289874339 : ℕ) : ℝ) ∧ Real.log
      ((289874339 : ℕ) : ℝ) ≤ ((19484958125 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1077
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1078 289465556 289445831007495800 289447328740072235 19483546822 19483546922 289874339
      289856928714603229 289858427556371003 19484958021 19484958125 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1078)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 289465556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1079 : (∀ t : ℝ, 1000000 ≤ t → t < 290286970 → RtT 2 1 1 10 t) ∧ InvT 290286970
  290266205133529034 290267705090196658 ∧
    ((19486380495 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((290286970 : ℕ) : ℝ) ∧ Real.log
      ((290286970 : ℕ) : ℝ) ≤ ((19486380595 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1078
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1079 289874339 289856928714603229 289858427556371003 19484958021 19484958125 290286970
      290266205133529034 290267705090196658 19486380495 19486380595 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1079)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 289874339 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
