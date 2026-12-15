/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieve
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0000
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0006
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0012
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0018
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0024
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0030
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0036
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0042
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0048
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0054
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0060
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0066
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0072
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0078
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0084
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0090
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0096
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0102
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0108
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0114
public import LeanPool.TernaryGoldbach.Prelim.SmallPsiTableMain

/-! Sieve estimates for checkpoints 0 through 119. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg0 : (∀ t : ℝ, 1000000 ≤ t → t < 1032132 → RtT 2 1 1 10 t) ∧ InvT 1032132 1030890953206146
  1030917701922544 ∧
    ((13847124276 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1032132 : ℕ) : ℝ) ∧ Real.log ((1032132 :
      ℕ) : ℝ) ≤ ((13847149988 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨-, ⟨i1, i2, -, -⟩, L0, H0⟩ := SmallTab.stage117
  have I0 : InvT 1000000 998471582592719 998496396556575 := ⟨i1, i2⟩
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs0 1000000 998471582592719 998496396556575 13815509781 13815511333 1032132 1030890953206146
      1030917701922544 13847124276 13847149988 (by norm_num) I0 L0 H0 (resEqT_spec chunk0)
  exact ⟨fun t h1 h2 => R t (by exact_mod_cast h1) h2, I, L, H⟩

theorem stg1 : (∀ t : ℝ, 1000000 ≤ t → t < 1061239 → RtT 2 1 1 10 t) ∧ InvT 1061239 1059637885000526
  1059666140147451 ∧
    ((13874937949 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1061239 : ℕ) : ℝ) ∧ Real.log ((1061239 :
      ℕ) : ℝ) ≤ ((13874957362 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg0
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1 1032132 1030890953206146 1030917701922544 13847124276 13847149988 1061239 1059637885000526
      1059666140147451 13874937949 13874957362 (by norm_num) I0 L0 H0 (resEqT_spec chunk1)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1032132 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg2 : (∀ t : ℝ, 1000000 ≤ t → t < 1078985 → RtT 2 1 1 10 t) ∧ InvT 1078985 1077297091310499
  1077325885743294 ∧
    ((13891527907 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1078985 : ℕ) : ℝ) ∧ Real.log ((1078985 :
      ℕ) : ℝ) ≤ ((13891534778 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs2 1061239 1059637885000526 1059666140147451 13874937949 13874957362 1078985 1077297091310499
      1077325885743294 13891527907 13891534778 (by norm_num) I0 L0 H0 (resEqT_spec chunk2)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1061239 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg3 : (∀ t : ℝ, 1000000 ≤ t → t < 1101206 → RtT 2 1 1 10 t) ∧ InvT 1101206 1099664431046989
  1099694083262168 ∧
    ((13911911123 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1101206 : ℕ) : ℝ) ∧ Real.log ((1101206 :
      ℕ) : ℝ) ≤ ((13911921875 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg2
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs3 1078985 1077297091310499 1077325885743294 13891527907 13891534778 1101206 1099664431046989
      1099694083262168 13911911123 13911921875 (by norm_num) I0 L0 H0 (resEqT_spec chunk3)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1078985 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg4 : (∀ t : ℝ, 1000000 ≤ t → t < 1134324 → RtT 2 1 1 10 t) ∧ InvT 1134324 1133171214517105
  1133202704907491 ∧
    ((13941536335 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1134324 : ℕ) : ℝ) ∧ Real.log ((1134324 :
      ℕ) : ℝ) ≤ ((13941558544 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg3
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs4 1101206 1099664431046989 1099694083262168 13911911123 13911921875 1134324 1133171214517105
      1133202704907491 13941536335 13941558544 (by norm_num) I0 L0 H0 (resEqT_spec chunk4)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1101206 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg5 : (∀ t : ℝ, 1000000 ≤ t → t < 1166771 → RtT 2 1 1 10 t) ∧ InvT 1166771 1165743434262604
  1165776632469636 ∧
    ((13969740801 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1166771 : ℕ) : ℝ) ∧ Real.log ((1166771 :
      ℕ) : ℝ) ≤ ((13969760531 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg4
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs5 1134324 1133171214517105 1133202704907491 13941536335 13941558544 1166771 1165743434262604
      1165776632469636 13969740801 13969760531 (by norm_num) I0 L0 H0 (resEqT_spec chunk5)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1134324 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg6 : (∀ t : ℝ, 1000000 ≤ t → t < 1202026 → RtT 2 1 1 10 t) ∧ InvT 1202026 1201207533744426
  1201242694171240 ∧
    ((13999508056 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1202026 : ℕ) : ℝ) ∧ Real.log ((1202026 :
      ℕ) : ℝ) ≤ ((13999530000 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg5
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs6 1166771 1165743434262604 1165776632469636 13969740801 13969760531 1202026 1201207533744426
      1201242694171240 13999508056 13999530000 (by norm_num) I0 L0 H0 (resEqT_spec chunk6)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1166771 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg7 : (∀ t : ℝ, 1000000 ≤ t → t < 1242258 → RtT 2 1 1 10 t) ∧ InvT 1242258 1240913883222352
  1240951437348461 ∧
    ((14032427734 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1242258 : ℕ) : ℝ) ∧ Real.log ((1242258 :
      ℕ) : ℝ) ≤ ((14032454774 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg6
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs7 1202026 1201207533744426 1201242694171240 13999508056 13999530000 1242258 1240913883222352
      1240951437348461 14032427734 14032454774 (by norm_num) I0 L0 H0 (resEqT_spec chunk7)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1202026 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg8 : (∀ t : ℝ, 1000000 ≤ t → t < 1281962 → RtT 2 1 1 10 t) ∧ InvT 1281962 1280781544016391
  1280821389541184 ∧
    ((14063889955 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1281962 : ℕ) : ℝ) ∧ Real.log ((1281962 :
      ℕ) : ℝ) ≤ ((14063914603 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg7
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs8 1242258 1240913883222352 1240951437348461 14032427734 14032454774 1281962 1280781544016391
      1280821389541184 14063889955 14063914603 (by norm_num) I0 L0 H0 (resEqT_spec chunk8)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1242258 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg9 : (∀ t : ℝ, 1000000 ≤ t → t < 1324193 → RtT 2 1 1 10 t) ∧ InvT 1324193 1323063208222819
  1323105536166067 ∧
    ((14096300878 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1324193 : ℕ) : ℝ) ∧ Real.log ((1324193 :
      ℕ) : ℝ) ≤ ((14096326676 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg8
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs9 1281962 1280781544016391 1280821389541184 14063889955 14063914603 1324193 1323063208222819
      1323105536166067 14096300878 14096326676 (by norm_num) I0 L0 H0 (resEqT_spec chunk9)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1281962 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg10 : (∀ t : ℝ, 1000000 ≤ t → t < 1362025 → RtT 2 1 1 10 t) ∧ InvT 1362025
  1360553872828049 1360598116180311 ∧
    ((14124473443 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1362025 : ℕ) : ℝ) ∧ Real.log ((1362025 :
      ℕ) : ℝ) ≤ ((14124492807 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg9
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs10 1324193 1323063208222819 1323105536166067 14096300878 14096326676 1362025 1360553872828049
      1360598116180311 14124473443 14124492807 (by norm_num) I0 L0 H0 (resEqT_spec chunk10)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1324193 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg11 : (∀ t : ℝ, 1000000 ≤ t → t < 1397637 → RtT 2 1 1 10 t) ∧ InvT 1397637
  1396419913233807 1396465824527321 ∧
    ((14150285293 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1397637 : ℕ) : ℝ) ∧ Real.log ((1397637 :
      ℕ) : ℝ) ≤ ((14150301731 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg10
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs11 1362025 1360553872828049 1360598116180311 14124473443 14124492807 1397637 1396419913233807
      1396465824527321 14150285293 14150301731 (by norm_num) I0 L0 H0 (resEqT_spec chunk11)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1362025 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg12 : (∀ t : ℝ, 1000000 ≤ t → t < 1434050 → RtT 2 1 1 10 t) ∧ InvT 1434050
  1432620363535684 1432668001865757 ∧
    ((14176004854 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1434050 : ℕ) : ℝ) ∧ Real.log ((1434050 :
      ℕ) : ℝ) ≤ ((14176021484 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg11
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs12 1397637 1396419913233807 1396465824527321 14150285293 14150301731 1434050 1432620363535684
      1432668001865757 14176004854 14176021484 (by norm_num) I0 L0 H0 (resEqT_spec chunk12)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1397637 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg13 : (∀ t : ℝ, 1000000 ≤ t → t < 1478616 → RtT 2 1 1 10 t) ∧ InvT 1478616
  1477307623795486 1477357712034869 ∧
    ((14206605512 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1478616 : ℕ) : ℝ) ∧ Real.log ((1478616 :
      ℕ) : ℝ) ≤ ((14206628641 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg12
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs13 1434050 1432620363535684 1432668001865757 14176004854 14176021484 1478616 1477307623795486
      1477357712034869 14206605512 14206628641 (by norm_num) I0 L0 H0 (resEqT_spec chunk13)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1434050 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg14 : (∀ t : ℝ, 1000000 ≤ t → t < 1520220 → RtT 2 1 1 10 t) ∧ InvT 1520220
  1519328128870277 1519380340856243 ∧
    ((14234356027 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1520220 : ℕ) : ℝ) ∧ Real.log ((1520220 :
      ℕ) : ℝ) ≤ ((14234375214 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg13
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs14 1478616 1477307623795486 1477357712034869 14206605512 14206628641 1520220 1519328128870277
      1519380340856243 14234356027 14234375214 (by norm_num) I0 L0 H0 (resEqT_spec chunk14)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1478616 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg15 : (∀ t : ℝ, 1000000 ≤ t → t < 1566557 → RtT 2 1 1 10 t) ∧ InvT 1566557
  1565281656639472 1565336331528843 ∧
    ((14264379633 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1566557 : ℕ) : ℝ) ∧ Real.log ((1566557 :
      ℕ) : ℝ) ≤ ((14264401927 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg14
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs15 1520220 1519328128870277 1519380340856243 14234356027 14234375214 1566557 1565281656639472
      1565336331528843 14264379633 14264401927 (by norm_num) I0 L0 H0 (resEqT_spec chunk15)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1520220 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg16 : (∀ t : ℝ, 1000000 ≤ t → t < 1604617 → RtT 2 1 1 10 t) ∧ InvT 1604617
  1603270795729411 1603327142158166 ∧
    ((14288388462 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1604617 : ℕ) : ℝ) ∧ Real.log ((1604617 :
      ℕ) : ℝ) ≤ ((14288402853 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg15
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs16 1566557 1565281656639472 1565336331528843 14264379633 14264401927 1604617 1603270795729411
      1603327142158166 14288388462 14288402853 (by norm_num) I0 L0 H0 (resEqT_spec chunk16)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1566557 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg17 : (∀ t : ℝ, 1000000 ≤ t → t < 1642927 → RtT 2 1 1 10 t) ∧ InvT 1642927
  1641222906543415 1641280860238501 ∧
    ((14311983129 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1642927 : ℕ) : ℝ) ∧ Real.log ((1642927 :
      ℕ) : ℝ) ≤ ((14311996806 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg16
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs17 1604617 1603270795729411 1603327142158166 14288388462 14288402853 1642927 1641222906543415
      1641280860238501 14311983129 14311996806 (by norm_num) I0 L0 H0 (resEqT_spec chunk17)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1604617 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg18 : (∀ t : ℝ, 1000000 ≤ t → t < 1680652 → RtT 2 1 1 10 t) ∧ InvT 1680652
  1679293810431421 1679353311307751 ∧
    ((14334685927 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1680652 : ℕ) : ℝ) ∧ Real.log ((1680652 :
      ℕ) : ℝ) ≤ ((14334698816 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg17
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs18 1642927 1641222906543415 1641280860238501 14311983129 14311996806 1680652 1679293810431421
      1679353311307751 14334685927 14334698816 (by norm_num) I0 L0 H0 (resEqT_spec chunk18)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1642927 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg19 : (∀ t : ℝ, 1000000 ≤ t → t < 1722877 → RtT 2 1 1 10 t) ∧ InvT 1722877
  1721229679125510 1721291025070563 ∧
    ((14359498610 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1722877 : ℕ) : ℝ) ∧ Real.log ((1722877 :
      ℕ) : ℝ) ≤ ((14359513641 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg18
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs19 1680652 1679293810431421 1679353311307751 14334685927 14334698816 1722877 1721229679125510
      1721291025070563 14359498610 14359513641 (by norm_num) I0 L0 H0 (resEqT_spec chunk19)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1680652 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg20 : (∀ t : ℝ, 1000000 ≤ t → t < 1756108 → RtT 2 1 1 10 t) ∧ InvT 1756108
  1754479373144580 1754541858575934 ∧
    ((14378606018 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1756108 : ℕ) : ℝ) ∧ Real.log ((1756108 :
      ℕ) : ℝ) ≤ ((14378615092 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg19
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs20 1722877 1721229679125510 1721291025070563 14359498610 14359513641 1756108 1754479373144580
      1754541858575934 14378606018 14378615092 (by norm_num) I0 L0 H0 (resEqT_spec chunk20)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1722877 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg21 : (∀ t : ℝ, 1000000 ≤ t → t < 1781949 → RtT 2 1 1 10 t) ∧ InvT 1781949
  1780086239870005 1780149403656889 ∧
    ((14393215629 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1781949 : ℕ) : ℝ) ∧ Real.log ((1781949 :
      ℕ) : ℝ) ≤ ((14393220909 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg20
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs21 1756108 1754479373144580 1754541858575934 14378606018 14378615092 1781949 1780086239870005
      1780149403656889 14393215629 14393220909 (by norm_num) I0 L0 H0 (resEqT_spec chunk21)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1756108 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg22 : (∀ t : ℝ, 1000000 ≤ t → t < 1813180 → RtT 2 1 1 10 t) ∧ InvT 1813180
  1811381221028209 1811445346862848 ∧
    ((14410589027 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1813180 : ℕ) : ℝ) ∧ Real.log ((1813180 :
      ℕ) : ℝ) ≤ ((14410596512 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg21
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs22 1781949 1780086239870005 1780149403656889 14393215629 14393220909 1813180 1811381221028209
      1811445346862848 14410589027 14410596512 (by norm_num) I0 L0 H0 (resEqT_spec chunk22)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1781949 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg23 : (∀ t : ℝ, 1000000 ≤ t → t < 1849025 → RtT 2 1 1 10 t) ∧ InvT 1849025
  1847172003343013 1847237382294597 ∧
    ((14430164220 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1849025 : ℕ) : ℝ) ∧ Real.log ((1849025 :
      ℕ) : ℝ) ≤ ((14430173844 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg22
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs23 1813180 1811381221028209 1811445346862848 14410589027 14410596512 1849025 1847172003343013
      1847237382294597 14430164220 14430173844 (by norm_num) I0 L0 H0 (resEqT_spec chunk23)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1813180 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg24 : (∀ t : ℝ, 1000000 ≤ t → t < 1897056 → RtT 2 1 1 10 t) ∧ InvT 1897056
  1895713779085583 1895781373190387 ∧
    ((14455805484 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1897056 : ℕ) : ℝ) ∧ Real.log ((1897056 :
      ℕ) : ℝ) ≤ ((14455822054 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg23
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs24 1849025 1847172003343013 1847237382294597 14430164220 14430173844 1897056 1895713779085583
      1895781373190387 14455805484 14455822054 (by norm_num) I0 L0 H0 (resEqT_spec chunk24)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1849025 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg25 : (∀ t : ℝ, 1000000 ≤ t → t < 1948222 → RtT 2 1 1 10 t) ∧ InvT 1948222
  1947194186798941 1947264188688839 ∧
    ((14482419067 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1948222 : ℕ) : ℝ) ∧ Real.log ((1948222 :
      ℕ) : ℝ) ≤ ((14482436373 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg24
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs25 1897056 1895713779085583 1895781373190387 14455805484 14455822054 1948222 1947194186798941
      1947264188688839 14482419067 14482436373 (by norm_num) I0 L0 H0 (resEqT_spec chunk25)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1897056 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg26 : (∀ t : ℝ, 1000000 ≤ t → t < 1995732 → RtT 2 1 1 10 t) ∧ InvT 1995732
  1994068702857089 1994140694528422 ∧
    ((14506514261 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((1995732 : ℕ) : ℝ) ∧ Real.log ((1995732 :
      ℕ) : ℝ) ≤ ((14506528656 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg25
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs26 1948222 1947194186798941 1947264188688839 14482419067 14482436373 1995732 1994068702857089
      1994140694528422 14506514261 14506528656 (by norm_num) I0 L0 H0 (resEqT_spec chunk26)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1948222 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg27 : (∀ t : ℝ, 1000000 ≤ t → t < 2045962 → RtT 2 1 1 10 t) ∧ InvT 2045962
  2044753085956349 2044827286186378 ∧
    ((14531371022 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2045962 : ℕ) : ℝ) ∧ Real.log ((2045962 :
      ℕ) : ℝ) ≤ ((14531386283 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg26
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs27 1995732 1994068702857089 1994140694528422 14506514261 14506528656 2045962 2044753085956349
      2044827286186378 14531371022 14531386283 (by norm_num) I0 L0 H0 (resEqT_spec chunk27)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 1995732 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg28 : (∀ t : ℝ, 1000000 ≤ t → t < 2101319 → RtT 2 1 1 10 t) ∧ InvT 2101319
  2099876615432570 2099953383195785 ∧
    ((14558067016 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2101319 : ℕ) : ℝ) ∧ Real.log ((2101319 :
      ℕ) : ℝ) ≤ ((14558084589 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg27
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs28 2045962 2044753085956349 2044827286186378 14531371022 14531386283 2101319 2099876615432570
      2099953383195785 14558067016 14558084589 (by norm_num) I0 L0 H0 (resEqT_spec chunk28)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2045962 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg29 : (∀ t : ℝ, 1000000 ≤ t → t < 2158482 → RtT 2 1 1 10 t) ∧ InvT 2158482
  2157345691714609 2157425142570247 ∧
    ((14584906947 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2158482 : ℕ) : ℝ) ∧ Real.log ((2158482 :
      ℕ) : ℝ) ≤ ((14584924566 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg28
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs29 2101319 2099876615432570 2099953383195785 14558067016 14558084589 2158482 2157345691714609
      2157425142570247 14584906947 14584924566 (by norm_num) I0 L0 H0 (resEqT_spec chunk29)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2101319 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg30 : (∀ t : ℝ, 1000000 ≤ t → t < 2211126 → RtT 2 1 1 10 t) ∧ InvT 2211126
  2209894007893380 2209975662791023 ∧
    ((14609005237 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2211126 : ℕ) : ℝ) ∧ Real.log ((2211126 :
      ℕ) : ℝ) ≤ ((14609019658 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg29
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs30 2158482 2157345691714609 2157425142570247 14584906947 14584924566 2211126 2209894007893380
      2209975662791023 14609005237 14609019658 (by norm_num) I0 L0 H0 (resEqT_spec chunk30)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2158482 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg31 : (∀ t : ℝ, 1000000 ≤ t → t < 2265215 → RtT 2 1 1 10 t) ∧ InvT 2265215
  2263742977118788 2263826896037655 ∧
    ((14633173043 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2265215 : ℕ) : ℝ) ∧ Real.log ((2265215 :
      ℕ) : ℝ) ≤ ((14633187432 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg30
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs31 2211126 2209894007893380 2209975662791023 14609005237 14609019658 2265215 2263742977118788
      2263826896037655 14633173043 14633187432 (by norm_num) I0 L0 H0 (resEqT_spec chunk31)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2211126 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg32 : (∀ t : ℝ, 1000000 ≤ t → t < 2321032 → RtT 2 1 1 10 t) ∧ InvT 2321032
  2319335376167870 2319421655779070 ∧
    ((14657515174 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2321032 : ℕ) : ℝ) ∧ Real.log ((2321032 :
      ℕ) : ℝ) ≤ ((14657529775 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg31
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs32 2265215 2263742977118788 2263826896037655 14633173043 14633187432 2321032 2319335376167870
      2319421655779070 14657515174 14657529775 (by norm_num) I0 L0 H0 (resEqT_spec chunk32)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2265215 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg33 : (∀ t : ℝ, 1000000 ≤ t → t < 2365310 → RtT 2 1 1 10 t) ∧ InvT 2365310
  2363409165070829 2363496895998481 ∧
    ((14676415260 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2365310 : ℕ) : ℝ) ∧ Real.log ((2365310 :
      ℕ) : ℝ) ≤ ((14676424039 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg32
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs33 2321032 2319335376167870 2319421655779070 14657515174 14657529775 2365310 2363409165070829
      2363496895998481 14676415260 14676424039 (by norm_num) I0 L0 H0 (resEqT_spec chunk33)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2321032 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg34 : (∀ t : ℝ, 1000000 ≤ t → t < 2410275 → RtT 2 1 1 10 t) ∧ InvT 2410275
  2408097421780613 2408186604595674 ∧
    ((14695247039 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2410275 : ℕ) : ℝ) ∧ Real.log ((2410275 :
      ℕ) : ℝ) ≤ ((14695255777 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg33
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs34 2365310 2363409165070829 2363496895998481 14676415260 14676424039 2410275 2408097421780613
      2408186604595674 14695247039 14695255777 (by norm_num) I0 L0 H0 (resEqT_spec chunk34)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2365310 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg35 : (∀ t : ℝ, 1000000 ≤ t → t < 2450308 → RtT 2 1 1 10 t) ∧ InvT 2450308
  2448178558559014 2448268885710117 ∧
    ((14711720901 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2450308 : ℕ) : ℝ) ∧ Real.log ((2450308 :
      ℕ) : ℝ) ≤ ((14711727676 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg34
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs35 2410275 2408097421780613 2408186604595674 14695247039 14695255777 2450308 2448178558559014
      2448268885710117 14711720901 14711727676 (by norm_num) I0 L0 H0 (resEqT_spec chunk35)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2410275 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg36 : (∀ t : ℝ, 1000000 ≤ t → t < 2490620 → RtT 2 1 1 10 t) ∧ InvT 2490620
  2488466346001033 2488557811336514 ∧
    ((14728038925 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2490620 : ℕ) : ℝ) ∧ Real.log ((2490620 :
      ℕ) : ℝ) ≤ ((14728045547 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg35
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs36 2450308 2448178558559014 2448268885710117 14711720901 14711727676 2490620 2488466346001033
      2488557811336514 14728038925 14728045547 (by norm_num) I0 L0 H0 (resEqT_spec chunk36)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2450308 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg37 : (∀ t : ℝ, 1000000 ≤ t → t < 2527967 → RtT 2 1 1 10 t) ∧ InvT 2527967
  2525835179147566 2525927603627168 ∧
    ((14742923237 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2527967 : ℕ) : ℝ) ∧ Real.log ((2527967 :
      ℕ) : ℝ) ≤ ((14742928726 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg36
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs37 2490620 2488466346001033 2488557811336514 14728038925 14728045547 2527967 2525835179147566
      2525927603627168 14742923237 14742928726 (by norm_num) I0 L0 H0 (resEqT_spec chunk37)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2490620 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg38 : (∀ t : ℝ, 1000000 ≤ t → t < 2567759 → RtT 2 1 1 10 t) ∧ InvT 2567759
  2565484650621530 2565578146262289 ∧
    ((14758541057 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2567759 : ℕ) : ℝ) ∧ Real.log ((2567759 :
      ℕ) : ℝ) ≤ ((14758547126 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg37
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs38 2527967 2525835179147566 2525927603627168 14742923237 14742928726 2567759 2565484650621530
      2565578146262289 14758541057 14758547126 (by norm_num) I0 L0 H0 (resEqT_spec chunk38)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2527967 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg39 : (∀ t : ℝ, 1000000 ≤ t → t < 2616329 → RtT 2 1 1 10 t) ∧ InvT 2616329
  2614395109983151 2614490200371648 ∧
    ((14777278307 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2616329 : ℕ) : ℝ) ∧ Real.log ((2616329 :
      ℕ) : ℝ) ≤ ((14777287190 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg38
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs39 2567759 2565484650621530 2565578146262289 14758541057 14758547126 2616329 2614395109983151
      2614490200371648 14777278307 14777287190 (by norm_num) I0 L0 H0 (resEqT_spec chunk39)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2567759 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg40 : (∀ t : ℝ, 1000000 ≤ t → t < 2668897 → RtT 2 1 1 10 t) ∧ InvT 2668897
  2667155241410529 2667252150636372 ∧
    ((14797170908 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2668897 : ℕ) : ℝ) ∧ Real.log ((2668897 :
      ℕ) : ℝ) ≤ ((14797180769 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg39
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs40 2616329 2614395109983151 2614490200371648 14777278307 14777287190 2668897 2667155241410529
      2667252150636372 14797170908 14797180769 (by norm_num) I0 L0 H0 (resEqT_spec chunk40)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2616329 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg41 : (∀ t : ℝ, 1000000 ≤ t → t < 2726324 → RtT 2 1 1 10 t) ∧ InvT 2726324
  2724608771234745 2724707785812753 ∧
    ((14818459149 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2726324 : ℕ) : ℝ) ∧ Real.log ((2726324 :
      ℕ) : ℝ) ≤ ((14818470330 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg40
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs41 2668897 2667155241410529 2667252150636372 14797170908 14797180769 2726324 2724608771234745
      2724707785812753 14818459149 14818470330 (by norm_num) I0 L0 H0 (resEqT_spec chunk41)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2668897 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg42 : (∀ t : ℝ, 1000000 ≤ t → t < 2777806 → RtT 2 1 1 10 t) ∧ InvT 2777806
  2775734532333333 2775835183108715 ∧
    ((14837167701 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2777806 : ℕ) : ℝ) ∧ Real.log ((2777806 :
      ℕ) : ℝ) ≤ ((14837176229 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg41
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs42 2726324 2724608771234745 2724707785812753 14818459149 14818470330 2777806 2775734532333333
      2775835183108715 14837167701 14837176229 (by norm_num) I0 L0 H0 (resEqT_spec chunk42)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2726324 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg43 : (∀ t : ℝ, 1000000 ≤ t → t < 2829752 → RtT 2 1 1 10 t) ∧ InvT 2829752
  2828097274087860 2828199619802946 ∧
    ((14855695291 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2829752 : ℕ) : ℝ) ∧ Real.log ((2829752 :
      ℕ) : ℝ) ≤ ((14855703977 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg42
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs43 2777806 2775734532333333 2775835183108715 14837167701 14837176229 2829752 2828097274087860
      2828199619802946 14855695291 14855703977 (by norm_num) I0 L0 H0 (resEqT_spec chunk43)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2777806 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg44 : (∀ t : ℝ, 1000000 ≤ t → t < 2889650 → RtT 2 1 1 10 t) ∧ InvT 2889650
  2887977021041450 2888081511772518 ∧
    ((14876640570 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2889650 : ℕ) : ℝ) ∧ Real.log ((2889650 :
      ℕ) : ℝ) ≤ ((14876651319 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg43
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs44 2829752 2828097274087860 2828199619802946 14855695291 14855703977 2889650 2887977021041450
      2888081511772518 14876640570 14876651319 (by norm_num) I0 L0 H0 (resEqT_spec chunk44)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2829752 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg45 : (∀ t : ℝ, 1000000 ≤ t → t < 2950973 → RtT 2 1 1 10 t) ∧ InvT 2950973
  2948924075871347 2949030746512534 ∧
    ((14897640120 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((2950973 : ℕ) : ℝ) ∧ Real.log ((2950973 :
      ℕ) : ℝ) ≤ ((14897650893 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg44
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs45 2889650 2887977021041450 2888081511772518 14876640570 14876651319 2950973 2948924075871347
      2949030746512534 14897640120 14897650893 (by norm_num) I0 L0 H0 (resEqT_spec chunk45)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2889650 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg46 : (∀ t : ℝ, 1000000 ≤ t → t < 3005397 → RtT 2 1 1 10 t) ∧ InvT 3005397
  3003571759671810 3003680129949772 ∧
    ((14915916118 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3005397 : ℕ) : ℝ) ∧ Real.log ((3005397 :
      ℕ) : ℝ) ≤ ((14915924347 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg45
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs46 2950973 2948924075871347 2949030746512534 14897640120 14897650893 3005397 3003571759671810
      3003680129949772 14915916118 14915924347 (by norm_num) I0 L0 H0 (resEqT_spec chunk46)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 2950973 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg47 : (∀ t : ℝ, 1000000 ≤ t → t < 3056974 → RtT 2 1 1 10 t) ∧ InvT 3056974
  3054463394382489 3054573259570214 ∧
    ((14932932522 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3056974 : ℕ) : ℝ) ∧ Real.log ((3056974 :
      ℕ) : ℝ) ≤ ((14932939675 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg46
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs47 3005397 3003571759671810 3003680129949772 14915916118 14915924347 3056974 3054463394382489
      3054573259570214 14932932522 14932939675 (by norm_num) I0 L0 H0 (resEqT_spec chunk47)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3005397 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg48 : (∀ t : ℝ, 1000000 ≤ t → t < 3100771 → RtT 2 1 1 10 t) ∧ InvT 3100771
  3098341707351191 3098452673058525 ∧
    ((14947158722 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3100771 : ℕ) : ℝ) ∧ Real.log ((3100771 :
      ℕ) : ℝ) ≤ ((14947163979 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg47
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs48 3056974 3054463394382489 3054573259570214 14932932522 14932939675 3100771 3098341707351191
      3098452673058525 14947158722 14947163979 (by norm_num) I0 L0 H0 (resEqT_spec chunk48)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3056974 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg49 : (∀ t : ℝ, 1000000 ≤ t → t < 3153817 → RtT 2 1 1 10 t) ∧ InvT 3153817
  3151717631039328 3151830131466800 ∧
    ((14964120437 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3153817 : ℕ) : ℝ) ∧ Real.log ((3153817 :
      ℕ) : ℝ) ≤ ((14964127609 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg48
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs49 3100771 3098341707351191 3098452673058525 14947158722 14947163979 3153817 3151717631039328
      3151830131466800 14964120437 14964127609 (by norm_num) I0 L0 H0 (resEqT_spec chunk49)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3100771 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg50 : (∀ t : ℝ, 1000000 ≤ t → t < 3214486 → RtT 2 1 1 10 t) ∧ InvT 3214486
  3212989084412832 3213103563554546 ∧
    ((14983173539 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3214486 : ℕ) : ℝ) ∧ Real.log ((3214486 :
      ℕ) : ℝ) ≤ ((14983182514 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg49
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs50 3153817 3151717631039328 3151830131466800 14964120437 14964127609 3214486 3212989084412832
      3213103563554546 14983173539 14983182514 (by norm_num) I0 L0 H0 (resEqT_spec chunk50)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3153817 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg51 : (∀ t : ℝ, 1000000 ≤ t → t < 3267696 → RtT 2 1 1 10 t) ∧ InvT 3267696
  3266462605252224 3266578568623639 ∧
    ((14999592399 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3267696 : ℕ) : ℝ) ∧ Real.log ((3267696 :
      ℕ) : ℝ) ≤ ((14999599017 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg50
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs51 3214486 3212989084412832 3213103563554546 14983173539 14983182514 3267696 3266462605252224
      3266578568623639 14999592399 14999599017 (by norm_num) I0 L0 H0 (resEqT_spec chunk51)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3214486 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg52 : (∀ t : ℝ, 1000000 ≤ t → t < 3321652 → RtT 2 1 1 10 t) ∧ InvT 3321652
  3320144705539879 3320262156922643 ∧
    ((15015969464 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3321652 : ℕ) : ℝ) ∧ Real.log ((3321652 :
      ℕ) : ℝ) ≤ ((15015976150 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg51
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs52 3267696 3266462605252224 3266578568623639 14999592399 14999599017 3321652 3320144705539879
      3320262156922643 15015969464 15015976150 (by norm_num) I0 L0 H0 (resEqT_spec chunk52)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3267696 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg53 : (∀ t : ℝ, 1000000 ≤ t → t < 3386896 → RtT 2 1 1 10 t) ∧ InvT 3386896
  3385160022267666 3385279611098044 ∧
    ((15035419725 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3386896 : ℕ) : ℝ) ∧ Real.log ((3386896 :
      ℕ) : ℝ) ≤ ((15035429133 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg52
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs53 3321652 3320144705539879 3320262156922643 15015969464 15015976150 3386896 3385160022267666
      3385279611098044 15035419725 15035429133 (by norm_num) I0 L0 H0 (resEqT_spec chunk53)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3321652 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg54 : (∀ t : ℝ, 1000000 ≤ t → t < 3445396 → RtT 2 1 1 10 t) ∧ InvT 3445396
  3444462765194279 3444584089131464 ∧
    ((15052545753 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3445396 : ℕ) : ℝ) ∧ Real.log ((3445396 :
      ℕ) : ℝ) ≤ ((15052553060 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg53
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs54 3386896 3385160022267666 3385279611098044 15035419725 15035429133 3445396 3444462765194279
      3444584089131464 15052545753 15052553060 (by norm_num) I0 L0 H0 (resEqT_spec chunk54)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3386896 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg55 : (∀ t : ℝ, 1000000 ≤ t → t < 3503326 → RtT 2 1 1 10 t) ∧ InvT 3503326
  3500955416642951 3501078360723637 ∧
    ((15069219806 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3503326 : ℕ) : ℝ) ∧ Real.log ((3503326 :
      ℕ) : ℝ) ≤ ((15069226918 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg54
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs55 3445396 3444462765194279 3444584089131464 15052545753 15052553060 3503326 3500955416642951
      3501078360723637 15069219806 15069226918 (by norm_num) I0 L0 H0 (resEqT_spec chunk55)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3445396 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg56 : (∀ t : ℝ, 1000000 ≤ t → t < 3547173 → RtT 2 1 1 10 t) ∧ InvT 3547173
  3544221449536238 3544345342028001 ∧
    ((15081659511 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3547173 : ℕ) : ℝ) ∧ Real.log ((3547173 :
      ℕ) : ℝ) ≤ ((15081663498 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg55
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs56 3503326 3500955416642951 3501078360723637 15069219806 15069226918 3547173 3544221449536238
      3544345342028001 15081659511 15081663498 (by norm_num) I0 L0 H0 (resEqT_spec chunk56)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3503326 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg57 : (∀ t : ℝ, 1000000 ≤ t → t < 3578568 → RtT 2 1 1 10 t) ∧ InvT 3578568
  3575494630310112 3575618985809675 ∧
    ((15090472297 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3578568 : ℕ) : ℝ) ∧ Real.log ((3578568 :
      ℕ) : ℝ) ≤ ((15090474261 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg56
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs57 3547173 3544221449536238 3544345342028001 15081659511 15081663498 3578568 3575494630310112
      3575618985809675 15090472297 15090474261 (by norm_num) I0 L0 H0 (resEqT_spec chunk57)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3547173 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg58 : (∀ t : ℝ, 1000000 ≤ t → t < 3608349 → RtT 2 1 1 10 t) ∧ InvT 3608349
  3605653551744877 3605778330799168 ∧
    ((15098760004 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3608349 : ℕ) : ℝ) ∧ Real.log ((3608349 :
      ℕ) : ℝ) ≤ ((15098761763 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg57
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs58 3578568 3575494630310112 3575618985809675 15090472297 15090474261 3608349 3605653551744877
      3605778330799168 15098760004 15098761763 (by norm_num) I0 L0 H0 (resEqT_spec chunk58)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3578568 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg59 : (∀ t : ℝ, 1000000 ≤ t → t < 3662789 → RtT 2 1 1 10 t) ∧ InvT 3662789
  3659914172811122 3660040359212320 ∧
    ((15113732547 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3662789 : ℕ) : ℝ) ∧ Real.log ((3662789 :
      ℕ) : ℝ) ≤ ((15113738329 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg58
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs59 3608349 3605653551744877 3605778330799168 15098760004 15098761763 3662789 3659914172811122
      3660040359212320 15113732547 15113738329 (by norm_num) I0 L0 H0 (resEqT_spec chunk59)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3608349 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg60 : (∀ t : ℝ, 1000000 ≤ t → t < 3717659 → RtT 2 1 1 10 t) ∧ InvT 3717659
  3715408092264238 3715535684927530 ∧
    ((15128601903 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3717659 : ℕ) : ℝ) ∧ Real.log ((3717659 :
      ℕ) : ℝ) ≤ ((15128607551 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg59
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs60 3662789 3659914172811122 3660040359212320 15113732547 15113738329 3717659 3715408092264238
      3715535684927530 15128601903 15128607551 (by norm_num) I0 L0 H0 (resEqT_spec chunk60)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3662789 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg61 : (∀ t : ℝ, 1000000 ≤ t → t < 3785766 → RtT 2 1 1 10 t) ∧ InvT 3785766
  3783359923635572 3783489590591995 ∧
    ((15146754712 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3785766 : ℕ) : ℝ) ∧ Real.log ((3785766 :
      ℕ) : ℝ) ≤ ((15146762894 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg60
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs61 3717659 3715408092264238 3715535684927530 15128601903 15128607551 3785766 3783359923635572
      3783489590591995 15146754712 15146762894 (by norm_num) I0 L0 H0 (resEqT_spec chunk61)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3717659 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg62 : (∀ t : ℝ, 1000000 ≤ t → t < 3851282 → RtT 2 1 1 10 t) ∧ InvT 3851282
  3849224166447274 3849355745715035 ∧
    ((15163912944 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3851282 : ℕ) : ℝ) ∧ Real.log ((3851282 :
      ℕ) : ℝ) ≤ ((15163920338 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg61
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs62 3785766 3783359923635572 3783489590591995 15146754712 15146762894 3851282 3849224166447274
      3849355745715035 15163912944 15163920338 (by norm_num) I0 L0 H0 (resEqT_spec chunk62)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3785766 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg63 : (∀ t : ℝ, 1000000 ≤ t → t < 3920807 → RtT 2 1 1 10 t) ∧ InvT 3920807
  3918639187009065 3918772839693246 ∧
    ((15181804127 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3920807 : ℕ) : ℝ) ∧ Real.log ((3920807 :
      ℕ) : ℝ) ≤ ((15181811989 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg62
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs63 3851282 3849224166447274 3849355745715035 15163912944 15163920338 3920807 3918639187009065
      3918772839693246 15181804127 15181811989 (by norm_num) I0 L0 H0 (resEqT_spec chunk63)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3851282 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg64 : (∀ t : ℝ, 1000000 ≤ t → t < 3993544 → RtT 2 1 1 10 t) ∧ InvT 3993544
  3991038211178994 3991174094085230 ∧
    ((15200185430 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((3993544 : ℕ) : ℝ) ∧ Real.log ((3993544 :
      ℕ) : ℝ) ≤ ((15200193800 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg63
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs64 3920807 3918639187009065 3918772839693246 15181804127 15181811989 3993544 3991038211178994
      3991174094085230 15200185430 15200193800 (by norm_num) I0 L0 H0 (resEqT_spec chunk64)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3920807 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg65 : (∀ t : ℝ, 1000000 ≤ t → t < 4053130 → RtT 2 1 1 10 t) ∧ InvT 4053130
  4051199000592605 4051336392742190 ∧
    ((15214997224 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4053130 : ℕ) : ℝ) ∧ Real.log ((4053130 :
      ℕ) : ℝ) ≤ ((15215002736 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg64
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs65 3993544 3991038211178994 3991174094085230 15200185430 15200193800 4053130 4051199000592605
      4051336392742190 15214997224 15215002736 (by norm_num) I0 L0 H0 (resEqT_spec chunk65)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 3993544 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg66 : (∀ t : ℝ, 1000000 ≤ t → t < 4130240 → RtT 2 1 1 10 t) ∧ InvT 4130240
  4127928980203953 4128068773460299 ∧
    ((15233841732 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4130240 : ℕ) : ℝ) ∧ Real.log ((4130240 :
      ℕ) : ℝ) ≤ ((15233850422 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg65
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs66 4053130 4051199000592605 4051336392742190 15214997224 15215002736 4130240 4127928980203953
      4128068773460299 15233841732 15233850422 (by norm_num) I0 L0 H0 (resEqT_spec chunk66)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4053130 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg67 : (∀ t : ℝ, 1000000 ≤ t → t < 4194894 → RtT 2 1 1 10 t) ∧ InvT 4194894
  4192781499479548 4192922984743129 ∧
    ((15249375627 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4194894 : ℕ) : ℝ) ∧ Real.log ((4194894 :
      ℕ) : ℝ) ≤ ((15249381634 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg66
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs67 4130240 4127928980203953 4128068773460299 15233841732 15233850422 4194894 4192781499479548
      4192922984743129 15249375627 15249381634 (by norm_num) I0 L0 H0 (resEqT_spec chunk67)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4130240 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg68 : (∀ t : ℝ, 1000000 ≤ t → t < 4270991 → RtT 2 1 1 10 t) ∧ InvT 4270991
  4268553459128397 4268697203881374 ∧
    ((15267352476 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4270991 : ℕ) : ℝ) ∧ Real.log ((4270991 :
      ℕ) : ℝ) ≤ ((15267360416 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg67
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs68 4194894 4192781499479548 4192922984743129 15249375627 15249381634 4270991 4268553459128397
      4268697203881374 15267352476 15267360416 (by norm_num) I0 L0 H0 (resEqT_spec chunk68)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4194894 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg69 : (∀ t : ℝ, 1000000 ≤ t → t < 4327209 → RtT 2 1 1 10 t) ∧ InvT 4327209
  4324379063475906 4324524026271798 ∧
    ((15280431206 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4327209 : ℕ) : ℝ) ∧ Real.log ((4327209 :
      ℕ) : ℝ) ≤ ((15280435437 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg68
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs69 4270991 4268553459128397 4268697203881374 15267352476 15267360416 4327209 4324379063475906
      4324524026271798 15280431206 15280435437 (by norm_num) I0 L0 H0 (resEqT_spec chunk69)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4270991 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg70 : (∀ t : ℝ, 1000000 ≤ t → t < 4371053 → RtT 2 1 1 10 t) ∧ InvT 4371053
  4367713015723430 4367858714333384 ∧
    ((15290513221 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4371053 : ℕ) : ℝ) ∧ Real.log ((4371053 :
      ℕ) : ℝ) ≤ ((15290515777 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg69
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs70 4327209 4324379063475906 4324524026271798 15280431206 15280435437 4371053 4367713015723430
      4367858714333384 15290513221 15290515777 (by norm_num) I0 L0 H0 (resEqT_spec chunk70)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4327209 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg71 : (∀ t : ℝ, 1000000 ≤ t → t < 4409613 → RtT 2 1 1 10 t) ∧ InvT 4409613
  4406072239088864 4406218502119120 ∧
    ((15299296495 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4409613 : ℕ) : ℝ) ∧ Real.log ((4409613 :
      ℕ) : ℝ) ≤ ((15299298480 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg70
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs71 4371053 4367713015723430 4367858714333384 15290513221 15290515777 4409613 4406072239088864
      4406218502119120 15299296495 15299298480 (by norm_num) I0 L0 H0 (resEqT_spec chunk71)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4371053 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg72 : (∀ t : ℝ, 1000000 ≤ t → t < 4460050 → RtT 2 1 1 10 t) ∧ InvT 4460050
  4457680058811622 4457827366959174 ∧
    ((15310668767 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4460050 : ℕ) : ℝ) ∧ Real.log ((4460050 :
      ℕ) : ℝ) ≤ ((15310672302 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg71
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs72 4409613 4406072239088864 4406218502119120 15299296495 15299298480 4460050 4457680058811622
      4457827366959174 15310668767 15310672302 (by norm_num) I0 L0 H0 (resEqT_spec chunk72)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4409613 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg73 : (∀ t : ℝ, 1000000 ≤ t → t < 4536909 → RtT 2 1 1 10 t) ∧ InvT 4536909
  4534228906000765 4534378376261573 ∧
    ((15327752895 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4536909 : ℕ) : ℝ) ∧ Real.log ((4536909 :
      ℕ) : ℝ) ≤ ((15327760104 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg72
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs73 4460050 4457680058811622 4457827366959174 15310668767 15310672302 4536909 4534228906000765
      4534378376261573 15327752895 15327760104 (by norm_num) I0 L0 H0 (resEqT_spec chunk73)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4460050 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg74 : (∀ t : ℝ, 1000000 ≤ t → t < 4602939 → RtT 2 1 1 10 t) ∧ InvT 4602939
  4600367949934467 4600518995779910 ∧
    ((15342202985 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4602939 : ℕ) : ℝ) ∧ Real.log ((4602939 :
      ℕ) : ℝ) ≤ ((15342208157 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg73
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs74 4536909 4534228906000765 4534378376261573 15327752895 15327760104 4602939 4600367949934467
      4600518995779910 15342202985 15342208157 (by norm_num) I0 L0 H0 (resEqT_spec chunk74)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4536909 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg75 : (∀ t : ℝ, 1000000 ≤ t → t < 4670475 → RtT 2 1 1 10 t) ∧ InvT 4670475
  4667582488798697 4667735163914163 ∧
    ((15356768688 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4670475 : ℕ) : ℝ) ∧ Real.log ((4670475 :
      ℕ) : ℝ) ≤ ((15356773985 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg74
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs75 4602939 4600367949934467 4600518995779910 15342202985 15342208157 4670475 4667582488798697
      4667735163914163 15356768688 15356773985 (by norm_num) I0 L0 H0 (resEqT_spec chunk75)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4602939 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg76 : (∀ t : ℝ, 1000000 ≤ t → t < 4745056 → RtT 2 1 1 10 t) ∧ InvT 4745056
  4742730147992706 4742884788947715 ∧
    ((15372610653 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4745056 : ℕ) : ℝ) ∧ Real.log ((4745056 :
      ℕ) : ℝ) ≤ ((15372616935 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg75
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs76 4670475 4667582488798697 4667735163914163 15356768688 15356773985 4745056 4742730147992706
      4742884788947715 15372610653 15372616935 (by norm_num) I0 L0 H0 (resEqT_spec chunk76)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4670475 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg77 : (∀ t : ℝ, 1000000 ≤ t → t < 4812263 → RtT 2 1 1 10 t) ∧ InvT 4812263
  4809415668517862 4809571860571964 ∧
    ((15386675575 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4812263 : ℕ) : ℝ) ∧ Real.log ((4812263 :
      ℕ) : ℝ) ≤ ((15386680446 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg76
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs77 4745056 4742730147992706 4742884788947715 15372610653 15372616935 4812263 4809415668517862
      4809571860571964 15386675575 15386680446 (by norm_num) I0 L0 H0 (resEqT_spec chunk77)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4745056 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg78 : (∀ t : ℝ, 1000000 ≤ t → t < 4876727 → RtT 2 1 1 10 t) ∧ InvT 4876727
  4873928433924957 4874086037027697 ∧
    ((15399982654 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4876727 : ℕ) : ℝ) ∧ Real.log ((4876727 :
      ℕ) : ℝ) ≤ ((15399987056 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg77
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs78 4812263 4809415668517862 4809571860571964 15386675575 15386680446 4876727 4873928433924957
      4874086037027697 15399982654 15399987056 (by norm_num) I0 L0 H0 (resEqT_spec chunk78)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4812263 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg79 : (∀ t : ℝ, 1000000 ≤ t → t < 4958538 → RtT 2 1 1 10 t) ∧ InvT 4958538
  4956592769620369 4956752635389004 ∧
    ((15416618043 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((4958538 : ℕ) : ℝ) ∧ Real.log ((4958538 :
      ℕ) : ℝ) ≤ ((15416624949 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg78
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs79 4876727 4873928433924957 4874086037027697 15399982654 15399987056 4958538 4956592769620369
      4956752635389004 15416618043 15416624949 (by norm_num) I0 L0 H0 (resEqT_spec chunk79)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4876727 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg80 : (∀ t : ℝ, 1000000 ≤ t → t < 5027668 → RtT 2 1 1 10 t) ∧ InvT 5027668
  5026013322480302 5026174771475040 ∧
    ((15430464465 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5027668 : ℕ) : ℝ) ∧ Real.log ((5027668 :
      ℕ) : ℝ) ≤ ((15430469163 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg79
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs80 4958538 4956592769620369 4956752635389004 15416618043 15416624949 5027668 5026013322480302
      5026174771475040 15430464465 15430469163 (by norm_num) I0 L0 H0 (resEqT_spec chunk80)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 4958538 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg81 : (∀ t : ℝ, 1000000 ≤ t → t < 5104512 → RtT 2 1 1 10 t) ∧ InvT 5104512
  5102677944045229 5102841293519282 ∧
    ((15445632562 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5104512 : ℕ) : ℝ) ∧ Real.log ((5104512 :
      ℕ) : ℝ) ≤ ((15445638260 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg80
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs81 5027668 5026013322480302 5026174771475040 15430464465 15430469163 5104512 5102677944045229
      5102841293519282 15445632562 15445638260 (by norm_num) I0 L0 H0 (resEqT_spec chunk81)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5027668 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg82 : (∀ t : ℝ, 1000000 ≤ t → t < 5187991 → RtT 2 1 1 10 t) ∧ InvT 5187991
  5185663534136410 5185829082414479 ∧
    ((15461853859 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5187991 : ℕ) : ℝ) ∧ Real.log ((5187991 :
      ℕ) : ℝ) ≤ ((15461860323 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg81
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs82 5104512 5102677944045229 5102841293519282 15445632562 15445638260 5187991 5185663534136410
      5185829082414479 15461853859 15461860323 (by norm_num) I0 L0 H0 (resEqT_spec chunk82)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5104512 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg83 : (∀ t : ℝ, 1000000 ≤ t → t < 5270038 → RtT 2 1 1 10 t) ∧ InvT 5270038
  5268177927624126 5268345599984677 ∧
    ((15477545100 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5270038 : ℕ) : ℝ) ∧ Real.log ((5270038 :
      ℕ) : ℝ) ≤ ((15477551165 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg82
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs83 5187991 5185663534136410 5185829082414479 15461853859 15461860323 5270038 5268177927624126
      5268345599984677 15477545100 15477551165 (by norm_num) I0 L0 H0 (resEqT_spec chunk83)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5187991 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg84 : (∀ t : ℝ, 1000000 ≤ t → t < 5346286 → RtT 2 1 1 10 t) ∧ InvT 5346286
  5344687286173433 5344856751966968 ∧
    ((15491910112 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5346286 : ℕ) : ℝ) ∧ Real.log ((5346286 :
      ℕ) : ℝ) ≤ ((15491915233 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg83
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs84 5270038 5268177927624126 5268345599984677 15477545100 15477551165 5346286 5344687286173433
      5344856751966968 15491910112 15491915233 (by norm_num) I0 L0 H0 (resEqT_spec chunk84)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5270038 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg85 : (∀ t : ℝ, 1000000 ≤ t → t < 5424120 → RtT 2 1 1 10 t) ∧ InvT 5424120
  5422228790460192 5422400082110761 ∧
    ((15506363649 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5424120 : ℕ) : ℝ) ∧ Real.log ((5424120 :
      ℕ) : ℝ) ≤ ((15506368816 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg84
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs85 5346286 5344687286173433 5344856751966968 15491910112 15491915233 5424120 5422228790460192
      5422400082110761 15506363649 15506368816 (by norm_num) I0 L0 H0 (resEqT_spec chunk85)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5346286 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg86 : (∀ t : ℝ, 1000000 ≤ t → t < 5503192 → RtT 2 1 1 10 t) ∧ InvT 5503192
  5501207685494716 5501380837131273 ∧
    ((15520836262 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5503192 : ℕ) : ℝ) ∧ Real.log ((5503192 :
      ℕ) : ℝ) ≤ ((15520841428 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg85
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs86 5424120 5422228790460192 5422400082110761 15506363649 15506368816 5503192 5501207685494716
      5501380837131273 15520836262 15520841428 (by norm_num) I0 L0 H0 (resEqT_spec chunk86)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5424120 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg87 : (∀ t : ℝ, 1000000 ≤ t → t < 5589492 → RtT 2 1 1 10 t) ∧ InvT 5589492
  5586769468961770 5586944785441461 ∧
    ((15536395977 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5589492 : ℕ) : ℝ) ∧ Real.log ((5589492 :
      ℕ) : ℝ) ≤ ((15536401956 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg86
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs87 5503192 5501207685494716 5501380837131273 15520836262 15520841428 5589492 5586769468961770
      5586944785441461 15536395977 15536401956 (by norm_num) I0 L0 H0 (resEqT_spec chunk87)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5503192 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg88 : (∀ t : ℝ, 1000000 ≤ t → t < 5664704 → RtT 2 1 1 10 t) ∧ InvT 5664704
  5661561956531711 5661738909018931 ∧
    ((15549762979 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5664704 : ℕ) : ℝ) ∧ Real.log ((5664704 :
      ℕ) : ℝ) ≤ ((15549767418 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg87
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs88 5589492 5586769468961770 5586944785441461 15536395977 15536401956 5664704 5661561956531711
      5661738909018931 15549762979 15549767418 (by norm_num) I0 L0 H0 (resEqT_spec chunk88)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5589492 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg89 : (∀ t : ℝ, 1000000 ≤ t → t < 5729377 → RtT 2 1 1 10 t) ∧ InvT 5729377
  5726598799892451 5726776972441889 ∧
    ((15561115727 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5729377 : ℕ) : ℝ) ∧ Real.log ((5729377 :
      ℕ) : ℝ) ≤ ((15561118988 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg88
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs89 5664704 5661561956531711 5661738909018931 15549762979 15549767418 5729377 5726598799892451
      5726776972441889 15561115727 15561118988 (by norm_num) I0 L0 H0 (resEqT_spec chunk89)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5664704 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg90 : (∀ t : ℝ, 1000000 ≤ t → t < 5795391 → RtT 2 1 1 10 t) ∧ InvT 5795391
  5791901132732684 5792080540797095 ∧
    ((15572571864 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5795391 : ℕ) : ℝ) ∧ Real.log ((5795391 :
      ℕ) : ℝ) ≤ ((15572575145 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg89
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs90 5729377 5726598799892451 5726776972441889 15561115727 15561118988 5795391 5791901132732684
      5792080540797095 15572571864 15572575145 (by norm_num) I0 L0 H0 (resEqT_spec chunk90)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5729377 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg91 : (∀ t : ℝ, 1000000 ≤ t → t < 5845475 → RtT 2 1 1 10 t) ∧ InvT 5845475
  5841715617753541 5841895723098634 ∧
    ((15581177485 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5845475 : ℕ) : ℝ) ∧ Real.log ((5845475 :
      ℕ) : ℝ) ≤ ((15581179349 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg90
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs91 5795391 5791901132732684 5792080540797095 15572571864 15572575145 5845475 5841715617753541
      5841895723098634 15581177485 15581179349 (by norm_num) I0 L0 H0 (resEqT_spec chunk91)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5795391 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg92 : (∀ t : ℝ, 1000000 ≤ t → t < 5894526 → RtT 2 1 1 10 t) ∧ InvT 5894526
  5891230004698385 5891410789560781 ∧
    ((15589533784 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5894526 : ℕ) : ℝ) ∧ Real.log ((5894526 :
      ℕ) : ℝ) ≤ ((15589535580 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg91
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs92 5845475 5841715617753541 5841895723098634 15581177485 15581179349 5894526 5891230004698385
      5891410789560781 15589533784 15589535580 (by norm_num) I0 L0 H0 (resEqT_spec chunk92)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5845475 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg93 : (∀ t : ℝ, 1000000 ≤ t → t < 5976500 → RtT 2 1 1 10 t) ∧ InvT 5976500
  5973406434763274 5973589079144034 ∧
    ((15603343260 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((5976500 : ℕ) : ℝ) ∧ Real.log ((5976500 :
      ℕ) : ℝ) ≤ ((15603348086 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg92
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs93 5894526 5891230004698385 5891410789560781 15589533784 15589535580 5976500 5973406434763274
      5973589079144034 15603343260 15603348086 (by norm_num) I0 L0 H0 (resEqT_spec chunk93)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5894526 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg94 : (∀ t : ℝ, 1000000 ≤ t → t < 6054766 → RtT 2 1 1 10 t) ∧ InvT 6054766
  6051813873730409 6051998176188164 ∧
    ((15616354174 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6054766 : ℕ) : ℝ) ∧ Real.log ((6054766 :
      ℕ) : ℝ) ≤ ((15616358404 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg93
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs94 5976500 5973406434763274 5973589079144034 15603343260 15603348086 6054766 6051813873730409
      6051998176188164 15616354174 15616358404 (by norm_num) I0 L0 H0 (resEqT_spec chunk94)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 5976500 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg95 : (∀ t : ℝ, 1000000 ≤ t → t < 6125687 → RtT 2 1 1 10 t) ∧ InvT 6125687
  6122472424419823 6122658057777933 ∧
    ((15627999796 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6125687 : ℕ) : ℝ) ∧ Real.log ((6125687 :
      ℕ) : ℝ) ≤ ((15628003145 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg94
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs95 6054766 6051813873730409 6051998176188164 15616354174 15616358404 6125687 6122472424419823
      6122658057777933 15627999796 15628003145 (by norm_num) I0 L0 H0 (resEqT_spec chunk95)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6054766 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg96 : (∀ t : ℝ, 1000000 ≤ t → t < 6197989 → RtT 2 1 1 10 t) ∧ InvT 6197989
  6194684539654239 6194871545068519 ∧
    ((15639733724 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6197989 : ℕ) : ℝ) ∧ Real.log ((6197989 :
      ℕ) : ℝ) ≤ ((15639737161 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg95
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs96 6125687 6122472424419823 6122658057777933 15627999796 15628003145 6197989 6194684539654239
      6194871545068519 15639733724 15639737161 (by norm_num) I0 L0 H0 (resEqT_spec chunk96)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6125687 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg97 : (∀ t : ℝ, 1000000 ≤ t → t < 6261375 → RtT 2 1 1 10 t) ∧ InvT 6261375
  6257904782746354 6258092831324938 ∧
    ((15649909071 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6261375 : ℕ) : ℝ) ∧ Real.log ((6261375 :
      ℕ) : ℝ) ≤ ((15649911667 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg96
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs97 6197989 6194684539654239 6194871545068519 15639733724 15639737161 6261375 6257904782746354
      6258092831324938 15649909071 15649911667 (by norm_num) I0 L0 H0 (resEqT_spec chunk97)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6197989 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg98 : (∀ t : ℝ, 1000000 ≤ t → t < 6347753 → RtT 2 1 1 10 t) ∧ InvT 6347753
  6344955143483256 6345145148725772 ∧
    ((15663609058 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6347753 : ℕ) : ℝ) ∧ Real.log ((6347753 :
      ℕ) : ℝ) ≤ ((15663613840 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg97
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs98 6261375 6257904782746354 6258092831324938 15649909071 15649911667 6347753 6344955143483256
      6345145148725772 15663609058 15663613840 (by norm_num) I0 L0 H0 (resEqT_spec chunk98)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6261375 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg99 : (∀ t : ℝ, 1000000 ≤ t → t < 6421442 → RtT 2 1 1 10 t) ∧ InvT 6421442
  6418005186259430 6418196587222066 ∧
    ((15675151580 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6421442 : ℕ) : ℝ) ∧ Real.log ((6421442 :
      ℕ) : ℝ) ≤ ((15675154941 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg98
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs99 6347753 6344955143483256 6345145148725772 15663609058 15663613840 6421442 6418005186259430
      6418196587222066 15675151580 15675154941 (by norm_num) I0 L0 H0 (resEqT_spec chunk99)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6347753 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg100 : (∀ t : ℝ, 1000000 ≤ t → t < 6478349 → RtT 2 1 1 10 t) ∧ InvT 6478349
  6474545333099948 6474737538364984 ∧
    ((15683975285 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6478349 : ℕ) : ℝ) ∧ Real.log ((6478349 :
      ℕ) : ℝ) ≤ ((15683977222 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg99
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs100 6421442 6418005186259430 6418196587222066 15675151580 15675154941 6478349 6474545333099948
      6474737538364984 15683975285 15683977222 (by norm_num) I0 L0 H0 (resEqT_spec chunk100)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6421442 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg101 : (∀ t : ℝ, 1000000 ≤ t → t < 6533293 → RtT 2 1 1 10 t) ∧ InvT 6533293
  6529689003843959 6529881958143570 ∧
    ((15692420763 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6533293 : ℕ) : ℝ) ∧ Real.log ((6533293 :
      ℕ) : ℝ) ≤ ((15692422562 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg100
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs101 6478349 6474545333099948 6474737538364984 15683975285 15683977222 6533293 6529689003843959
      6529881958143570 15692420763 15692422562 (by norm_num) I0 L0 H0 (resEqT_spec chunk101)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6478349 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg102 : (∀ t : ℝ, 1000000 ≤ t → t < 6594550 → RtT 2 1 1 10 t) ∧ InvT 6594550
  6591236914897021 6591430797384935 ∧
    ((15701753013 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6594550 : ℕ) : ℝ) ∧ Real.log ((6594550 :
      ℕ) : ℝ) ≤ ((15701755204 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg101
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs102 6533293 6529689003843959 6529881958143570 15692420763 15692422562 6594550 6591236914897021
      6591430797384935 15701753013 15701755204 (by norm_num) I0 L0 H0 (resEqT_spec chunk102)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6533293 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg103 : (∀ t : ℝ, 1000000 ≤ t → t < 6667034 → RtT 2 1 1 10 t) ∧ InvT 6667034
  6663285188317131 6663480348265200 ∧
    ((15712684144 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6667034 : ℕ) : ℝ) ∧ Real.log ((6667034 :
      ℕ) : ℝ) ≤ ((15712687140 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg102
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs103 6594550 6591236914897021 6591430797384935 15701753013 15701755204 6667034 6663285188317131
      6663480348265200 15712684144 15712687140 (by norm_num) I0 L0 H0 (resEqT_spec chunk103)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6594550 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg104 : (∀ t : ℝ, 1000000 ≤ t → t < 6725774 → RtT 2 1 1 10 t) ∧ InvT 6725774
  6722569692432693 6722765697354802 ∧
    ((15721456593 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6725774 : ℕ) : ℝ) ∧ Real.log ((6725774 :
      ℕ) : ℝ) ≤ ((15721458548 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg103
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs104 6667034 6663285188317131 6663480348265200 15712684144 15712687140 6725774 6722569692432693
      6722765697354802 15721456593 15721458548 (by norm_num) I0 L0 H0 (resEqT_spec chunk104)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6667034 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg105 : (∀ t : ℝ, 1000000 ≤ t → t < 6800977 → RtT 2 1 1 10 t) ∧ InvT 6800977
  6797429620785097 6797626967824639 ∧
    ((15732575296 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6800977 : ℕ) : ℝ) ∧ Real.log ((6800977 :
      ℕ) : ℝ) ≤ ((15732578374 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg104
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs105 6725774 6722569692432693 6722765697354802 15721456593 15721458548 6800977 6797429620785097
      6797626967824639 15732575296 15732578374 (by norm_num) I0 L0 H0 (resEqT_spec chunk105)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6725774 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg106 : (∀ t : ℝ, 1000000 ≤ t → t < 6880594 → RtT 2 1 1 10 t) ∧ InvT 6880594
  6877820671638006 6878019535731438 ∧
    ((15744213835 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6880594 : ℕ) : ℝ) ∧ Real.log ((6880594 :
      ℕ) : ℝ) ≤ ((15744217256 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg105
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs106 6800977 6797429620785097 6797626967824639 15732575296 15732578374 6880594 6877820671638006
      6878019535731438 15744213835 15744217256 (by norm_num) I0 L0 H0 (resEqT_spec chunk106)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6800977 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg107 : (∀ t : ℝ, 1000000 ≤ t → t < 6980100 → RtT 2 1 1 10 t) ∧ InvT 6980100
  6977746438603553 6977947602619221 ∧
    ((15758571259 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((6980100 : ℕ) : ℝ) ∧ Real.log ((6980100 :
      ℕ) : ℝ) ≤ ((15758576347 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg106
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs107 6880594 6877820671638006 6878019535731438 15744213835 15744217256 6980100 6977746438603553
      6977947602619221 15758571259 15758576347 (by norm_num) I0 L0 H0 (resEqT_spec chunk107)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6880594 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg108 : (∀ t : ℝ, 1000000 ≤ t → t < 7069036 → RtT 2 1 1 10 t) ∧ InvT 7069036
  7066817246932135 7067020247808865 ∧
    ((15771232672 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7069036 : ℕ) : ℝ) ∧ Real.log ((7069036 :
      ℕ) : ℝ) ≤ ((15771236685 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg107
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs108 6980100 6977746438603553 6977947602619221 15758571259 15758576347 7069036 7066817246932135
      7067020247808865 15771232672 15771236685 (by norm_num) I0 L0 H0 (resEqT_spec chunk108)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 6980100 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg109 : (∀ t : ℝ, 1000000 ≤ t → t < 7147872 → RtT 2 1 1 10 t) ∧ InvT 7147872
  7145637184670958 7145841599050961 ∧
    ((15782323713 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7147872 : ℕ) : ℝ) ∧ Real.log ((7147872 :
      ℕ) : ℝ) ≤ ((15782326784 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg108
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs109 7069036 7066817246932135 7067020247808865 15771232672 15771236685 7147872 7145637184670958
      7145841599050961 15782323713 15782326784 (by norm_num) I0 L0 H0 (resEqT_spec chunk109)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7069036 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg110 : (∀ t : ℝ, 1000000 ≤ t → t < 7246662 → RtT 2 1 1 10 t) ∧ InvT 7246662
  7244176571693388 7244383146386203 ∧
    ((15796049172 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7246662 : ℕ) : ℝ) ∧ Real.log ((7246662 :
      ℕ) : ℝ) ≤ ((15796053840 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg109
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs110 7147872 7145637184670958 7145841599050961 15782323713 15782326784 7246662 7244176571693388
      7244383146386203 15796049172 15796053840 (by norm_num) I0 L0 H0 (resEqT_spec chunk110)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7147872 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg111 : (∀ t : ℝ, 1000000 ≤ t → t < 7341856 → RtT 2 1 1 10 t) ∧ InvT 7341856
  7339212164932260 7339420717840397 ∧
    ((15809100129 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7341856 : ℕ) : ℝ) ∧ Real.log ((7341856 :
      ℕ) : ℝ) ≤ ((15809104328 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg110
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs111 7246662 7244176571693388 7244383146386203 15796049172 15796053840 7341856 7339212164932260
      7339420717840397 15809100129 15809104328 (by norm_num) I0 L0 H0 (resEqT_spec chunk111)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7246662 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg112 : (∀ t : ℝ, 1000000 ≤ t → t < 7446556 → RtT 2 1 1 10 t) ∧ InvT 7446556
  7444088229998757 7444299150313868 ∧
    ((15823259739 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7446556 : ℕ) : ℝ) ∧ Real.log ((7446556 :
      ℕ) : ℝ) ≤ ((15823264661 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg111
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs112 7341856 7339212164932260 7339420717840397 15809100129 15809104328 7446556 7444088229998757
      7444299150313868 15823259739 15823264661 (by norm_num) I0 L0 H0 (resEqT_spec chunk112)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7341856 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg113 : (∀ t : ℝ, 1000000 ≤ t → t < 7544050 → RtT 2 1 1 10 t) ∧ InvT 7544050
  7540854746148641 7541067681527872 ∧
    ((15836267628 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7544050 : ℕ) : ℝ) ∧ Real.log ((7544050 :
      ℕ) : ℝ) ≤ ((15836271837 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg112
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs113 7446556 7444088229998757 7444299150313868 15823259739 15823264661 7544050 7540854746148641
      7541067681527872 15836267628 15836271837 (by norm_num) I0 L0 H0 (resEqT_spec chunk113)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7446556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg114 : (∀ t : ℝ, 1000000 ≤ t → t < 7640897 → RtT 2 1 1 10 t) ∧ InvT 7640897
  7637779081637481 7637993994478610 ∧
    ((15849023538 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7640897 : ℕ) : ℝ) ∧ Real.log ((7640897 :
      ℕ) : ℝ) ≤ ((15849027588 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg113
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs114 7544050 7540854746148641 7541067681527872 15836267628 15836271837 7640897 7637779081637481
      7637993994478610 15849023538 15849027588 (by norm_num) I0 L0 H0 (resEqT_spec chunk114)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7544050 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg115 : (∀ t : ℝ, 1000000 ≤ t → t < 7747817 → RtT 2 1 1 10 t) ∧ InvT 7747817
  7744504217901765 7744721487382798 ∧
    ((15862919293 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7747817 : ℕ) : ℝ) ∧ Real.log ((7747817 :
      ℕ) : ℝ) ≤ ((15862924074 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg114
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs115 7640897 7637779081637481 7637993994478610 15849023538 15849027588 7747817 7744504217901765
      7744721487382798 15862919293 15862924074 (by norm_num) I0 L0 H0 (resEqT_spec chunk115)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7640897 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg116 : (∀ t : ℝ, 1000000 ≤ t → t < 7837108 → RtT 2 1 1 10 t) ∧ InvT 7837108
  7833558266658301 7833777161382032 ∧
    ((15874378815 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7837108 : ℕ) : ℝ) ∧ Real.log ((7837108 :
      ℕ) : ℝ) ≤ ((15874382080 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg115
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs116 7747817 7744504217901765 7744721487382798 15862919293 15862924074 7837108 7833558266658301
      7833777161382032 15874378815 15874382080 (by norm_num) I0 L0 H0 (resEqT_spec chunk116)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7747817 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg117 : (∀ t : ℝ, 1000000 ≤ t → t < 7943912 → RtT 2 1 1 10 t) ∧ InvT 7943912
  7941104093257823 7941325301193904 ∧
    ((15887914120 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((7943912 : ℕ) : ℝ) ∧ Real.log ((7943912 :
      ℕ) : ℝ) ≤ ((15887918696 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg116
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs117 7837108 7833558266658301 7833777161382032 15874378815 15874382080 7943912 7941104093257823
      7941325301193904 15887914120 15887918696 (by norm_num) I0 L0 H0 (resEqT_spec chunk117)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7837108 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg118 : (∀ t : ℝ, 1000000 ≤ t → t < 8047895 → RtT 2 1 1 10 t) ∧ InvT 8047895
  8044575742602828 8044799092878944 ∧
    ((15900919034 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8047895 : ℕ) : ℝ) ∧ Real.log ((8047895 :
      ℕ) : ℝ) ≤ ((15900923215 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg117
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs118 7943912 7941104093257823 7941325301193904 15887914120 15887918696 8047895 8044575742602828
      8044799092878944 15900919034 15900923215 (by norm_num) I0 L0 H0 (resEqT_spec chunk118)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 7943912 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg119 : (∀ t : ℝ, 1000000 ≤ t → t < 8135567 → RtT 2 1 1 10 t) ∧ InvT 8135567
  8132028099135045 8132252974411804 ∧
    ((15911754515 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8135567 : ℕ) : ℝ) ∧ Real.log ((8135567 :
      ℕ) : ℝ) ≤ ((15911757471 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg118
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs119 8047895 8044575742602828 8044799092878944 15900919034 15900923215 8135567 8132028099135045
      8132252974411804 15911754515 15911757471 (by norm_num) I0 L0 H0 (resEqT_spec chunk119)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8047895 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
