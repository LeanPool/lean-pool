/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1080
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1081
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1086
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1091
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1096
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1101
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1106
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1111
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1113
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1117
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1122
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1127
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1132
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1137
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1142
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1147
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1152
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1157
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1162
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1167
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1172
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1177
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1179
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1182
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1183
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1185
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1190
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1194
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1196
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1197
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1198
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1199
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage08

/-! Sieve estimates for checkpoints 1080 through 1199. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg1080 : (∀ t : ℝ, 1000000 ≤ t → t < 290689635 → RtT 2 1 1 10 t) ∧ InvT 290689635
  290666469103914310 290667969984256915 ∧
    ((19487766659 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((290689635 : ℕ) : ℝ) ∧ Real.log
      ((290689635 : ℕ) : ℝ) ≤ ((19487766754 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1079
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1080 290286970 290266205133529034 290267705090196658 19486380495 19486380595 290689635
      290666469103914310 290667969984256915 19487766659 19487766754 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1080)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 290286970 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1081 : (∀ t : ℝ, 1000000 ≤ t → t < 291090339 → RtT 2 1 1 10 t) ∧ InvT 291090339
  291069977109189960 291071478886116016 ∧
    ((19489144175 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((291090339 : ℕ) : ℝ) ∧ Real.log
      ((291090339 : ℕ) : ℝ) ≤ ((19489144268 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1080
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1081 290689635 290666469103914310 290667969984256915 19487766659 19487766754 291090339
      291069977109189960 291071478886116016 19489144175 19489144268 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1081)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 290689635 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1082 : (∀ t : ℝ, 1000000 ≤ t → t < 291493314 → RtT 2 1 1 10 t) ∧ InvT 291493314
  291472850951170955 291474353750946365 ∧
    ((19490527577 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((291493314 : ℕ) : ℝ) ∧ Real.log
      ((291493314 : ℕ) : ℝ) ≤ ((19490527674 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1081
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1082 291090339 291069977109189960 291071478886116016 19489144175 19489144268 291493314
      291472850951170955 291474353750946365 19490527577 19490527674 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1082)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 291090339 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1083 : (∀ t : ℝ, 1000000 ≤ t → t < 291905245 → RtT 2 1 1 10 t) ∧ InvT 291905245
  291884856201057670 291886359965962272 ∧
    ((19491939757 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((291905245 : ℕ) : ℝ) ∧ Real.log
      ((291905245 : ℕ) : ℝ) ≤ ((19491939855 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1082
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1083 291493314 291472850951170955 291474353750946365 19490527577 19490527674 291905245
      291884856201057670 291886359965962272 19491939757 19491939855 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1083)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 291493314 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1084 : (∀ t : ℝ, 1000000 ≤ t → t < 292310908 → RtT 2 1 1 10 t) ∧ InvT 292310908
  292292699969466333 292294204856807651 ∧
    ((19493328495 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((292310908 : ℕ) : ℝ) ∧ Real.log
      ((292310908 : ℕ) : ℝ) ≤ ((19493328597 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1083
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1084 291905245 291884856201057670 291886359965962272 19491939757 19491939855 292310908
      292292699969466333 292294204856807651 19493328495 19493328597 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1084)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 291905245 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1085 : (∀ t : ℝ, 1000000 ≤ t → t < 292718102 → RtT 2 1 1 10 t) ∧ InvT 292718102
  292699637123911435 292701143174913986 ∧
    ((19494720543 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((292718102 : ℕ) : ℝ) ∧ Real.log
      ((292718102 : ℕ) : ℝ) ≤ ((19494720647 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1084
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1085 292310908 292292699969466333 292294204856807651 19493328495 19493328597 292718102
      292699637123911435 292701143174913986 19494720543 19494720647 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1085)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 292310908 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1086 : (∀ t : ℝ, 1000000 ≤ t → t < 293122849 → RtT 2 1 1 10 t) ∧ InvT 293122849
  293104263848962325 293105771004747551 ∧
    ((19496102309 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((293122849 : ℕ) : ℝ) ∧ Real.log
      ((293122849 : ℕ) : ℝ) ≤ ((19496102410 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1085
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1086 292718102 292699637123911435 292701143174913986 19494720543 19494720647 293122849
      293104263848962325 293105771004747551 19496102309 19496102410 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1086)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 292718102 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1087 : (∀ t : ℝ, 1000000 ≤ t → t < 293533357 → RtT 2 1 1 10 t) ∧ InvT 293533357
  293513540165620140 293515048412052357 ∧
    ((19497501793 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((293533357 : ℕ) : ℝ) ∧ Real.log
      ((293533357 : ℕ) : ℝ) ≤ ((19497501894 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1086
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1087 293122849 293104263848962325 293105771004747551 19496102309 19496102410 293533357
      293513540165620140 293515048412052357 19497501793 19497501894 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1087)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 293122849 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1088 : (∀ t : ℝ, 1000000 ≤ t → t < 293949748 → RtT 2 1 1 10 t) ∧ InvT 293949748
  293933199631439705 293934709011364765 ∧
    ((19498919336 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((293949748 : ℕ) : ℝ) ∧ Real.log
      ((293949748 : ℕ) : ℝ) ≤ ((19498919438 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1087
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1088 293533357 293513540165620140 293515048412052357 19497501793 19497501894 293949748
      293933199631439705 293934709011364765 19498919336 19498919438 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1088)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 293533357 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1089 : (∀ t : ℝ, 1000000 ≤ t → t < 294354216 → RtT 2 1 1 10 t) ∧ InvT 294354216
  294337113926718278 294338624494691990 ∧
    ((19500294367 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((294354216 : ℕ) : ℝ) ∧ Real.log
      ((294354216 : ℕ) : ℝ) ≤ ((19500294467 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1088
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1089 293949748 293933199631439705 293934709011364765 19498919336 19498919438 294354216
      294337113926718278 294338624494691990 19500294367 19500294467 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1089)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 293949748 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1090 : (∀ t : ℝ, 1000000 ≤ t → t < 294769300 → RtT 2 1 1 10 t) ∧ InvT 294769300
  294753381647410130 294754893420065367 ∧
    ((19501703526 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((294769300 : ℕ) : ℝ) ∧ Real.log
      ((294769300 : ℕ) : ℝ) ≤ ((19501703629 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1089
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1090 294354216 294337113926718278 294338624494691990 19500294367 19500294467 294769300
      294753381647410130 294754893420065367 19501703526 19501703629 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1090)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 294354216 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1091 : (∀ t : ℝ, 1000000 ≤ t → t < 295177340 → RtT 2 1 1 10 t) ∧ InvT 295177340
  295158543297994000 295160056221953900 ∧
    ((19503086834 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((295177340 : ℕ) : ℝ) ∧ Real.log
      ((295177340 : ℕ) : ℝ) ≤ ((19503086934 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1090
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1091 294769300 294753381647410130 294754893420065367 19501703526 19501703629 295177340
      295158543297994000 295160056221953900 19503086834 19503086934 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1091)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 294769300 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1092 : (∀ t : ℝ, 1000000 ≤ t → t < 295581441 → RtT 2 1 1 10 t) ∧ InvT 295581441
  295561978297455661 295563492270945227 ∧
    ((19504454914 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((295581441 : ℕ) : ℝ) ∧ Real.log
      ((295581441 : ℕ) : ℝ) ≤ ((19504455008 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1091
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1092 295177340 295158543297994000 295160056221953900 19503086834 19503086934 295581441
      295561978297455661 295563492270945227 19504454914 19504455008 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1092)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 295177340 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1093 : (∀ t : ℝ, 1000000 ≤ t → t < 295982313 → RtT 2 1 1 10 t) ∧ InvT 295982313
  295962164572271695 295963679577598025 ∧
    ((19505810210 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((295982313 : ℕ) : ℝ) ∧ Real.log
      ((295982313 : ℕ) : ℝ) ≤ ((19505810306 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1092
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1093 295581441 295561978297455661 295563492270945227 19504454914 19504455008 295982313
      295962164572271695 295963679577598025 19505810210 19505810306 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1093)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 295581441 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1094 : (∀ t : ℝ, 1000000 ≤ t → t < 296396263 → RtT 2 1 1 10 t) ∧ InvT 296396263
  296377711164146674 296379227273798149 ∧
    ((19507207794 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((296396263 : ℕ) : ℝ) ∧ Real.log
      ((296396263 : ℕ) : ℝ) ≤ ((19507207895 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1093
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1094 295982313 295962164572271695 295963679577598025 19505810210 19505810306 296396263
      296377711164146674 296379227273798149 19507207794 19507207895 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1094)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 295982313 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1095 : (∀ t : ℝ, 1000000 ≤ t → t < 296801327 → RtT 2 1 1 10 t) ∧ InvT 296801327
  296783260132619049 296784777379157229 ∧
    ((19508573489 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((296801327 : ℕ) : ℝ) ∧ Real.log
      ((296801327 : ℕ) : ℝ) ≤ ((19508573590 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1094
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1095 296396263 296377711164146674 296379227273798149 19507207794 19507207895 296801327
      296783260132619049 296784777379157229 19508573489 19508573590 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1095)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 296396263 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1096 : (∀ t : ℝ, 1000000 ≤ t → t < 297212000 → RtT 2 1 1 10 t) ∧ InvT 297212000
  297193071269876804 297194589593671936 ∧
    ((19509956199 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((297212000 : ℕ) : ℝ) ∧ Real.log
      ((297212000 : ℕ) : ℝ) ≤ ((19509956297 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1095
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1096 296801327 296783260132619049 296784777379157229 19508573489 19508573590 297212000
      297193071269876804 297194589593671936 19509956199 19509956297 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1096)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 296801327 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1097 : (∀ t : ℝ, 1000000 ≤ t → t < 297625258 → RtT 2 1 1 10 t) ∧ InvT 297625258
  297605759950167604 297607279407887402 ∧
    ((19511345678 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((297625258 : ℕ) : ℝ) ∧ Real.log
      ((297625258 : ℕ) : ℝ) ≤ ((19511345781 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1096
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1097 297212000 297193071269876804 297194589593671936 19509956199 19509956297 297625258
      297605759950167604 297607279407887402 19511345678 19511345781 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1097)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 297212000 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1098 : (∀ t : ℝ, 1000000 ≤ t → t < 298029042 → RtT 2 1 1 10 t) ∧ InvT 298029042
  298011590018615168 298013110564249187 ∧
    ((19512701447 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((298029042 : ℕ) : ℝ) ∧ Real.log
      ((298029042 : ℕ) : ℝ) ≤ ((19512701545 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1097
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1098 297625258 297605759950167604 297607279407887402 19511345678 19511345781 298029042
      298011590018615168 298013110564249187 19512701447 19512701545 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1098)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 297625258 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1099 : (∀ t : ℝ, 1000000 ≤ t → t < 298431215 → RtT 2 1 1 10 t) ∧ InvT 298431215
  298413662635854216 298415184295778247 ∧
    ((19514049979 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((298431215 : ℕ) : ℝ) ∧ Real.log
      ((298431215 : ℕ) : ℝ) ≤ ((19514050077 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1098
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1099 298029042 298011590018615168 298013110564249187 19512701447 19512701545 298431215
      298413662635854216 298415184295778247 19514049979 19514050077 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1099)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 298029042 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1100 : (∀ t : ℝ, 1000000 ≤ t → t < 298843486 → RtT 2 1 1 10 t) ∧ InvT 298843486
  298823042278701417 298824565058382814 ∧
    ((19515430487 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((298843486 : ℕ) : ℝ) ∧ Real.log
      ((298843486 : ℕ) : ℝ) ≤ ((19515430586 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1099
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1100 298431215 298413662635854216 298415184295778247 19514049979 19514050077 298843486
      298823042278701417 298824565058382814 19515430487 19515430586 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1100)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 298431215 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1101 : (∀ t : ℝ, 1000000 ≤ t → t < 299251395 → RtT 2 1 1 10 t) ∧ InvT 299251395
  299230265024825560 299231788755104826 ∧
    ((19516794516 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((299251395 : ℕ) : ℝ) ∧ Real.log
      ((299251395 : ℕ) : ℝ) ≤ ((19516794610 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1100
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1101 298843486 298823042278701417 298824565058382814 19515430487 19515430586 299251395
      299230265024825560 299231788755104826 19516794516 19516794610 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1101)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 298843486 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1102 : (∀ t : ℝ, 1000000 ≤ t → t < 299653457 → RtT 2 1 1 10 t) ∧ InvT 299653457
  299632519500065086 299634044186786586 ∧
    ((19518137175 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((299653457 : ℕ) : ℝ) ∧ Real.log
      ((299653457 : ℕ) : ℝ) ≤ ((19518137267 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1101
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1102 299251395 299230265024825560 299231788755104826 19516794516 19516794610 299653457
      299632519500065086 299634044186786586 19518137175 19518137267 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1102)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 299251395 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1103 : (∀ t : ℝ, 1000000 ≤ t → t < 300056132 → RtT 2 1 1 10 t) ∧ InvT 300056132
  300037475697698110 300039001419916741 ∧
    ((19519480074 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((300056132 : ℕ) : ℝ) ∧ Real.log
      ((300056132 : ℕ) : ℝ) ≤ ((19519480169 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1102
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1103 299653457 299632519500065086 299634044186786586 19518137175 19518137267 300056132
      300037475697698110 300039001419916741 19519480074 19519480169 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1103)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 299653457 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1104 : (∀ t : ℝ, 1000000 ≤ t → t < 300462290 → RtT 2 1 1 10 t) ∧ InvT 300462290
  300443884849447574 300445411656673686 ∧
    ((19520832764 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((300462290 : ℕ) : ℝ) ∧ Real.log
      ((300462290 : ℕ) : ℝ) ≤ ((19520832861 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1103
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1104 300056132 300037475697698110 300039001419916741 19519480074 19519480169 300462290
      300443884849447574 300445411656673686 19520832764 19520832861 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1104)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 300056132 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1105 : (∀ t : ℝ, 1000000 ≤ t → t < 300874919 → RtT 2 1 1 10 t) ∧ InvT 300874919
  300857076811273722 300858604737248604 ∧
    ((19522205139 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((300874919 : ℕ) : ℝ) ∧ Real.log
      ((300874919 : ℕ) : ℝ) ≤ ((19522205237 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1104
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1105 300462290 300443884849447574 300445411656673686 19520832764 19520832861 300874919
      300857076811273722 300858604737248604 19522205139 19522205237 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1105)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 300462290 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1106 : (∀ t : ℝ, 1000000 ≤ t → t < 301275257 → RtT 2 1 1 10 t) ∧ InvT 301275257
  301257451276304016 301258980340299185 ∧
    ((19523534831 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((301275257 : ℕ) : ℝ) ∧ Real.log
      ((301275257 : ℕ) : ℝ) ≤ ((19523534930 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1105
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1106 300874919 300857076811273722 300858604737248604 19522205139 19522205237 301275257
      301257451276304016 301258980340299185 19523534831 19523534930 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1106)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 300874919 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1107 : (∀ t : ℝ, 1000000 ≤ t → t < 301688158 → RtT 2 1 1 10 t) ∧ InvT 301688158
  301671032207030221 301672562480982981 ∧
    ((19524904400 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((301688158 : ℕ) : ℝ) ∧ Real.log
      ((301688158 : ℕ) : ℝ) ≤ ((19524904504 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1106
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1107 301275257 301257451276304016 301258980340299185 19523534831 19523534930 301688158
      301671032207030221 301672562480982981 19524904400 19524904504 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1107)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 301275257 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1108 : (∀ t : ℝ, 1000000 ≤ t → t < 302097576 → RtT 2 1 1 10 t) ∧ InvT 302097576
  302080268324497188 302081799784227964 ∧
    ((19526260573 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((302097576 : ℕ) : ℝ) ∧ Real.log
      ((302097576 : ℕ) : ℝ) ≤ ((19526260674 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1107
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1108 301688158 301671032207030221 301672562480982981 19524904400 19524904504 302097576
      302080268324497188 302081799784227964 19526260573 19526260674 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1108)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 301688158 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1109 : (∀ t : ℝ, 1000000 ≤ t → t < 302502953 → RtT 2 1 1 10 t) ∧ InvT 302502953
  302484611906266970 302486144524260610 ∧
    ((19527601545 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((302502953 : ℕ) : ℝ) ∧ Real.log
      ((302502953 : ℕ) : ℝ) ≤ ((19527601648 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1108
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1109 302097576 302080268324497188 302081799784227964 19526260573 19526260674 302502953
      302484611906266970 302486144524260610 19527601545 19527601648 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1109)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 302097576 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1110 : (∀ t : ℝ, 1000000 ≤ t → t < 302903363 → RtT 2 1 1 10 t) ∧ InvT 302903363
  302883632280018092 302885166026816105 ∧
    ((19528924330 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((302903363 : ℕ) : ℝ) ∧ Real.log
      ((302903363 : ℕ) : ℝ) ≤ ((19528924429 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1109
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1110 302502953 302484611906266970 302486144524260610 19527601545 19527601648 302903363
      302883632280018092 302885166026816105 19528924330 19528924429 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1110)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 302502953 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1111 : (∀ t : ℝ, 1000000 ≤ t → t < 303312491 → RtT 2 1 1 10 t) ∧ InvT 303312491
  303293089282027922 303294624118611691 ∧
    ((19530274105 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((303312491 : ℕ) : ℝ) ∧ Real.log
      ((303312491 : ℕ) : ℝ) ≤ ((19530274202 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1110
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1111 302903363 302883632280018092 302885166026816105 19528924330 19528924429 303312491
      303293089282027922 303294624118611691 19530274105 19530274202 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1111)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 302903363 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1112 : (∀ t : ℝ, 1000000 ≤ t → t < 303716822 → RtT 2 1 1 10 t) ∧ InvT 303716822
  303696539350348432 303698075246891501 ∧
    ((19531606269 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((303716822 : ℕ) : ℝ) ∧ Real.log
      ((303716822 : ℕ) : ℝ) ≤ ((19531606365 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1111
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1112 303312491 303293089282027922 303294624118611691 19530274105 19530274202 303716822
      303696539350348432 303698075246891501 19531606269 19531606365 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1112)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 303312491 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1113 : (∀ t : ℝ, 1000000 ≤ t → t < 304128566 → RtT 2 1 1 10 t) ∧ InvT 304128566
  304106658330539680 304108195118991728 ∧
    ((19532961042 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((304128566 : ℕ) : ℝ) ∧ Real.log
      ((304128566 : ℕ) : ℝ) ≤ ((19532961132 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1112
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1113 303716822 303696539350348432 303698075246891501 19531606269 19531606365 304128566
      304106658330539680 304108195118991728 19532961042 19532961132 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1113)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 303716822 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1114 : (∀ t : ℝ, 1000000 ≤ t → t < 304532094 → RtT 2 1 1 10 t) ∧ InvT 304532094
  304511726694667793 304513264374402117 ∧
    ((19534286994 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((304532094 : ℕ) : ℝ) ∧ Real.log
      ((304532094 : ℕ) : ℝ) ≤ ((19534287081 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1113
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1114 304128566 304106658330539680 304108195118991728 19532961042 19532961132 304532094
      304511726694667793 304513264374402117 19534286994 19534287081 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1114)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 304128566 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1115 : (∀ t : ℝ, 1000000 ≤ t → t < 304942545 → RtT 2 1 1 10 t) ∧ InvT 304942545
  304923425458553920 304924964191524871 ∧
    ((19535633892 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((304942545 : ℕ) : ℝ) ∧ Real.log
      ((304942545 : ℕ) : ℝ) ≤ ((19535633987 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1114
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1115 304532094 304511726694667793 304513264374402117 19534286994 19534287081 304942545
      304923425458553920 304924964191524871 19535633892 19535633987 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1115)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 304532094 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1116 : (∀ t : ℝ, 1000000 ≤ t → t < 305356717 → RtT 2 1 1 10 t) ∧ InvT 305356717
  305336500650277226 305338040493095501 ∧
    ((19536991164 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((305356717 : ℕ) : ℝ) ∧ Real.log
      ((305356717 : ℕ) : ℝ) ≤ ((19536991265 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1115
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1116 304942545 304923425458553920 304924964191524871 19535633892 19535633987 305356717
      305336500650277226 305338040493095501 19536991164 19536991265 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1116)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 304942545 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1117 : (∀ t : ℝ, 1000000 ≤ t → t < 305769981 → RtT 2 1 1 10 t) ∧ InvT 305769981
  305751441117222422 305752982026072688 ∧
    ((19538343632 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((305769981 : ℕ) : ℝ) ∧ Real.log
      ((305769981 : ℕ) : ℝ) ≤ ((19538343731 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1116
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1117 305356717 305336500650277226 305338040493095501 19536991164 19536991265 305769981
      305751441117222422 305752982026072688 19538343632 19538343731 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1117)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 305356717 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1118 : (∀ t : ℝ, 1000000 ≤ t → t < 306184152 → RtT 2 1 1 10 t) ∧ InvT 306184152
  306165902239593888 306167444299044696 ∧
    ((19539697235 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((306184152 : ℕ) : ℝ) ∧ Real.log
      ((306184152 : ℕ) : ℝ) ≤ ((19539697333 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1117
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1118 305769981 305751441117222422 305752982026072688 19538343632 19538343731 306184152
      306165902239593888 306167444299044696 19539697235 19539697333 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1118)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 305769981 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1119 : (∀ t : ℝ, 1000000 ≤ t → t < 306594892 → RtT 2 1 1 10 t) ∧ InvT 306594892
  306576444728840956 306577987963344508 ∧
    ((19541037812 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((306594892 : ℕ) : ℝ) ∧ Real.log
      ((306594892 : ℕ) : ℝ) ≤ ((19541037912 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1118
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1119 306184152 306165902239593888 306167444299044696 19539697235 19539697333 306594892
      306576444728840956 306577987963344508 19541037812 19541037912 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1119)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 306184152 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1120 : (∀ t : ℝ, 1000000 ≤ t → t < 307005329 → RtT 2 1 1 10 t) ∧ InvT 307005329
  306987074070446953 306988618430698783 ∧
    ((19542375615 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((307005329 : ℕ) : ℝ) ∧ Real.log
      ((307005329 : ℕ) : ℝ) ≤ ((19542375711 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1119
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1120 306594892 306576444728840956 306577987963344508 19541037812 19541037912 307005329
      306987074070446953 306988618430698783 19542375615 19542375711 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1120)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 306594892 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1121 : (∀ t : ℝ, 1000000 ≤ t → t < 307413166 → RtT 2 1 1 10 t) ∧ InvT 307413166
  307396226572006664 307397772091822551 ∧
    ((19543703169 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((307413166 : ℕ) : ℝ) ∧ Real.log
      ((307413166 : ℕ) : ℝ) ≤ ((19543703268 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1120
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1121 307005329 306987074070446953 306988618430698783 19542375615 19542375711 307413166
      307396226572006664 307397772091822551 19543703169 19543703268 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1121)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 307005329 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1122 : (∀ t : ℝ, 1000000 ≤ t → t < 307822221 → RtT 2 1 1 10 t) ∧ InvT 307822221
  307803511061520534 307805057737124400 ∧
    ((19545032919 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((307822221 : ℕ) : ℝ) ∧ Real.log
      ((307822221 : ℕ) : ℝ) ≤ ((19545033019 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1121
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1122 307413166 307396226572006664 307397772091822551 19543703169 19543703268 307822221
      307803511061520534 307805057737124400 19545032919 19545033019 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1122)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 307413166 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1123 : (∀ t : ℝ, 1000000 ≤ t → t < 308230150 → RtT 2 1 1 10 t) ∧ InvT 308230150
  308215064695065282 308216612487508503 ∧
    ((19546357254 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((308230150 : ℕ) : ℝ) ∧ Real.log
      ((308230150 : ℕ) : ℝ) ≤ ((19546357349 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1122
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1123 307822221 307803511061520534 307805057737124400 19545032919 19545033019 308230150
      308215064695065282 308216612487508503 19546357254 19546357349 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1123)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 307822221 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1124 : (∀ t : ℝ, 1000000 ≤ t → t < 308638788 → RtT 2 1 1 10 t) ∧ InvT 308638788
  308625395252768194 308626944040944901 ∧
    ((19547682135 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((308638788 : ℕ) : ℝ) ∧ Real.log
      ((308638788 : ℕ) : ℝ) ≤ ((19547682228 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1123
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1124 308230150 308215064695065282 308216612487508503 19546357254 19546357349 308638788
      308625395252768194 308626944040944901 19547682135 19547682228 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1124)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 308230150 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1125 : (∀ t : ℝ, 1000000 ≤ t → t < 309051052 → RtT 2 1 1 10 t) ∧ InvT 309051052
  309038040921649940 309039590650454936 ∧
    ((19549016990 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((309051052 : ℕ) : ℝ) ∧ Real.log
      ((309051052 : ℕ) : ℝ) ≤ ((19549017080 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1124
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1125 308638788 308625395252768194 308626944040944901 19547682135 19547682228 309051052
      309038040921649940 309039590650454936 19549016990 19549017080 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1125)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 308638788 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1126 : (∀ t : ℝ, 1000000 ≤ t → t < 309462162 → RtT 2 1 1 10 t) ∧ InvT 309462162
  309448368734822915 309449919395008523 ∧
    ((19550346340 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((309462162 : ℕ) : ℝ) ∧ Real.log
      ((309462162 : ℕ) : ℝ) ≤ ((19550346432 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1125
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1126 309051052 309038040921649940 309039590650454936 19549016990 19549017080 309462162
      309448368734822915 309449919395008523 19550346340 19550346432 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1126)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 309051052 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1127 : (∀ t : ℝ, 1000000 ≤ t → t < 309869380 → RtT 2 1 1 10 t) ∧ InvT 309869380
  309856495490049869 309858047067230016 ∧
    ((19551661365 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((309869380 : ℕ) : ℝ) ∧ Real.log
      ((309869380 : ℕ) : ℝ) ≤ ((19551661455 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1126
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1127 309462162 309448368734822915 309449919395008523 19550346340 19550346432 309869380
      309856495490049869 309858047067230016 19551661365 19551661455 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1127)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 309462162 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1128 : (∀ t : ℝ, 1000000 ≤ t → t < 310280902 → RtT 2 1 1 10 t) ∧ InvT 310280902
  310267660885665430 310269213364993975 ∧
    ((19552988537 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((310280902 : ℕ) : ℝ) ∧ Real.log
      ((310280902 : ℕ) : ℝ) ≤ ((19552988626 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1127
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1128 309869380 309856495490049869 309858047067230016 19551661365 19551661455 310280902
      310267660885665430 310269213364993975 19552988537 19552988626 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1128)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 309869380 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1129 : (∀ t : ℝ, 1000000 ≤ t → t < 310695378 → RtT 2 1 1 10 t) ∧ InvT 310695378
  310680027441519040 310681580897990477 ∧
    ((19554323454 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((310695378 : ℕ) : ℝ) ∧ Real.log
      ((310695378 : ℕ) : ℝ) ≤ ((19554323543 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1128
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1129 310280902 310267660885665430 310269213364993975 19552988537 19552988626 310695378
      310680027441519040 310681580897990477 19554323454 19554323543 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1129)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 310280902 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1130 : (∀ t : ℝ, 1000000 ≤ t → t < 311105538 → RtT 2 1 1 10 t) ∧ InvT 311105538
  311091659334668460 311093213786132335 ∧
    ((19555642716 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((311105538 : ℕ) : ℝ) ∧ Real.log
      ((311105538 : ℕ) : ℝ) ≤ ((19555642809 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1129
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1130 310695378 310680027441519040 310681580897990477 19554323454 19554323543 311105538
      311091659334668460 311093213786132335 19555642716 19555642809 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1130)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 310695378 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1131 : (∀ t : ℝ, 1000000 ≤ t → t < 311515782 → RtT 2 1 1 10 t) ∧ InvT 311515782
  311499329499840430 311500885012921634 ∧
    ((19556960512 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((311515782 : ℕ) : ℝ) ∧ Real.log
      ((311515782 : ℕ) : ℝ) ≤ ((19556960604 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1130
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1131 311105538 311091659334668460 311093213786132335 19555642716 19555642809 311515782
      311499329499840430 311500885012921634 19556960512 19556960604 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1131)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 311105538 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1132 : (∀ t : ℝ, 1000000 ≤ t → t < 311929312 → RtT 2 1 1 10 t) ∧ InvT 311929312
  311912561987524027 311914118670048709 ∧
    ((19558287109 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((311929312 : ℕ) : ℝ) ∧ Real.log
      ((311929312 : ℕ) : ℝ) ≤ ((19558287207 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1131
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1132 311515782 311499329499840430 311500885012921634 19556960512 19556960604 311929312
      311912561987524027 311914118670048709 19558287109 19558287207 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1132)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 311515782 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1133 : (∀ t : ℝ, 1000000 ≤ t → t < 312336808 → RtT 2 1 1 10 t) ∧ InvT 312336808
  312320521786942562 312322079559833799 ∧
    ((19559592633 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((312336808 : ℕ) : ℝ) ∧ Real.log
      ((312336808 : ℕ) : ℝ) ≤ ((19559592722 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1132
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1133 311929312 311912561987524027 311914118670048709 19558287109 19558287207 312336808
      312320521786942562 312322079559833799 19559592633 19559592722 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1133)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 311929312 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1134 : (∀ t : ℝ, 1000000 ≤ t → t < 312750928 → RtT 2 1 1 10 t) ∧ InvT 312750928
  312736020161249004 312737578941175111 ∧
    ((19560917628 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((312750928 : ℕ) : ℝ) ∧ Real.log
      ((312750928 : ℕ) : ℝ) ≤ ((19560917718 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1133
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1134 312336808 312320521786942562 312322079559833799 19559592633 19559592722 312750928
      312736020161249004 312737578941175111 19560917628 19560917718 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1134)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 312336808 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1135 : (∀ t : ℝ, 1000000 ≤ t → t < 313157706 → RtT 2 1 1 10 t) ∧ InvT 313157706
  313144015298361297 313145575048716532 ∧
    ((19562217428 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((313157706 : ℕ) : ℝ) ∧ Real.log
      ((313157706 : ℕ) : ℝ) ≤ ((19562217518 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1134
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1135 312750928 312736020161249004 312737578941175111 19560917628 19560917718 313157706
      313144015298361297 313145575048716532 19562217428 19562217518 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1135)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 312750928 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1136 : (∀ t : ℝ, 1000000 ≤ t → t < 313572106 → RtT 2 1 1 10 t) ∧ InvT 313572106
  313556556769181299 313558117484580917 ∧
    ((19563539848 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((313572106 : ℕ) : ℝ) ∧ Real.log
      ((313572106 : ℕ) : ℝ) ≤ ((19563539943 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1135
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1136 313157706 313144015298361297 313145575048716532 19562217428 19562217518 313572106
      313556556769181299 313558117484580917 19563539848 19563539943 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1136)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 313157706 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1137 : (∀ t : ℝ, 1000000 ≤ t → t < 313982826 → RtT 2 1 1 10 t) ∧ InvT 313982826
  313968128194298055 313969689894571346 ∧
    ((19564848803 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((313982826 : ℕ) : ℝ) ∧ Real.log
      ((313982826 : ℕ) : ℝ) ≤ ((19564848894 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1136
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1137 313572106 313556556769181299 313558117484580917 19563539848 19563539943 313982826
      313968128194298055 313969689894571346 19564848803 19564848894 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1137)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 313572106 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1138 : (∀ t : ℝ, 1000000 ≤ t → t < 314392930 → RtT 2 1 1 10 t) ∧ InvT 314392930
  314379453270198457 314381015952157207 ∧
    ((19566154084 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((314392930 : ℕ) : ℝ) ∧ Real.log
      ((314392930 : ℕ) : ℝ) ≤ ((19566154178 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1137
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1138 313982826 313968128194298055 313969689894571346 19564848803 19564848894 314392930
      314379453270198457 314381015952157207 19566154084 19566154178 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1138)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 313982826 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1139 : (∀ t : ℝ, 1000000 ≤ t → t < 314806098 → RtT 2 1 1 10 t) ∧ InvT 314806098
  314791177617203561 314792741253286790 ∧
    ((19567467400 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((314806098 : ℕ) : ℝ) ∧ Real.log
      ((314806098 : ℕ) : ℝ) ≤ ((19567467491 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1138
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1139 314392930 314379453270198457 314381015952157207 19566154084 19566154178 314806098
      314791177617203561 314792741253286790 19567467400 19567467491 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1139)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 314392930 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1140 : (∀ t : ℝ, 1000000 ≤ t → t < 315210150 → RtT 2 1 1 10 t) ∧ InvT 315210150
  315193849635576944 315195414289144788 ∧
    ((19568750070 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((315210150 : ℕ) : ℝ) ∧ Real.log
      ((315210150 : ℕ) : ℝ) ≤ ((19568750164 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1139
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1140 314806098 314791177617203561 314792741253286790 19567467400 19567467491 315210150
      315193849635576944 315195414289144788 19568750070 19568750164 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1140)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 314806098 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1141 : (∀ t : ℝ, 1000000 ≤ t → t < 315621798 → RtT 2 1 1 10 t) ∧ InvT 315621798
  315606489544802369 315608055301219973 ∧
    ((19570055167 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((315621798 : ℕ) : ℝ) ∧ Real.log
      ((315621798 : ℕ) : ℝ) ≤ ((19570055262 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1140
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1141 315210150 315193849635576944 315195414289144788 19568750070 19568750164 315621798
      315606489544802369 315608055301219973 19570055167 19570055262 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1141)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 315210150 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1142 : (∀ t : ℝ, 1000000 ≤ t → t < 316033876 → RtT 2 1 1 10 t) ∧ InvT 316033876
  316018256699557154 316019823474128108 ∧
    ((19571359924 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((316033876 : ℕ) : ℝ) ∧ Real.log
      ((316033876 : ℕ) : ℝ) ≤ ((19571360015 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1141
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1142 315621798 315606489544802369 315608055301219973 19570055167 19570055262 316033876
      316018256699557154 316019823474128108 19571359924 19571360015 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1142)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 315621798 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1143 : (∀ t : ℝ, 1000000 ≤ t → t < 316438126 → RtT 2 1 1 10 t) ∧ InvT 316438126
  316422124409787619 316423692286631121 ∧
    ((19572638241 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((316438126 : ℕ) : ℝ) ∧ Real.log
      ((316438126 : ℕ) : ℝ) ≤ ((19572638335 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1142
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1143 316033876 316018256699557154 316019823474128108 19571359924 19571360015 316438126
      316422124409787619 316423692286631121 19572638241 19572638335 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1143)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 316033876 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1144 : (∀ t : ℝ, 1000000 ≤ t → t < 316846306 → RtT 2 1 1 10 t) ∧ InvT 316846306
  316831225077331595 316832793992514910 ∧
    ((19573927329 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((316846306 : ℕ) : ℝ) ∧ Real.log
      ((316846306 : ℕ) : ℝ) ≤ ((19573927421 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1143
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1144 316438126 316422124409787619 316423692286631121 19572638241 19572638335 316846306
      316831225077331595 316832793992514910 19573927329 19573927421 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1144)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 316438126 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1145 : (∀ t : ℝ, 1000000 ≤ t → t < 317247112 → RtT 2 1 1 10 t) ∧ InvT 317247112
  317230369399759859 317231939348701237 ∧
    ((19575191516 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((317247112 : ℕ) : ℝ) ∧ Real.log
      ((317247112 : ℕ) : ℝ) ≤ ((19575191608 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1144
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1145 316846306 316831225077331595 316832793992514910 19573927329 19573927421 317247112
      317230369399759859 317231939348701237 19575191516 19575191608 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1145)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 316846306 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1146 : (∀ t : ℝ, 1000000 ≤ t → t < 317660028 → RtT 2 1 1 10 t) ∧ InvT 317660028
  317644241332423350 317645812429422776 ∧
    ((19576492228 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((317660028 : ℕ) : ℝ) ∧ Real.log
      ((317660028 : ℕ) : ℝ) ≤ ((19576492325 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1145
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1146 317247112 317230369399759859 317231939348701237 19575191516 19575191608 317660028
      317644241332423350 317645812429422776 19576492228 19576492325 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1146)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 317247112 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1147 : (∀ t : ℝ, 1000000 ≤ t → t < 318073998 → RtT 2 1 1 10 t) ∧ InvT 318073998
  318057592608304651 318059164806740231 ∧
    ((19577794564 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((318073998 : ℕ) : ℝ) ∧ Real.log
      ((318073998 : ℕ) : ℝ) ≤ ((19577794657 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1146
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1147 317660028 317644241332423350 317645812429422776 19576492228 19576492325 318073998
      318057592608304651 318059164806740231 19577794564 19577794657 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1147)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 317660028 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1148 : (∀ t : ℝ, 1000000 ≤ t → t < 318484236 → RtT 2 1 1 10 t) ∧ InvT 318484236
  318466761821322337 318468335099838357 ∧
    ((19579083490 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((318484236 : ℕ) : ℝ) ∧ Real.log
      ((318484236 : ℕ) : ℝ) ≤ ((19579083586 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1147
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1148 318073998 318057592608304651 318059164806740231 19577794564 19577794657 318484236
      318466761821322337 318468335099838357 19579083490 19579083586 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1148)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 318073998 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1149 : (∀ t : ℝ, 1000000 ≤ t → t < 318891151 → RtT 2 1 1 10 t) ∧ InvT 318891151
  318873099228013058 318874673659707422 ∧
    ((19580360335 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((318891151 : ℕ) : ℝ) ∧ Real.log
      ((318891151 : ℕ) : ℝ) ≤ ((19580360432 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1148
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1149 318484236 318466761821322337 318468335099838357 19579083490 19579083586 318891151
      318873099228013058 318874673659707422 19580360335 19580360432 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1149)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 318484236 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1150 : (∀ t : ℝ, 1000000 ≤ t → t < 319296499 → RtT 2 1 1 10 t) ∧ InvT 319296499
  319276760968331288 319278336450593004 ∧
    ((19581630646 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((319296499 : ℕ) : ℝ) ∧ Real.log
      ((319296499 : ℕ) : ℝ) ≤ ((19581630741 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1149
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1150 318891151 318873099228013058 318874673659707422 19580360335 19580360432 319296499
      319276760968331288 319278336450593004 19581630646 19581630741 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1150)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 318891151 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1151 : (∀ t : ℝ, 1000000 ≤ t → t < 319709883 → RtT 2 1 1 10 t) ∧ InvT 319709883
  319690436075049307 319692012610205686 ∧
    ((19582924479 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((319709883 : ℕ) : ℝ) ∧ Real.log
      ((319709883 : ℕ) : ℝ) ≤ ((19582924576 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1150
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1151 319296499 319276760968331288 319278336450593004 19581630646 19581630741 319709883
      319690436075049307 319692012610205686 19582924479 19582924576 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1151)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 319296499 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1152 : (∀ t : ℝ, 1000000 ≤ t → t < 320119710 → RtT 2 1 1 10 t) ∧ InvT 320119710
  320099340408595844 320100917973646599 ∧
    ((19584205532 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((320119710 : ℕ) : ℝ) ∧ Real.log
      ((320119710 : ℕ) : ℝ) ≤ ((19584205622 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1151
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1152 319709883 319690436075049307 319692012610205686 19582924479 19582924576 320119710
      320099340408595844 320100917973646599 19584205532 19584205622 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1152)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 319709883 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1153 : (∀ t : ℝ, 1000000 ≤ t → t < 320530759 → RtT 2 1 1 10 t) ∧ InvT 320530759
  320510269185073240 320511847748422733 ∧
    ((19585488757 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((320530759 : ℕ) : ℝ) ∧ Real.log
      ((320530759 : ℕ) : ℝ) ≤ ((19585488846 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1152
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1153 320119710 320099340408595844 320100917973646599 19584205532 19584205622 320530759
      320510269185073240 320511847748422733 19585488757 19585488846 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1153)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 320119710 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1154 : (∀ t : ℝ, 1000000 ≤ t → t < 320936741 → RtT 2 1 1 10 t) ∧ InvT 320936741
  320918012530030968 320919592153233280 ∧
    ((19586754548 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((320936741 : ℕ) : ℝ) ∧ Real.log
      ((320936741 : ℕ) : ℝ) ≤ ((19586754639 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1153
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1154 320530759 320510269185073240 320511847748422733 19585488757 19585488846 320936741
      320918012530030968 320919592153233280 19586754548 19586754639 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1154)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 320530759 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1155 : (∀ t : ℝ, 1000000 ≤ t → t < 321352408 → RtT 2 1 1 10 t) ∧ InvT 321352408
  321332794807405634 321334375528166988 ∧
    ((19588048879 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((321352408 : ℕ) : ℝ) ∧ Real.log
      ((321352408 : ℕ) : ℝ) ≤ ((19588048969 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1154
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1155 320936741 320918012530030968 320919592153233280 19586754548 19586754639 321352408
      321332794807405634 321334375528166988 19588048879 19588048969 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1155)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 320936741 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1156 : (∀ t : ℝ, 1000000 ≤ t → t < 321752762 → RtT 2 1 1 10 t) ∧ InvT 321752762
  321731443374864477 321733025072397977 ∧
    ((19589293946 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((321752762 : ℕ) : ℝ) ∧ Real.log
      ((321752762 : ℕ) : ℝ) ≤ ((19589294031 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1155
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1156 321352408 321332794807405634 321334375528166988 19588048879 19588048969 321752762
      321731443374864477 321733025072397977 19589293946 19589294031 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1156)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 321352408 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1157 : (∀ t : ℝ, 1000000 ≤ t → t < 322158373 → RtT 2 1 1 10 t) ∧ InvT 322158373
  322136758480419253 322138341078236576 ∧
    ((19590553781 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((322158373 : ℕ) : ℝ) ∧ Real.log
      ((322158373 : ℕ) : ℝ) ≤ ((19590553867 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1156
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1157 321752762 321731443374864477 321733025072397977 19589293946 19589294031 322158373
      322136758480419253 322138341078236576 19590553781 19590553867 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1157)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 321752762 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1158 : (∀ t : ℝ, 1000000 ≤ t → t < 322562541 → RtT 2 1 1 10 t) ∧ InvT 322562541
  322542021255069854 322543604748885557 ∧
    ((19591807556 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((322562541 : ℕ) : ℝ) ∧ Real.log
      ((322562541 : ℕ) : ℝ) ≤ ((19591807642 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1157
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1158 322158373 322136758480419253 322138341078236576 19590553781 19590553867 322562541
      322542021255069854 322543604748885557 19591807556 19591807642 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1158)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 322158373 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1159 : (∀ t : ℝ, 1000000 ≤ t → t < 322970790 → RtT 2 1 1 10 t) ∧ InvT 322970790
  322949543568559131 322951128004354364 ∧
    ((19593072399 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((322970790 : ℕ) : ℝ) ∧ Real.log
      ((322970790 : ℕ) : ℝ) ≤ ((19593072486 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1158
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1159 322562541 322542021255069854 322543604748885557 19591807556 19591807642 322970790
      322949543568559131 322951128004354364 19593072399 19593072486 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1159)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 322562541 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1160 : (∀ t : ℝ, 1000000 ≤ t → t < 323374344 → RtT 2 1 1 10 t) ∧ InvT 323374344
  323352703022967089 323354288377915294 ∧
    ((19594321128 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((323374344 : ℕ) : ℝ) ∧ Real.log
      ((323374344 : ℕ) : ℝ) ≤ ((19594321214 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1159
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1160 322970790 322949543568559131 322951128004354364 19593072399 19593072486 323374344
      323352703022967089 323354288377915294 19594321128 19594321214 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1160)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 322970790 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1161 : (∀ t : ℝ, 1000000 ≤ t → t < 323779235 → RtT 2 1 1 10 t) ∧ InvT 323779235
  323758866694846757 323760452947536542 ∧
    ((19595572428 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((323779235 : ℕ) : ℝ) ∧ Real.log
      ((323779235 : ℕ) : ℝ) ≤ ((19595572512 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1160
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1161 323374344 323352703022967089 323354288377915294 19594321128 19594321214 323779235
      323758866694846757 323760452947536542 19595572428 19595572512 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1161)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 323374344 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1162 : (∀ t : ℝ, 1000000 ≤ t → t < 324179469 → RtT 2 1 1 10 t) ∧ InvT 324179469
  324158824399404123 324160411662722257 ∧
    ((19596807794 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((324179469 : ℕ) : ℝ) ∧ Real.log
      ((324179469 : ℕ) : ℝ) ≤ ((19596807878 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1161
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1162 323779235 323758866694846757 323760452947536542 19595572428 19595572512 324179469
      324158824399404123 324160411662722257 19596807794 19596807878 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1162)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 323779235 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1163 : (∀ t : ℝ, 1000000 ≤ t → t < 324584236 → RtT 2 1 1 10 t) ∧ InvT 324584236
  324562237132881047 324563825287243207 ∧
    ((19598055605 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((324584236 : ℕ) : ℝ) ∧ Real.log
      ((324584236 : ℕ) : ℝ) ≤ ((19598055689 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1162
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1163 324179469 324158824399404123 324160411662722257 19596807794 19596807878 324584236
      324562237132881047 324563825287243207 19598055605 19598055689 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1163)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 324179469 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1164 : (∀ t : ℝ, 1000000 ≤ t → t < 324986383 → RtT 2 1 1 10 t) ∧ InvT 324986383
  324964460311341385 324966049343262171 ∧
    ((19599293803 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((324986383 : ℕ) : ℝ) ∧ Real.log
      ((324986383 : ℕ) : ℝ) ≤ ((19599293884 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1163
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1164 324584236 324562237132881047 324563825287243207 19598055605 19598055689 324986383
      324964460311341385 324966049343262171 19599293803 19599293884 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1164)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 324584236 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1165 : (∀ t : ℝ, 1000000 ≤ t → t < 325397924 → RtT 2 1 1 10 t) ∧ InvT 325397924
  325378390669647670 325379980693865999 ∧
    ((19600559329 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((325397924 : ℕ) : ℝ) ∧ Real.log
      ((325397924 : ℕ) : ℝ) ≤ ((19600559420 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1164
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1165 324986383 324964460311341385 324966049343262171 19599293803 19599293884 325397924
      325378390669647670 325379980693865999 19600559329 19600559420 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1165)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 324986383 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1166 : (∀ t : ℝ, 1000000 ≤ t → t < 325802219 → RtT 2 1 1 10 t) ∧ InvT 325802219
  325781429671465556 325783020679995066 ∧
    ((19601801023 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((325802219 : ℕ) : ℝ) ∧ Real.log
      ((325802219 : ℕ) : ℝ) ≤ ((19601801107 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1165
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1166 325397924 325378390669647670 325379980693865999 19600559329 19600559420 325802219
      325781429671465556 325783020679995066 19601801023 19601801107 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1166)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 325397924 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1167 : (∀ t : ℝ, 1000000 ≤ t → t < 326206246 → RtT 2 1 1 10 t) ∧ InvT 326206246
  326187983444782637 326189575445092666 ∧
    ((19603040351 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((326206246 : ℕ) : ℝ) ∧ Real.log
      ((326206246 : ℕ) : ℝ) ≤ ((19603040437 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1166
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1167 325802219 325781429671465556 325783020679995066 19601801023 19601801107 326206246
      326187983444782637 326189575445092666 19603040351 19603040437 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1167)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 325802219 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1168 : (∀ t : ℝ, 1000000 ≤ t → t < 326616788 → RtT 2 1 1 10 t) ∧ InvT 326616788
  326597778026553759 326599371123978861 ∧
    ((19604298094 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((326616788 : ℕ) : ℝ) ∧ Real.log
      ((326616788 : ℕ) : ℝ) ≤ ((19604298186 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1167
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1168 326206246 326187983444782637 326189575445092666 19603040351 19603040437 326616788
      326597778026553759 326599371123978861 19604298094 19604298186 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1168)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 326206246 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1169 : (∀ t : ℝ, 1000000 ≤ t → t < 327031296 → RtT 2 1 1 10 t) ∧ InvT 327031296
  327011304395968111 327012898524776660 ∧
    ((19605566386 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((327031296 : ℕ) : ℝ) ∧ Real.log
      ((327031296 : ℕ) : ℝ) ≤ ((19605566477 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1168
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1169 326616788 326597778026553759 326599371123978861 19604298094 19604298186 327031296
      327011304395968111 327012898524776660 19605566386 19605566477 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1169)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 326616788 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1170 : (∀ t : ℝ, 1000000 ≤ t → t < 327438656 → RtT 2 1 1 10 t) ∧ InvT 327438656
  327417112784441918 327418707905578194 ∧
    ((19606811243 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((327438656 : ℕ) : ℝ) ∧ Real.log
      ((327438656 : ℕ) : ℝ) ≤ ((19606811329 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1169
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1170 327031296 327011304395968111 327012898524776660 19605566386 19605566477 327438656
      327417112784441918 327418707905578194 19606811243 19606811329 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1170)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 327031296 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1171 : (∀ t : ℝ, 1000000 ≤ t → t < 327847355 → RtT 2 1 1 10 t) ∧ InvT 327847355
  327827397840161678 327828993967657095 ∧
    ((19608058635 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((327847355 : ℕ) : ℝ) ∧ Real.log
      ((327847355 : ℕ) : ℝ) ≤ ((19608058720 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1170
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1171 327438656 327417112784441918 327418707905578194 19606811243 19606811329 327847355
      327827397840161678 327828993967657095 19608058635 19608058720 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1171)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 327438656 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1172 : (∀ t : ℝ, 1000000 ≤ t → t < 328258282 → RtT 2 1 1 10 t) ∧ InvT 328258282
  328240532686763869 328242129915983417 ∧
    ((19609311257 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((328258282 : ℕ) : ℝ) ∧ Real.log
      ((328258282 : ℕ) : ℝ) ≤ ((19609311346 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1171
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1172 327847355 327827397840161678 327828993967657095 19608058635 19608058720 328258282
      328240532686763869 328242129915983417 19609311257 19609311346 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1172)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 327847355 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1173 : (∀ t : ℝ, 1000000 ≤ t → t < 328672733 → RtT 2 1 1 10 t) ∧ InvT 328672733
  328651615393079308 328653213683928363 ∧
    ((19610573035 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((328672733 : ℕ) : ℝ) ∧ Real.log
      ((328672733 : ℕ) : ℝ) ≤ ((19610573129 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1172
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1173 328258282 328240532686763869 328242129915983417 19609311257 19609311346 328672733
      328651615393079308 328653213683928363 19610573035 19610573129 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1173)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 328258282 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1174 : (∀ t : ℝ, 1000000 ≤ t → t < 329073901 → RtT 2 1 1 10 t) ∧ InvT 329073901
  329052624464805176 329054223648081817 ∧
    ((19611792862 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((329073901 : ℕ) : ℝ) ∧ Real.log
      ((329073901 : ℕ) : ℝ) ≤ ((19611792948 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1173
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1174 328672733 328651615393079308 328653213683928363 19610573035 19610573129 329073901
      329052624464805176 329054223648081817 19611792862 19611792948 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1174)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 328672733 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1175 : (∀ t : ℝ, 1000000 ≤ t → t < 329477388 → RtT 2 1 1 10 t) ∧ InvT 329477388
  329456698461389440 329458298548873952 ∧
    ((19613018241 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((329477388 : ℕ) : ℝ) ∧ Real.log
      ((329477388 : ℕ) : ℝ) ≤ ((19613018327 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1174
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1175 329073901 329052624464805176 329054223648081817 19611792862 19611792948 329477388
      329456698461389440 329458298548873952 19613018241 19613018327 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1175)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 329073901 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1176 : (∀ t : ℝ, 1000000 ≤ t → t < 329890021 → RtT 2 1 1 10 t) ∧ InvT 329890021
  329871193008105002 329872794199572614 ∧
    ((19614269844 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((329890021 : ℕ) : ℝ) ∧ Real.log
      ((329890021 : ℕ) : ℝ) ≤ ((19614269932 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1175
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1176 329477388 329456698461389440 329458298548873952 19613018241 19613018327 329890021
      329871193008105002 329872794199572614 19614269844 19614269932 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1176)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 329477388 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1177 : (∀ t : ℝ, 1000000 ≤ t → t < 330304153 → RtT 2 1 1 10 t) ∧ InvT 330304153
  330281908829042244 330283511034446134 ∧
    ((19615524421 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((330304153 : ℕ) : ℝ) ∧ Real.log
      ((330304153 : ℕ) : ℝ) ≤ ((19615524509 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1176
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1177 329890021 329871193008105002 329872794199572614 19614269844 19614269932 330304153
      330281908829042244 330283511034446134 19615524421 19615524509 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1177)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 329890021 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1178 : (∀ t : ℝ, 1000000 ≤ t → t < 330708776 → RtT 2 1 1 10 t) ∧ InvT 330708776
  330685098477961926 330686701523648901 ∧
    ((19616748675 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((330708776 : ℕ) : ℝ) ∧ Real.log
      ((330708776 : ℕ) : ℝ) ≤ ((19616748755 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1177
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1178 330304153 330281908829042244 330283511034446134 19615524421 19615524509 330708776
      330685098477961926 330686701523648901 19616748675 19616748755 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1178)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 330304153 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1179 : (∀ t : ℝ, 1000000 ≤ t → t < 331109442 → RtT 2 1 1 10 t) ∧ InvT 331109442
  331085900304371142 331087504101424971 ∧
    ((19617959478 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((331109442 : ℕ) : ℝ) ∧ Real.log
      ((331109442 : ℕ) : ℝ) ≤ ((19617959560 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1178
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1179 330708776 330685098477961926 330686701523648901 19616748675 19616748755 331109442
      331085900304371142 331087504101424971 19617959478 19617959560 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1179)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 330708776 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1180 : (∀ t : ℝ, 1000000 ≤ t → t < 331513665 → RtT 2 1 1 10 t) ∧ InvT 331513665
  331491317662857775 331492922275082628 ∧
    ((19619179549 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((331513665 : ℕ) : ℝ) ∧ Real.log
      ((331513665 : ℕ) : ℝ) ≤ ((19619179629 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1179
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1180 331109442 331085900304371142 331087504101424971 19617959478 19617959560 331513665
      331491317662857775 331492922275082628 19619179549 19619179629 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1180)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 331109442 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1181 : (∀ t : ℝ, 1000000 ≤ t → t < 331916244 → RtT 2 1 1 10 t) ∧ InvT 331916244
  331892208292116553 331893813761896456 ∧
    ((19620393181 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((331916244 : ℕ) : ℝ) ∧ Real.log
      ((331916244 : ℕ) : ℝ) ≤ ((19620393259 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1180
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1181 331513665 331491317662857775 331492922275082628 19619179549 19619179629 331916244
      331892208292116553 331893813761896456 19620393181 19620393259 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1181)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 331513665 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1182 : (∀ t : ℝ, 1000000 ≤ t → t < 332322734 → RtT 2 1 1 10 t) ∧ InvT 332322734
  332297774098477770 332299380313909490 ∧
    ((19621617106 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((332322734 : ℕ) : ℝ) ∧ Real.log
      ((332322734 : ℕ) : ℝ) ≤ ((19621617182 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1181
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1182 331916244 331892208292116553 331893813761896456 19620393181 19620393259 332322734
      332297774098477770 332299380313909490 19621617106 19621617182 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1182)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 331916244 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1183 : (∀ t : ℝ, 1000000 ≤ t → t < 332734646 → RtT 2 1 1 10 t) ∧ InvT 332734646
  332712097271699911 332713704259844332 ∧
    ((19622855832 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((332734646 : ℕ) : ℝ) ∧ Real.log
      ((332734646 : ℕ) : ℝ) ≤ ((19622855914 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1182
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1183 332322734 332297774098477770 332299380313909490 19621617106 19621617182 332734646
      332712097271699911 332713704259844332 19622855832 19622855914 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1183)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 332322734 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1184 : (∀ t : ℝ, 1000000 ≤ t → t < 333146171 → RtT 2 1 1 10 t) ∧ InvT 333146171
  333124248602419154 333125856519454515 ∧
    ((19624091859 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((333146171 : ℕ) : ℝ) ∧ Real.log
      ((333146171 : ℕ) : ℝ) ≤ ((19624091943 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1183
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1184 332734646 332712097271699911 332713704259844332 19622855832 19622855914 333146171
      333124248602419154 333125856519454515 19624091859 19624091943 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1184)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 332734646 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1185 : (∀ t : ℝ, 1000000 ≤ t → t < 333556290 → RtT 2 1 1 10 t) ∧ InvT 333556290
  333531971025177102 333533579829882799 ∧
    ((19625322154 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((333556290 : ℕ) : ℝ) ∧ Real.log
      ((333556290 : ℕ) : ℝ) ≤ ((19625322238 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1184
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1185 333146171 333124248602419154 333125856519454515 19624091859 19624091943 333556290
      333531971025177102 333533579829882799 19625322154 19625322238 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1185)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 333146171 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1186 : (∀ t : ℝ, 1000000 ≤ t → t < 333961802 → RtT 2 1 1 10 t) ∧ InvT 333961802
  333939149776876676 333940759397795580 ∧
    ((19626537140 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((333961802 : ℕ) : ℝ) ∧ Real.log
      ((333961802 : ℕ) : ℝ) ≤ ((19626537218 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1185
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1186 333556290 333531971025177102 333533579829882799 19625322154 19625322238 333961802
      333939149776876676 333940759397795580 19626537140 19626537218 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1186)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 333556290 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1187 : (∀ t : ℝ, 1000000 ≤ t → t < 334368792 → RtT 2 1 1 10 t) ∧ InvT 334368792
  334344960256445246 334346570692342635 ∧
    ((19627755068 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((334368792 : ℕ) : ℝ) ∧ Real.log
      ((334368792 : ℕ) : ℝ) ≤ ((19627755149 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1186
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1187 333961802 333939149776876676 333940759397795580 19626537140 19626537218 334368792
      334344960256445246 334346570692342635 19627755068 19627755149 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1187)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 333961802 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1188 : (∀ t : ℝ, 1000000 ≤ t → t < 334771116 → RtT 2 1 1 10 t) ∧ InvT 334771116
  334748185196363861 334749796430678038 ∧
    ((19628957578 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((334771116 : ℕ) : ℝ) ∧ Real.log
      ((334771116 : ℕ) : ℝ) ≤ ((19628957662 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1187
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1188 334368792 334344960256445246 334346570692342635 19627755068 19627755149 334771116
      334748185196363861 334749796430678038 19628957578 19628957662 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1188)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 334368792 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1189 : (∀ t : ℝ, 1000000 ≤ t → t < 335180452 → RtT 2 1 1 10 t) ∧ InvT 335180452
  335159443829518590 335161055980722747 ∧
    ((19630179564 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((335180452 : ℕ) : ℝ) ∧ Real.log
      ((335180452 : ℕ) : ℝ) ≤ ((19630179650 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1188
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1189 334771116 334748185196363861 334749796430678038 19628957578 19628957662 335180452
      335159443829518590 335161055980722747 19630179564 19630179650 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1189)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 334771116 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1190 : (∀ t : ℝ, 1000000 ≤ t → t < 335584867 → RtT 2 1 1 10 t) ∧ InvT 335584867
  335564014099834843 335565627247173232 ∧
    ((19631385398 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((335584867 : ℕ) : ℝ) ∧ Real.log
      ((335584867 : ℕ) : ℝ) ≤ ((19631385482 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1189
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1190 335180452 335159443829518590 335161055980722747 19630179564 19630179650 335584867
      335564014099834843 335565627247173232 19631385398 19631385482 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1190)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 335180452 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1191 : (∀ t : ℝ, 1000000 ≤ t → t < 335997769 → RtT 2 1 1 10 t) ∧ InvT 335997769
  335974243949020839 335975857985833777 ∧
    ((19632615033 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((335997769 : ℕ) : ℝ) ∧ Real.log
      ((335997769 : ℕ) : ℝ) ≤ ((19632615119 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1190
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1191 335584867 335564014099834843 335565627247173232 19631385398 19631385482 335997769
      335974243949020839 335975857985833777 19632615033 19632615119 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1191)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 335584867 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1192 : (∀ t : ℝ, 1000000 ≤ t → t < 336407162 → RtT 2 1 1 10 t) ∧ InvT 336407162
  336383831816814210 336385446703308871 ∧
    ((19633832736 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((336407162 : ℕ) : ℝ) ∧ Real.log
      ((336407162 : ℕ) : ℝ) ≤ ((19633832816 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1191
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1192 335997769 335974243949020839 335975857985833777 19632615033 19632615119 336407162
      336383831816814210 336385446703308871 19633832736 19633832816 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1192)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 335997769 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1193 : (∀ t : ℝ, 1000000 ≤ t → t < 336820076 → RtT 2 1 1 10 t) ∧ InvT 336820076
  336796763441535972 336798379161493481 ∧
    ((19635059405 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((336820076 : ℕ) : ℝ) ∧ Real.log
      ((336820076 : ℕ) : ℝ) ≤ ((19635059490 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1192
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1193 336407162 336383831816814210 336385446703308871 19633832736 19633832816 336820076
      336796763441535972 336798379161493481 19635059405 19635059490 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1193)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 336407162 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1194 : (∀ t : ℝ, 1000000 ≤ t → t < 337232565 → RtT 2 1 1 10 t) ∧ InvT 337232565
  337209308564677341 337210925066914126 ∧
    ((19636283312 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((337232565 : ℕ) : ℝ) ∧ Real.log
      ((337232565 : ℕ) : ℝ) ≤ ((19636283395 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1193
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1194 336820076 336796763441535972 336798379161493481 19635059405 19635059490 337232565
      337209308564677341 337210925066914126 19636283312 19636283395 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1194)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 336820076 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1195 : (∀ t : ℝ, 1000000 ≤ t → t < 337638185 → RtT 2 1 1 10 t) ∧ InvT 337638185
  337615202597527963 337616819902773826 ∧
    ((19637485380 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((337638185 : ℕ) : ℝ) ∧ Real.log
      ((337638185 : ℕ) : ℝ) ≤ ((19637485463 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1194
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1195 337232565 337209308564677341 337210925066914126 19636283312 19636283395 337638185
      337615202597527963 337616819902773826 19637485380 19637485463 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1195)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 337232565 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1196 : (∀ t : ℝ, 1000000 ≤ t → t < 338041769 → RtT 2 1 1 10 t) ∧ InvT 338041769
  338016310088112464 338017928135004571 ∧
    ((19638679983 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((338041769 : ℕ) : ℝ) ∧ Real.log
      ((338041769 : ℕ) : ℝ) ≤ ((19638680062 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1195
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1196 337638185 337615202597527963 337616819902773826 19637485380 19637485463 338041769
      338016310088112464 338017928135004571 19638679983 19638680062 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1196)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 337638185 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1197 : (∀ t : ℝ, 1000000 ≤ t → t < 338444827 → RtT 2 1 1 10 t) ∧ InvT 338444827
  338419661183896161 338421279931096192 ∧
    ((19639871605 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((338444827 : ℕ) : ℝ) ∧ Real.log
      ((338444827 : ℕ) : ℝ) ≤ ((19639871681 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1196
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1197 338041769 338016310088112464 338017928135004571 19638679983 19638680062 338444827
      338419661183896161 338421279931096192 19639871605 19639871681 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1197)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 338041769 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1198 : (∀ t : ℝ, 1000000 ≤ t → t < 338855020 → RtT 2 1 1 10 t) ∧ InvT 338855020
  338830912832683401 338832532286174730 ∧
    ((19641082864 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((338855020 : ℕ) : ℝ) ∧ Real.log
      ((338855020 : ℕ) : ℝ) ≤ ((19641082943 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1197
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1198 338444827 338419661183896161 338421279931096192 19639871605 19639871681 338855020
      338830912832683401 338832532286174730 19641082864 19641082943 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1198)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 338444827 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1199 : (∀ t : ℝ, 1000000 ≤ t → t < 339259109 → RtT 2 1 1 10 t) ∧ InvT 339259109
  339234941750636890 339236561996098020 ∧
    ((19642274665 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((339259109 : ℕ) : ℝ) ∧ Real.log
      ((339259109 : ℕ) : ℝ) ≤ ((19642274745 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1198
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1199 338855020 338830912832683401 338832532286174730 19641082864 19641082943 339259109
      339234941750636890 339236561996098020 19642274665 19642274745 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1199)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 338855020 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
