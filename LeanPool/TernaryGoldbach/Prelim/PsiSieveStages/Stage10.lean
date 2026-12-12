/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1200
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1201
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1202
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1207
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1212
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1217
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1222
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1223
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1228
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1233
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1238
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1243
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1248
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1251
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1252
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1253
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1254
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1255
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1256
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1257
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1258
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1260
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1261
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1262
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1263
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1265
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1270
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1273
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1274
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1275
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1276
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1277
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1278
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1279
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1280
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1281
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1282
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1283
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1284
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1285
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1286
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1287
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1288
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1291
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1296
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1301
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1306
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1311
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1316
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage09

/-! Sieve estimates for checkpoints 1200 through 1319. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg1200 : (∀ t : ℝ, 1000000 ≤ t → t < 339664618 → RtT 2 1 1 10 t) ∧ InvT 339664618
  339639152417605383 339640773387410881 ∧
    ((19643469230 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((339664618 : ℕ) : ℝ) ∧ Real.log
      ((339664618 : ℕ) : ℝ) ≤ ((19643469313 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1199
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1200 339259109 339234941750636890 339236561996098020 19642274665 19642274745 339664618
      339639152417605383 339640773387410881 19643469230 19643469313 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1200)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 339259109 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1201 : (∀ t : ℝ, 1000000 ≤ t → t < 340072587 → RtT 2 1 1 10 t) ∧ InvT 340072587
  340048475529815740 340050097236777029 ∧
    ((19644669605 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((340072587 : ℕ) : ℝ) ∧ Real.log
      ((340072587 : ℕ) : ℝ) ≤ ((19644669685 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1200
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1201 339664618 339639152417605383 339640773387410881 19643469230 19643469313 340072587
      340048475529815740 340050097236777029 19644669605 19644669685 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1201)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 339664618 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1202 : (∀ t : ℝ, 1000000 ≤ t → t < 340486240 → RtT 2 1 1 10 t) ∧ InvT 340486240
  340464581688836381 340466204286071362 ∧
    ((19645885231 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((340486240 : ℕ) : ℝ) ∧ Real.log
      ((340486240 : ℕ) : ℝ) ≤ ((19645885314 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1201
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1202 340072587 340048475529815740 340050097236777029 19644669605 19644669685 340486240
      340464581688836381 340466204286071362 19645885231 19645885314 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1202)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 340072587 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1203 : (∀ t : ℝ, 1000000 ≤ t → t < 340886989 → RtT 2 1 1 10 t) ∧ InvT 340886989
  340864151214073399 340865774698586249 ∧
    ((19647061531 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((340886989 : ℕ) : ℝ) ∧ Real.log
      ((340886989 : ℕ) : ℝ) ≤ ((19647061607 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1202
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1203 340486240 340464581688836381 340466204286071362 19645885231 19645885314 340886989
      340864151214073399 340865774698586249 19647061531 19647061607 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1203)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 340486240 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1204 : (∀ t : ℝ, 1000000 ≤ t → t < 341291182 → RtT 2 1 1 10 t) ∧ InvT 341291182
  341268636972858016 341270261362766796 ∧
    ((19648246538 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((341291182 : ℕ) : ℝ) ∧ Real.log
      ((341291182 : ℕ) : ℝ) ≤ ((19648246619 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1203
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1204 340886989 340864151214073399 340865774698586249 19647061531 19647061607 341291182
      341268636972858016 341270261362766796 19648246538 19648246619 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1204)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 340886989 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1205 : (∀ t : ℝ, 1000000 ≤ t → t < 341703141 → RtT 2 1 1 10 t) ∧ InvT 341703141
  341682284081004967 341683909416616527 ∧
    ((19649452866 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((341703141 : ℕ) : ℝ) ∧ Real.log
      ((341703141 : ℕ) : ℝ) ≤ ((19649452952 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1204
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1205 341291182 341268636972858016 341270261362766796 19648246538 19648246619 341703141
      341682284081004967 341683909416616527 19649452866 19649452952 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1205)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 341291182 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1206 : (∀ t : ℝ, 1000000 ≤ t → t < 342103216 → RtT 2 1 1 10 t) ∧ InvT 342103216
  342082456639421209 342084082929129498 ∧
    ((19650623011 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((342103216 : ℕ) : ℝ) ∧ Real.log
      ((342103216 : ℕ) : ℝ) ≤ ((19650623090 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1205
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1206 341703141 341682284081004967 341683909416616527 19649452866 19649452952 342103216
      342082456639421209 342084082929129498 19650623011 19650623090 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1206)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 341703141 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1207 : (∀ t : ℝ, 1000000 ≤ t → t < 342516915 → RtT 2 1 1 10 t) ∧ InvT 342516915
  342496645045330154 342498272355236942 ∧
    ((19651831560 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((342516915 : ℕ) : ℝ) ∧ Real.log
      ((342516915 : ℕ) : ℝ) ≤ ((19651831645 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1206
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1207 342103216 342082456639421209 342084082929129498 19650623011 19650623090 342516915
      342496645045330154 342498272355236942 19651831560 19651831645 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1207)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 342103216 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1208 : (∀ t : ℝ, 1000000 ≤ t → t < 342921264 → RtT 2 1 1 10 t) ∧ InvT 342921264
  342898320471808804 342899948676649538 ∧
    ((19653011388 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((342921264 : ℕ) : ℝ) ∧ Real.log
      ((342921264 : ℕ) : ℝ) ≤ ((19653011468 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1207
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1208 342516915 342496645045330154 342498272355236942 19651831560 19651831645 342921264
      342898320471808804 342899948676649538 19653011388 19653011468 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1208)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 342516915 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1209 : (∀ t : ℝ, 1000000 ≤ t → t < 343335957 → RtT 2 1 1 10 t) ∧ InvT 343335957
  343314229822397225 343315858943423996 ∧
    ((19654219951 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((343335957 : ℕ) : ℝ) ∧ Real.log
      ((343335957 : ℕ) : ℝ) ≤ ((19654220034 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1208
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1209 342921264 342898320471808804 342899948676649538 19653011388 19653011468 343335957
      343314229822397225 343315858943423996 19654219951 19654220034 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1209)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 342921264 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1210 : (∀ t : ℝ, 1000000 ≤ t → t < 343748355 → RtT 2 1 1 10 t) ∧ InvT 343748355
  343727589909678254 343729219968760577 ∧
    ((19655420381 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((343748355 : ℕ) : ℝ) ∧ Real.log
      ((343748355 : ℕ) : ℝ) ≤ ((19655420463 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1209
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1210 343335957 343314229822397225 343315858943423996 19654219951 19654220034 343748355
      343727589909678254 343729219968760577 19655420381 19655420463 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1210)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 343335957 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1211 : (∀ t : ℝ, 1000000 ≤ t → t < 344163256 → RtT 2 1 1 10 t) ∧ InvT 344163256
  344142213534982826 344143844615271652 ∧
    ((19656626641 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((344163256 : ℕ) : ℝ) ∧ Real.log
      ((344163256 : ℕ) : ℝ) ≤ ((19656626725 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1210
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1211 343748355 343727589909678254 343729219968760577 19655420381 19655420463 344163256
      344142213534982826 344143844615271652 19656626641 19656626725 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1211)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 343748355 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1212 : (∀ t : ℝ, 1000000 ≤ t → t < 344568470 → RtT 2 1 1 10 t) ∧ InvT 344568470
  344549883945700875 344551516089243503 ∧
    ((19657803335 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((344568470 : ℕ) : ℝ) ∧ Real.log
      ((344568470 : ℕ) : ℝ) ≤ ((19657803424 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1211
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1212 344163256 344142213534982826 344143844615271652 19656626641 19656626725 344568470
      344549883945700875 344551516089243503 19657803335 19657803424 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1212)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 344163256 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1213 : (∀ t : ℝ, 1000000 ≤ t → t < 344982929 → RtT 2 1 1 10 t) ∧ InvT 344982929
  344963201349164204 344964834593237123 ∧
    ((19659005450 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((344982929 : ℕ) : ℝ) ∧ Real.log
      ((344982929 : ℕ) : ℝ) ≤ ((19659005535 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1212
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1213 344568470 344549883945700875 344551516089243503 19657803335 19657803424 344982929
      344963201349164204 344964834593237123 19659005450 19659005535 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1213)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 344568470 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1214 : (∀ t : ℝ, 1000000 ≤ t → t < 345391123 → RtT 2 1 1 10 t) ∧ InvT 345391123
  345369938218930318 345371572485325716 ∧
    ((19660187980 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((345391123 : ℕ) : ℝ) ∧ Real.log
      ((345391123 : ℕ) : ℝ) ≤ ((19660188066 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1213
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1214 344982929 344963201349164204 344964834593237123 19659005450 19659005535 345391123
      345369938218930318 345371572485325716 19660187980 19660188066 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1214)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 344982929 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1215 : (∀ t : ℝ, 1000000 ≤ t → t < 345803450 → RtT 2 1 1 10 t) ∧ InvT 345803450
  345783836625868815 345785471860984232 ∧
    ((19661381068 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((345803450 : ℕ) : ℝ) ∧ Real.log
      ((345803450 : ℕ) : ℝ) ≤ ((19661381149 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1214
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1215 345391123 345369938218930318 345371572485325716 19660187980 19660188066 345803450
      345783836625868815 345785471860984232 19661381068 19661381149 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1215)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 345391123 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1216 : (∀ t : ℝ, 1000000 ≤ t → t < 346217611 → RtT 2 1 1 10 t) ∧ InvT 346217611
  346198232010506490 346199868297946964 ∧
    ((19662578028 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((346217611 : ℕ) : ℝ) ∧ Real.log
      ((346217611 : ℕ) : ℝ) ≤ ((19662578111 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1215
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1216 345803450 345783836625868815 345785471860984232 19661381068 19661381149 346217611
      346198232010506490 346199868297946964 19662578028 19662578111 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1216)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 345803450 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1217 : (∀ t : ℝ, 1000000 ≤ t → t < 346629162 → RtT 2 1 1 10 t) ∧ InvT 346629162
  346608778791976132 346610416159283272 ∧
    ((19663766026 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((346629162 : ℕ) : ℝ) ∧ Real.log
      ((346629162 : ℕ) : ℝ) ≤ ((19663766113 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1216
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1217 346217611 346198232010506490 346199868297946964 19662578028 19662578111 346629162
      346608778791976132 346610416159283272 19663766026 19663766113 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1217)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 346217611 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1218 : (∀ t : ℝ, 1000000 ≤ t → t < 347046067 → RtT 2 1 1 10 t) ∧ InvT 347046067
  347026154498293336 347027792888189457 ∧
    ((19664968043 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((347046067 : ℕ) : ℝ) ∧ Real.log
      ((347046067 : ℕ) : ℝ) ≤ ((19664968130 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1217
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1218 346629162 346608778791976132 346610416159283272 19663766026 19663766113 347046067
      347026154498293336 347027792888189457 19664968043 19664968130 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1218)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 346629162 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1219 : (∀ t : ℝ, 1000000 ≤ t → t < 347456842 → RtT 2 1 1 10 t) ∧ InvT 347456842
  347436141625075149 347437781002433871 ∧
    ((19666150980 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((347456842 : ℕ) : ℝ) ∧ Real.log
      ((347456842 : ℕ) : ℝ) ≤ ((19666151061 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1218
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1219 347046067 347026154498293336 347027792888189457 19664968043 19664968130 347456842
      347436141625075149 347437781002433871 19666150980 19666151061 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1219)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 347046067 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1220 : (∀ t : ℝ, 1000000 ≤ t → t < 347865636 → RtT 2 1 1 10 t) ∧ InvT 347865636
  347842908311784590 347844548627003874 ∧
    ((19667326820 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((347865636 : ℕ) : ℝ) ∧ Real.log
      ((347865636 : ℕ) : ℝ) ≤ ((19667326901 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1219
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1220 347456842 347436141625075149 347437781002433871 19666150980 19666151061 347865636
      347842908311784590 347844548627003874 19667326820 19667326901 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1220)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 347456842 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1221 : (∀ t : ℝ, 1000000 ≤ t → t < 348268494 → RtT 2 1 1 10 t) ∧ InvT 348268494
  348243582455967755 348245223586337203 ∧
    ((19668484239 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((348268494 : ℕ) : ℝ) ∧ Real.log
      ((348268494 : ℕ) : ℝ) ≤ ((19668484312 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1220
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1221 347865636 347842908311784590 347844548627003874 19667326820 19667326901 348268494
      348243582455967755 348245223586337203 19668484239 19668484312 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1221)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 347865636 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1222 : (∀ t : ℝ, 1000000 ≤ t → t < 348672026 → RtT 2 1 1 10 t) ∧ InvT 348672026
  348646896173873310 348648538072357634 ∧
    ((19669642247 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((348672026 : ℕ) : ℝ) ∧ Real.log
      ((348672026 : ℕ) : ℝ) ≤ ((19669642322 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1221
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1222 348268494 348243582455967755 348245223586337203 19668484239 19668484312 348672026
      348646896173873310 348648538072357634 19669642247 19669642322 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1222)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 348268494 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1223 : (∀ t : ℝ, 1000000 ≤ t → t < 349076643 → RtT 2 1 1 10 t) ∧ InvT 349076643
  349051079522398855 349052722145786605 ∧
    ((19670802025 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((349076643 : ℕ) : ℝ) ∧ Real.log
      ((349076643 : ℕ) : ℝ) ≤ ((19670802102 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1222
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1223 348672026 348646896173873310 348648538072357634 19669642247 19669642322 349076643
      349051079522398855 349052722145786605 19670802025 19670802102 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1223)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 348672026 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1224 : (∀ t : ℝ, 1000000 ≤ t → t < 349476858 → RtT 2 1 1 10 t) ∧ InvT 349476858
  349453378390714354 349455021797437056 ∧
    ((19671947863 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((349476858 : ℕ) : ℝ) ∧ Real.log
      ((349476858 : ℕ) : ℝ) ≤ ((19671947941 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1223
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1224 349076643 349051079522398855 349052722145786605 19670802025 19670802102 349476858
      349453378390714354 349455021797437056 19671947863 19671947941 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1224)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 349076643 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1225 : (∀ t : ℝ, 1000000 ≤ t → t < 349886401 → RtT 2 1 1 10 t) ∧ InvT 349886401
  349864710966435934 349866355249152101 ∧
    ((19673119052 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((349886401 : ℕ) : ℝ) ∧ Real.log
      ((349886401 : ℕ) : ℝ) ≤ ((19673119130 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1224
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1225 349476858 349453378390714354 349455021797437056 19671947863 19671947941 349886401
      349864710966435934 349866355249152101 19673119052 19673119130 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1225)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 349476858 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1226 : (∀ t : ℝ, 1000000 ≤ t → t < 350294769 → RtT 2 1 1 10 t) ∧ InvT 350294769
  350275595726707363 350277241026847678 ∧
    ((19674285517 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((350294769 : ℕ) : ℝ) ∧ Real.log
      ((350294769 : ℕ) : ℝ) ≤ ((19674285597 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1225
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1226 349886401 349864710966435934 349866355249152101 19673119052 19673119130 350294769
      350275595726707363 350277241026847678 19674285517 19674285597 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1226)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 349886401 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1227 : (∀ t : ℝ, 1000000 ≤ t → t < 350706860 → RtT 2 1 1 10 t) ∧ InvT 350706860
  350685678611377465 350687324934324887 ∧
    ((19675461234 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((350706860 : ℕ) : ℝ) ∧ Real.log
      ((350706860 : ℕ) : ℝ) ≤ ((19675461318 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1226
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1227 350294769 350275595726707363 350277241026847678 19674285517 19674285597 350706860
      350685678611377465 350687324934324887 19675461234 19675461318 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1227)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 350294769 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1228 : (∀ t : ℝ, 1000000 ≤ t → t < 351120609 → RtT 2 1 1 10 t) ∧ InvT 351120609
  351098383347542943 351100030587738450 ∧
    ((19676640299 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((351120609 : ℕ) : ℝ) ∧ Real.log
      ((351120609 : ℕ) : ℝ) ≤ ((19676640378 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1227
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1228 350706860 350685678611377465 350687324934324887 19675461234 19675461318 351120609
      351098383347542943 351100030587738450 19676640299 19676640378 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1228)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 350706860 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1229 : (∀ t : ℝ, 1000000 ≤ t → t < 351533123 → RtT 2 1 1 10 t) ∧ InvT 351533123
  351510778166553141 351512426355555397 ∧
    ((19677814459 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((351533123 : ℕ) : ℝ) ∧ Real.log
      ((351533123 : ℕ) : ℝ) ≤ ((19677814539 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1228
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1229 351120609 351098383347542943 351100030587738450 19676640299 19676640378 351533123
      351510778166553141 351512426355555397 19677814459 19677814539 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1229)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 351120609 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1230 : (∀ t : ℝ, 1000000 ≤ t → t < 351943143 → RtT 2 1 1 10 t) ∧ InvT 351943143
  351919202857208059 351920851911973450 ∧
    ((19678980156 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((351943143 : ℕ) : ℝ) ∧ Real.log
      ((351943143 : ℕ) : ℝ) ≤ ((19678980237 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1229
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1230 351533123 351510778166553141 351512426355555397 19677814459 19677814539 351943143
      351919202857208059 351920851911973450 19678980156 19678980237 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1230)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 351533123 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1231 : (∀ t : ℝ, 1000000 ≤ t → t < 352348523 → RtT 2 1 1 10 t) ∧ InvT 352348523
  352324069954803042 352325719800114357 ∧
    ((19680131327 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((352348523 : ℕ) : ℝ) ∧ Real.log
      ((352348523 : ℕ) : ℝ) ≤ ((19680131404 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1230
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1231 351943143 351919202857208059 351920851911973450 19678980156 19678980237 352348523
      352324069954803042 352325719800114357 19680131327 19680131404 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1231)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 351943143 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1232 : (∀ t : ℝ, 1000000 ≤ t → t < 352761957 → RtT 2 1 1 10 t) ∧ InvT 352761957
  352739352285530640 352741003020224603 ∧
    ((19681304001 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((352761957 : ℕ) : ℝ) ∧ Real.log
      ((352761957 : ℕ) : ℝ) ≤ ((19681304085 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1231
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1232 352348523 352324069954803042 352325719800114357 19680131327 19680131404 352761957
      352739352285530640 352741003020224603 19681304001 19681304085 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1232)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 352348523 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1233 : (∀ t : ℝ, 1000000 ≤ t → t < 353163881 → RtT 2 1 1 10 t) ∧ InvT 353163881
  353142928668989530 353144580303135013 ∧
    ((19682442718 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((353163881 : ℕ) : ℝ) ∧ Real.log
      ((353163881 : ℕ) : ℝ) ≤ ((19682442797 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1232
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1233 352761957 352739352285530640 352741003020224603 19681304001 19681304085 353163881
      353142928668989530 353144580303135013 19682442718 19682442797 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1233)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 352761957 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1234 : (∀ t : ℝ, 1000000 ≤ t → t < 353575926 → RtT 2 1 1 10 t) ∧ InvT 353575926
  353552768200183431 353554420736152860 ∧
    ((19683608762 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((353575926 : ℕ) : ℝ) ∧ Real.log
      ((353575926 : ℕ) : ℝ) ≤ ((19683608842 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1233
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1234 353163881 353142928668989530 353144580303135013 19682442718 19682442797 353575926
      353552768200183431 353554420736152860 19683608762 19683608842 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1234)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 353163881 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1235 : (∀ t : ℝ, 1000000 ≤ t → t < 353982838 → RtT 2 1 1 10 t) ∧ InvT 353982838
  353960742194345675 353962395584486054 ∧
    ((19684758950 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((353982838 : ℕ) : ℝ) ∧ Real.log
      ((353982838 : ℕ) : ℝ) ≤ ((19684759029 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1234
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1235 353575926 353552768200183431 353554420736152860 19683608762 19683608842 353982838
      353960742194345675 353962395584486054 19684758950 19684759029 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1235)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 353575926 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1236 : (∀ t : ℝ, 1000000 ≤ t → t < 354390129 → RtT 2 1 1 10 t) ∧ InvT 354390129
  354368129719014365 354369784026104044 ∧
    ((19685908886 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((354390129 : ℕ) : ℝ) ∧ Real.log
      ((354390129 : ℕ) : ℝ) ≤ ((19685908965 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1235
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1236 353982838 353960742194345675 353962395584486054 19684758950 19684759029 354390129
      354368129719014365 354369784026104044 19685908886 19685908965 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1236)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 353982838 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1237 : (∀ t : ℝ, 1000000 ≤ t → t < 354795986 → RtT 2 1 1 10 t) ∧ InvT 354795986
  354773985711652218 354775640963617923 ∧
    ((19687053454 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((354795986 : ℕ) : ℝ) ∧ Real.log
      ((354795986 : ℕ) : ℝ) ≤ ((19687053534 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1236
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1237 354390129 354368129719014365 354369784026104044 19685908886 19685908965 354795986
      354773985711652218 354775640963617923 19687053454 19687053534 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1237)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 354390129 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1238 : (∀ t : ℝ, 1000000 ≤ t → t < 355208856 → RtT 2 1 1 10 t) ∧ InvT 355208856
  355187149947251776 355188806139808268 ∧
    ((19688216460 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((355208856 : ℕ) : ℝ) ∧ Real.log
      ((355208856 : ℕ) : ℝ) ≤ ((19688216540 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1237
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1238 354795986 354773985711652218 354775640963617923 19687053454 19687053534 355208856
      355187149947251776 355188806139808268 19688216460 19688216540 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1238)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 354795986 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1239 : (∀ t : ℝ, 1000000 ≤ t → t < 355623129 → RtT 2 1 1 10 t) ∧ InvT 355623129
  355602189333946991 355603846510696512 ∧
    ((19689382061 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((355623129 : ℕ) : ℝ) ∧ Real.log
      ((355623129 : ℕ) : ℝ) ≤ ((19689382142 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1238
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1239 355208856 355187149947251776 355188806139808268 19688216460 19688216540 355623129
      355602189333946991 355603846510696512 19689382061 19689382142 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1239)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 355208856 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1240 : (∀ t : ℝ, 1000000 ≤ t → t < 356023681 → RtT 2 1 1 10 t) ∧ InvT 356023681
  356001737256945339 356003395348737195 ∧
    ((19690507768 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((356023681 : ℕ) : ℝ) ∧ Real.log
      ((356023681 : ℕ) : ℝ) ≤ ((19690507844 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1239
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1240 355623129 355602189333946991 355603846510696512 19689382061 19689382142 356023681
      356001737256945339 356003395348737195 19690507768 19690507844 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1240)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 355623129 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1241 : (∀ t : ℝ, 1000000 ≤ t → t < 356436900 → RtT 2 1 1 10 t) ∧ InvT 356436900
  356415131429653510 356416790497238113 ∧
    ((19691667742 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((356436900 : ℕ) : ℝ) ∧ Real.log
      ((356436900 : ℕ) : ℝ) ≤ ((19691667822 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1240
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1241 356023681 356001737256945339 356003395348737195 19690507768 19690507844 356436900
      356415131429653510 356416790497238113 19691667742 19691667822 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1241)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 356023681 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1242 : (∀ t : ℝ, 1000000 ≤ t → t < 356853431 → RtT 2 1 1 10 t) ∧ InvT 356853431
  356832350654241294 356834010712755442 ∧
    ((19692835657 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((356853431 : ℕ) : ℝ) ∧ Real.log
      ((356853431 : ℕ) : ℝ) ≤ ((19692835740 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1241
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1242 356436900 356415131429653510 356416790497238113 19691667742 19691667822 356853431
      356832350654241294 356834010712755442 19692835657 19692835740 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1242)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 356436900 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1243 : (∀ t : ℝ, 1000000 ≤ t → t < 357264768 → RtT 2 1 1 10 t) ∧ InvT 357264768
  357243115409635888 357244776394169134 ∧
    ((19693987672 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((357264768 : ℕ) : ℝ) ∧ Real.log
      ((357264768 : ℕ) : ℝ) ≤ ((19693987752 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1242
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1243 356853431 356832350654241294 356834010712755442 19692835657 19692835740 357264768
      357243115409635888 357244776394169134 19693987672 19693987752 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1243)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 356853431 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1244 : (∀ t : ℝ, 1000000 ≤ t → t < 357679123 → RtT 2 1 1 10 t) ∧ InvT 357679123
  357656326692196964 357657988578511959 ∧
    ((19695146798 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((357679123 : ℕ) : ℝ) ∧ Real.log
      ((357679123 : ℕ) : ℝ) ≤ ((19695146878 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1243
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1244 357264768 357243115409635888 357244776394169134 19693987672 19693987752 357679123
      357656326692196964 357657988578511959 19695146798 19695146878 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1244)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 357264768 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1245 : (∀ t : ℝ, 1000000 ≤ t → t < 358085367 → RtT 2 1 1 10 t) ∧ InvT 358085367
  358063220040535231 358064882796542001 ∧
    ((19696281931 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((358085367 : ℕ) : ℝ) ∧ Real.log
      ((358085367 : ℕ) : ℝ) ≤ ((19696282011 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1244
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1245 357679123 357656326692196964 357657988578511959 19695146798 19695146878 358085367
      358063220040535231 358064882796542001 19696281931 19696282011 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1245)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 357679123 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1246 : (∀ t : ℝ, 1000000 ≤ t → t < 358489291 → RtT 2 1 1 10 t) ∧ InvT 358489291
  358465251921072420 358466915531715422 ∧
    ((19697409307 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((358489291 : ℕ) : ℝ) ∧ Real.log
      ((358489291 : ℕ) : ℝ) ≤ ((19697409383 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1245
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1246 358085367 358063220040535231 358064882796542001 19696281931 19696282011 358489291
      358465251921072420 358466915531715422 19697409307 19697409383 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1246)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 358085367 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1247 : (∀ t : ℝ, 1000000 ≤ t → t < 358897453 → RtT 2 1 1 10 t) ∧ InvT 358897453
  358874299743388364 358875964169989360 ∧
    ((19698547222 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((358897453 : ℕ) : ℝ) ∧ Real.log
      ((358897453 : ℕ) : ℝ) ≤ ((19698547297 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1246
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1247 358489291 358465251921072420 358466915531715422 19697409307 19697409383 358897453
      358874299743388364 358875964169989360 19698547222 19698547297 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1247)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 358489291 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1248 : (∀ t : ℝ, 1000000 ≤ t → t < 359302053 → RtT 2 1 1 10 t) ∧ InvT 359302053
  359279746316083933 359281411671479715 ∧
    ((19699673926 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((359302053 : ℕ) : ℝ) ∧ Real.log
      ((359302053 : ℕ) : ℝ) ≤ ((19699674002 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1247
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1248 358897453 358874299743388364 358875964169989360 19698547222 19698547297 359302053
      359279746316083933 359281411671479715 19699673926 19699674002 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1248)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 358897453 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1249 : (∀ t : ℝ, 1000000 ≤ t → t < 359715523 → RtT 2 1 1 10 t) ∧ InvT 359715523
  359691894759924084 359693561008816112 ∧
    ((19700824024 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((359715523 : ℕ) : ℝ) ∧ Real.log
      ((359715523 : ℕ) : ℝ) ≤ ((19700824099 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1248
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1249 359302053 359279746316083933 359281411671479715 19699673926 19699674002 359715523
      359691894759924084 359693561008816112 19700824024 19700824099 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1249)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 359302053 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1250 : (∀ t : ℝ, 1000000 ≤ t → t < 360118890 → RtT 2 1 1 10 t) ∧ InvT 360118890
  360093034214477055 360094701253546746 ∧
    ((19701944749 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((360118890 : ℕ) : ℝ) ∧ Real.log
      ((360118890 : ℕ) : ℝ) ≤ ((19701944824 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1249
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1250 359715523 359691894759924084 359693561008816112 19700824024 19700824099 360118890
      360093034214477055 360094701253546746 19701944749 19701944824 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1250)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 359715523 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1251 : (∀ t : ℝ, 1000000 ≤ t → t < 360520368 → RtT 2 1 1 10 t) ∧ InvT 360520368
  360491162407910161 360492830015391832 ∧
    ((19703058974 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((360520368 : ℕ) : ℝ) ∧ Real.log
      ((360520368 : ℕ) : ℝ) ≤ ((19703059048 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1250
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1251 360118890 360093034214477055 360094701253546746 19701944749 19701944824 360520368
      360491162407910161 360492830015391832 19703058974 19703059048 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1251)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 360118890 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1252 : (∀ t : ℝ, 1000000 ≤ t → t < 360906243 → RtT 2 1 1 10 t) ∧ InvT 360906243
  360878928874357921 360880597010536468 ∧
    ((19704128730 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((360906243 : ℕ) : ℝ) ∧ Real.log
      ((360906243 : ℕ) : ℝ) ≤ ((19704128805 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1251
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1252 360520368 360491162407910161 360492830015391832 19703058974 19703059048 360906243
      360878928874357921 360880597010536468 19704128730 19704128805 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1252)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 360520368 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1253 : (∀ t : ℝ, 1000000 ≤ t → t < 361308003 → RtT 2 1 1 10 t) ∧ InvT 361308003
  361280628291039063 361282297025541923 ∧
    ((19705241307 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((361308003 : ℕ) : ℝ) ∧ Real.log
      ((361308003 : ℕ) : ℝ) ≤ ((19705241384 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1252
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1253 360906243 360878928874357921 360880597010536468 19704128730 19704128805 361308003
      361280628291039063 361282297025541923 19705241307 19705241384 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1253)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 360906243 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1254 : (∀ t : ℝ, 1000000 ≤ t → t < 361710041 → RtT 2 1 1 10 t) ∧ InvT 361710041
  361683296252530266 361684965603422948 ∧
    ((19706353422 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((361710041 : ℕ) : ℝ) ∧ Real.log
      ((361710041 : ℕ) : ℝ) ≤ ((19706353492 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1253
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1254 361308003 361280628291039063 361282297025541923 19705241307 19705241384 361710041
      361683296252530266 361684965603422948 19706353422 19706353492 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1254)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 361308003 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1255 : (∀ t : ℝ, 1000000 ≤ t → t < 362112811 → RtT 2 1 1 10 t) ∧ InvT 362112811
  362085908130819621 362087578100047599 ∧
    ((19707466316 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((362112811 : ℕ) : ℝ) ∧ Real.log
      ((362112811 : ℕ) : ℝ) ≤ ((19707466391 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1254
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1255 361710041 361683296252530266 361684965603422948 19706353422 19706353492 362112811
      362085908130819621 362087578100047599 19707466316 19707466391 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1255)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 361710041 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1256 : (∀ t : ℝ, 1000000 ≤ t → t < 362517654 → RtT 2 1 1 10 t) ∧ InvT 362517654
  362491163880869776 362492834527857856 ∧
    ((19708583693 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((362517654 : ℕ) : ℝ) ∧ Real.log
      ((362517654 : ℕ) : ℝ) ≤ ((19708583768 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1255
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1256 362112811 362085908130819621 362087578100047599 19707466316 19707466391 362517654
      362491163880869776 362492834527857856 19708583693 19708583768 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1256)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 362112811 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1257 : (∀ t : ℝ, 1000000 ≤ t → t < 362918400 → RtT 2 1 1 10 t) ∧ InvT 362918400
  362891495530925961 362893166820888710 ∧
    ((19709688538 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((362918400 : ℕ) : ℝ) ∧ Real.log
      ((362918400 : ℕ) : ℝ) ≤ ((19709688614 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1256
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1257 362517654 362491163880869776 362492834527857856 19708583693 19708583768 362918400
      362891495530925961 362893166820888710 19709688538 19709688614 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1257)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 362517654 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1258 : (∀ t : ℝ, 1000000 ≤ t → t < 363325614 → RtT 2 1 1 10 t) ∧ InvT 363325614
  363301330424852423 363303002405903486 ∧
    ((19710809960 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((363325614 : ℕ) : ℝ) ∧ Real.log
      ((363325614 : ℕ) : ℝ) ≤ ((19710810034 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1257
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1258 362918400 362891495530925961 362893166820888710 19709688538 19709688614 363325614
      363301330424852423 363303002405903486 19710809960 19710810034 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1258)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 362918400 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1259 : (∀ t : ℝ, 1000000 ≤ t → t < 363725716 → RtT 2 1 1 10 t) ∧ InvT 363725716
  363699952881938140 363701625606700981 ∧
    ((19711910577 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((363725716 : ℕ) : ℝ) ∧ Real.log
      ((363725716 : ℕ) : ℝ) ≤ ((19711910651 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1258
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1259 363325614 363301330424852423 363303002405903486 19710809960 19710810034 363725716
      363699952881938140 363701625606700981 19711910577 19711910651 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1259)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 363325614 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1260 : (∀ t : ℝ, 1000000 ≤ t → t < 364133745 → RtT 2 1 1 10 t) ∧ InvT 364133745
  364108769460313077 364110442913394538 ∧
    ((19713031752 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((364133745 : ℕ) : ℝ) ∧ Real.log
      ((364133745 : ℕ) : ℝ) ≤ ((19713031827 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1259
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1260 363725716 363699952881938140 363701625606700981 19711910577 19711910651 364133745
      364108769460313077 364110442913394538 19713031752 19713031827 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1260)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 363725716 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1261 : (∀ t : ℝ, 1000000 ≤ t → t < 364535390 → RtT 2 1 1 10 t) ∧ InvT 364535390
  364508461987484991 364510136142226880 ∧
    ((19714134158 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((364535390 : ℕ) : ℝ) ∧ Real.log
      ((364535390 : ℕ) : ℝ) ≤ ((19714134235 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1260
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1261 364133745 364108769460313077 364110442913394538 19713031752 19713031827 364535390
      364508461987484991 364510136142226880 19714134158 19714134235 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1261)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 364133745 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1262 : (∀ t : ℝ, 1000000 ≤ t → t < 364944096 → RtT 2 1 1 10 t) ∧ InvT 364944096
  364916220710346824 364917895477308271 ∧
    ((19715254702 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((364944096 : ℕ) : ℝ) ∧ Real.log
      ((364944096 : ℕ) : ℝ) ≤ ((19715254773 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1261
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1262 364535390 364508461987484991 364510136142226880 19714134158 19714134235 364944096
      364916220710346824 364917895477308271 19715254702 19715254773 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1262)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 364535390 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1263 : (∀ t : ℝ, 1000000 ≤ t → t < 365350439 → RtT 2 1 1 10 t) ∧ InvT 365350439
  365323903917538821 365325579325178658 ∧
    ((19716367523 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((365350439 : ℕ) : ℝ) ∧ Real.log
      ((365350439 : ℕ) : ℝ) ≤ ((19716367597 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1262
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1263 364944096 364916220710346824 364917895477308271 19715254702 19715254773 365350439
      365323903917538821 365325579325178658 19716367523 19716367597 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1263)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 364944096 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1264 : (∀ t : ℝ, 1000000 ≤ t → t < 365751501 → RtT 2 1 1 10 t) ∧ InvT 365751501
  365727311616000001 365728987774812446 ∧
    ((19717464664 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((365751501 : ℕ) : ℝ) ∧ Real.log
      ((365751501 : ℕ) : ℝ) ≤ ((19717464738 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1263
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1264 365350439 365323903917538821 365325579325178658 19716367523 19716367597 365751501
      365727311616000001 365728987774812446 19717464664 19717464738 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1264)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 365350439 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1265 : (∀ t : ℝ, 1000000 ≤ t → t < 366152743 → RtT 2 1 1 10 t) ∧ InvT 366152743
  366129460177655378 366131137085022176 ∧
    ((19718561100 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((366152743 : ℕ) : ℝ) ∧ Real.log
      ((366152743 : ℕ) : ℝ) ≤ ((19718561168 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1264
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1265 365751501 365727311616000001 365728987774812446 19717464664 19717464738 366152743
      366129460177655378 366131137085022176 19718561100 19718561168 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1265)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 365751501 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1266 : (∀ t : ℝ, 1000000 ≤ t → t < 366560160 → RtT 2 1 1 10 t) ∧ InvT 366560160
  366537566660279236 366539244391060301 ∧
    ((19719673176 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((366560160 : ℕ) : ℝ) ∧ Real.log
      ((366560160 : ℕ) : ℝ) ≤ ((19719673249 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1265
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1266 366152743 366129460177655378 366131137085022176 19718561100 19718561168 366560160
      366537566660279236 366539244391060301 19719673176 19719673249 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1266)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 366152743 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1267 : (∀ t : ℝ, 1000000 ≤ t → t < 366965391 → RtT 2 1 1 10 t) ∧ InvT 366965391
  366942738034657231 366944416607440904 ∧
    ((19720778064 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((366965391 : ℕ) : ℝ) ∧ Real.log
      ((366965391 : ℕ) : ℝ) ≤ ((19720778136 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1266
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1267 366560160 366537566660279236 366539244391060301 19719673176 19719673249 366965391
      366942738034657231 366944416607440904 19720778064 19720778136 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1267)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 366560160 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1268 : (∀ t : ℝ, 1000000 ≤ t → t < 367366760 → RtT 2 1 1 10 t) ∧ InvT 367366760
  367344263842708488 367345943240800794 ∧
    ((19721871214 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((367366760 : ℕ) : ℝ) ∧ Real.log
      ((367366760 : ℕ) : ℝ) ≤ ((19721871289 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1267
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1268 366965391 366942738034657231 366944416607440904 19720778064 19720778136 367366760
      367344263842708488 367345943240800794 19721871214 19721871289 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1268)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 366965391 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1269 : (∀ t : ℝ, 1000000 ≤ t → t < 367782509 → RtT 2 1 1 10 t) ∧ InvT 367782509
  367761175998460707 367762856317768073 ∧
    ((19723002275 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((367782509 : ℕ) : ℝ) ∧ Real.log
      ((367782509 : ℕ) : ℝ) ≤ ((19723002352 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1268
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1269 367366760 367344263842708488 367345943240800794 19721871214 19721871289 367782509
      367761175998460707 367762856317768073 19723002275 19723002352 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1269)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 367366760 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1270 : (∀ t : ℝ, 1000000 ≤ t → t < 368186822 → RtT 2 1 1 10 t) ∧ InvT 368186822
  368163674068825739 368165355286480148 ∧
    ((19724100999 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((368186822 : ℕ) : ℝ) ∧ Real.log
      ((368186822 : ℕ) : ℝ) ≤ ((19724101074 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1269
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1270 367782509 367761175998460707 367762856317768073 19723002275 19723002352 368186822
      368163674068825739 368165355286480148 19724100999 19724101074 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1270)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 367782509 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1271 : (∀ t : ℝ, 1000000 ≤ t → t < 368594117 → RtT 2 1 1 10 t) ∧ InvT 368594117
  368569449281223889 368571131284992891 ∧
    ((19725206606 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((368594117 : ℕ) : ℝ) ∧ Real.log
      ((368594117 : ℕ) : ℝ) ≤ ((19725206682 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1270
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1271 368186822 368163674068825739 368165355286480148 19724100999 19724101074 368594117
      368569449281223889 368571131284992891 19725206606 19725206682 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1271)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 368186822 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1272 : (∀ t : ℝ, 1000000 ≤ t → t < 368997272 → RtT 2 1 1 10 t) ∧ InvT 368997272
  368973077262896135 368974760038953773 ∧
    ((19726299772 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((368997272 : ℕ) : ℝ) ∧ Real.log
      ((368997272 : ℕ) : ℝ) ≤ ((19726299845 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1271
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1272 368594117 368569449281223889 368571131284992891 19725206606 19725206682 368997272
      368973077262896135 368974760038953773 19726299772 19726299845 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1272)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 368594117 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1273 : (∀ t : ℝ, 1000000 ≤ t → t < 369408006 → RtT 2 1 1 10 t) ∧ InvT 369408006
  369380850742330899 369382534239389955 ∧
    ((19727412263 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((369408006 : ℕ) : ℝ) ∧ Real.log
      ((369408006 : ℕ) : ℝ) ≤ ((19727412339 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1272
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1273 368997272 368973077262896135 368974760038953773 19726299772 19726299845 369408006
      369380850742330899 369382534239389955 19727412263 19727412339 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1273)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 368997272 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1274 : (∀ t : ℝ, 1000000 ≤ t → t < 369817855 → RtT 2 1 1 10 t) ∧ InvT 369817855
  369791211837660948 369792895996705507 ∧
    ((19728521121 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((369817855 : ℕ) : ℝ) ∧ Real.log
      ((369817855 : ℕ) : ℝ) ≤ ((19728521196 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1273
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1274 369408006 369380850742330899 369382534239389955 19727412263 19727412339 369817855
      369791211837660948 369792895996705507 19728521121 19728521196 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1274)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 369408006 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1275 : (∀ t : ℝ, 1000000 ≤ t → t < 370218808 → RtT 2 1 1 10 t) ∧ InvT 370218808
  370193092491545010 370194777341943269 ∧
    ((19729604724 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((370218808 : ℕ) : ℝ) ∧ Real.log
      ((370218808 : ℕ) : ℝ) ≤ ((19729604795 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1274
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1275 369817855 369791211837660948 369792895996705507 19728521121 19728521196 370218808
      370193092491545010 370194777341943269 19729604724 19729604795 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1275)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 369817855 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1276 : (∀ t : ℝ, 1000000 ≤ t → t < 370622192 → RtT 2 1 1 10 t) ∧ InvT 370622192
  370593732580060944 370595418065236738 ∧
    ((19730693715 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((370622192 : ℕ) : ℝ) ∧ Real.log
      ((370622192 : ℕ) : ℝ) ≤ ((19730693786 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1275
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1276 370218808 370193092491545010 370194777341943269 19729604724 19729604795 370622192
      370593732580060944 370595418065236738 19730693715 19730693786 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1276)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 370218808 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1277 : (∀ t : ℝ, 1000000 ≤ t → t < 371000221 → RtT 2 1 1 10 t) ∧ InvT 371000221
  370970183955859250 370971869931209703 ∧
    ((19731713179 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((371000221 : ℕ) : ℝ) ∧ Real.log
      ((371000221 : ℕ) : ℝ) ≤ ((19731713251 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1276
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1277 370622192 370593732580060944 370595418065236738 19730693715 19730693786 371000221
      370970183955859250 370971869931209703 19731713179 19731713251 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1277)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 370622192 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1278 : (∀ t : ℝ, 1000000 ≤ t → t < 371368660 → RtT 2 1 1 10 t) ∧ InvT 371368660
  371339689068364041 371341375510234580 ∧
    ((19732705787 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((371368660 : ℕ) : ℝ) ∧ Real.log
      ((371368660 : ℕ) : ℝ) ≤ ((19732705854 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1277
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1278 371000221 370970183955859250 370971869931209703 19731713179 19731713251 371368660
      371339689068364041 371341375510234580 19732705787 19732705854 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1278)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 371000221 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1279 : (∀ t : ℝ, 1000000 ≤ t → t < 371727506 → RtT 2 1 1 10 t) ∧ InvT 371727506
  371696701685263392 371698388566000311 ∧
    ((19733671604 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((371727506 : ℕ) : ℝ) ∧ Real.log
      ((371727506 : ℕ) : ℝ) ≤ ((19733671663 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1278
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1279 371368660 371339689068364041 371341375510234580 19732705787 19732705854 371727506
      371696701685263392 371698388566000311 19733671604 19733671663 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1279)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 371368660 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1280 : (∀ t : ℝ, 1000000 ≤ t → t < 372116743 → RtT 2 1 1 10 t) ∧ InvT 372116743
  372087892315238204 372089579717897513 ∧
    ((19734718151 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((372116743 : ℕ) : ℝ) ∧ Real.log
      ((372116743 : ℕ) : ℝ) ≤ ((19734718225 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1279
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1280 371727506 371696701685263392 371698388566000311 19733671604 19733671663 372116743
      372087892315238204 372089579717897513 19734718151 19734718225 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1280)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 371727506 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1281 : (∀ t : ℝ, 1000000 ≤ t → t < 372516934 → RtT 2 1 1 10 t) ∧ InvT 372516934
  372487373033610128 372489060995684843 ∧
    ((19735793020 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((372516934 : ℕ) : ℝ) ∧ Real.log
      ((372516934 : ℕ) : ℝ) ≤ ((19735793092 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1280
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1281 372116743 372087892315238204 372089579717897513 19734718151 19734718225 372516934
      372487373033610128 372489060995684843 19735793020 19735793092 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1281)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 372116743 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1282 : (∀ t : ℝ, 1000000 ≤ t → t < 372849566 → RtT 2 1 1 10 t) ∧ InvT 372849566
  372818408786444644 372820097123898001 ∧
    ((19736685553 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((372849566 : ℕ) : ℝ) ∧ Real.log
      ((372849566 : ℕ) : ℝ) ≤ ((19736685620 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1281
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1282 372516934 372487373033610128 372489060995684843 19735793020 19735793092 372849566
      372818408786444644 372820097123898001 19736685553 19736685620 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1282)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 372516934 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1283 : (∀ t : ℝ, 1000000 ≤ t → t < 373163106 → RtT 2 1 1 10 t) ∧ InvT 373163106
  373131912791883589 373133601464608050 ∧
    ((19737526131 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((373163106 : ℕ) : ℝ) ∧ Real.log
      ((373163106 : ℕ) : ℝ) ≤ ((19737526193 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1282
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1283 372849566 372818408786444644 372820097123898001 19736685553 19736685620 373163106
      373131912791883589 373133601464608050 19737526131 19737526193 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1283)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 372849566 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1284 : (∀ t : ℝ, 1000000 ≤ t → t < 373491167 → RtT 2 1 1 10 t) ∧ InvT 373491167
  373461418201347392 373463107242973829 ∧
    ((19738404881 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((373491167 : ℕ) : ℝ) ∧ Real.log
      ((373491167 : ℕ) : ℝ) ≤ ((19738404945 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1283
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1284 373163106 373131912791883589 373133601464608050 19737526131 19737526193 373491167
      373461418201347392 373463107242973829 19738404881 19738404945 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1284)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 373163106 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1285 : (∀ t : ℝ, 1000000 ≤ t → t < 373866225 → RtT 2 1 1 10 t) ∧ InvT 373866225
  373835628111506357 373837317631379973 ∧
    ((19739408569 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((373866225 : ℕ) : ℝ) ∧ Real.log
      ((373866225 : ℕ) : ℝ) ≤ ((19739408640 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1284
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1285 373491167 373461418201347392 373463107242973829 19738404881 19738404945 373866225
      373835628111506357 373837317631379973 19739408569 19739408640 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1285)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 373491167 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1286 : (∀ t : ℝ, 1000000 ≤ t → t < 374163482 → RtT 2 1 1 10 t) ∧ InvT 374163482
  374133718812916802 374135408634575655 ∧
    ((19740203348 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((374163482 : ℕ) : ℝ) ∧ Real.log
      ((374163482 : ℕ) : ℝ) ≤ ((19740203407 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1285
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1286 373866225 373835628111506357 373837317631379973 19739408569 19739408640 374163482
      374133718812916802 374135408634575655 19740203348 19740203407 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1286)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 373866225 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1287 : (∀ t : ℝ, 1000000 ≤ t → t < 374529769 → RtT 2 1 1 10 t) ∧ InvT 374529769
  374501783826625475 374503474108282230 ∧
    ((19741181812 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((374529769 : ℕ) : ℝ) ∧ Real.log
      ((374529769 : ℕ) : ℝ) ≤ ((19741181882 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1286
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1287 374163482 374133718812916802 374135408634575655 19740203348 19740203407 374529769
      374501783826625475 374503474108282230 19741181812 19741181882 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1287)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 374163482 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1288 : (∀ t : ℝ, 1000000 ≤ t → t < 374934139 → RtT 2 1 1 10 t) ∧ InvT 374934139
  374907317937438629 374909008853662537 ∧
    ((19742260902 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((374934139 : ℕ) : ℝ) ∧ Real.log
      ((374934139 : ℕ) : ℝ) ≤ ((19742260974 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1287
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1288 374529769 374501783826625475 374503474108282230 19741181812 19741181882 374934139
      374907317937438629 374909008853662537 19742260902 19742260974 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1288)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 374529769 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1289 : (∀ t : ℝ, 1000000 ≤ t → t < 375341867 → RtT 2 1 1 10 t) ∧ InvT 375341867
  375317928348586853 375319620047988624 ∧
    ((19743347779 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((375341867 : ℕ) : ℝ) ∧ Real.log
      ((375341867 : ℕ) : ℝ) ≤ ((19743347851 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1288
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1289 374934139 374907317937438629 374909008853662537 19742260902 19742260974 375341867
      375317928348586853 375319620047988624 19743347779 19743347851 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1289)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 374934139 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1290 : (∀ t : ℝ, 1000000 ≤ t → t < 375746795 → RtT 2 1 1 10 t) ∧ InvT 375746795
  375721986638956778 375723679100337845 ∧
    ((19744426023 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((375746795 : ℕ) : ℝ) ∧ Real.log
      ((375746795 : ℕ) : ℝ) ≤ ((19744426093 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1289
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1290 375341867 375317928348586853 375319620047988624 19743347779 19743347851 375746795
      375721986638956778 375723679100337845 19744426023 19744426093 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1290)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 375341867 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1291 : (∀ t : ℝ, 1000000 ≤ t → t < 376152020 → RtT 2 1 1 10 t) ∧ InvT 376152020
  376126363078673744 376128056329743582 ∧
    ((19745503890 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((376152020 : ℕ) : ℝ) ∧ Real.log
      ((376152020 : ℕ) : ℝ) ≤ ((19745503965 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1290
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1291 375746795 375721986638956778 375723679100337845 19744426023 19744426093 376152020
      376126363078673744 376128056329743582 19745503890 19745503965 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1291)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 375746795 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1292 : (∀ t : ℝ, 1000000 ≤ t → t < 376565543 → RtT 2 1 1 10 t) ∧ InvT 376565543
  376542510760234321 376544204812163867 ∧
    ((19746602639 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((376565543 : ℕ) : ℝ) ∧ Real.log
      ((376565543 : ℕ) : ℝ) ≤ ((19746602710 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1291
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1292 376152020 376126363078673744 376128056329743582 19745503890 19745503965 376565543
      376542510760234321 376544204812163867 19746602639 19746602710 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1292)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 376152020 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1293 : (∀ t : ℝ, 1000000 ≤ t → t < 376966034 → RtT 2 1 1 10 t) ∧ InvT 376966034
  376943949831340612 376945644748686676 ∧
    ((19747665607 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((376966034 : ℕ) : ℝ) ∧ Real.log
      ((376966034 : ℕ) : ℝ) ≤ ((19747665680 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1292
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1293 376565543 376542510760234321 376544204812163867 19746602639 19746602710 376966034
      376943949831340612 376945644748686676 19747665607 19747665680 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1293)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 376565543 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1294 : (∀ t : ℝ, 1000000 ≤ t → t < 377366270 → RtT 2 1 1 10 t) ∧ InvT 377366270
  377344778541939176 377346474357797147 ∧
    ((19748726776 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((377366270 : ℕ) : ℝ) ∧ Real.log
      ((377366270 : ℕ) : ℝ) ≤ ((19748726849 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1293
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1294 376966034 376943949831340612 376945644748686676 19747665607 19747665680 377366270
      377344778541939176 377346474357797147 19748726776 19748726849 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1294)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 376966034 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1295 : (∀ t : ℝ, 1000000 ≤ t → t < 377780373 → RtT 2 1 1 10 t) ∧ InvT 377780373
  377759591864623681 377761288641331610 ∧
    ((19749823524 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((377780373 : ℕ) : ℝ) ∧ Real.log
      ((377780373 : ℕ) : ℝ) ≤ ((19749823600 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1294
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1295 377366270 377344778541939176 377346474357797147 19748726776 19748726849 377780373
      377759591864623681 377761288641331610 19749823524 19749823600 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1295)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 377366270 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1296 : (∀ t : ℝ, 1000000 ≤ t → t < 378197668 → RtT 2 1 1 10 t) ∧ InvT 378197668
  378180254607508757 378181952408300083 ∧
    ((19750927509 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((378197668 : ℕ) : ℝ) ∧ Real.log
      ((378197668 : ℕ) : ℝ) ≤ ((19750927589 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1295
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1296 377780373 377759591864623681 377761288641331610 19749823524 19749823600 378197668
      378180254607508757 378181952408300083 19750927509 19750927589 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1296)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 377780373 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1297 : (∀ t : ℝ, 1000000 ≤ t → t < 378607006 → RtT 2 1 1 10 t) ∧ InvT 378607006
  378589563789888655 378591262527329601 ∧
    ((19752009265 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((378607006 : ℕ) : ℝ) ∧ Real.log
      ((378607006 : ℕ) : ℝ) ≤ ((19752009339 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1296
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1297 378197668 378180254607508757 378181952408300083 19750927509 19750927589 378607006
      378589563789888655 378591262527329601 19752009265 19752009339 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1297)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 378197668 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1298 : (∀ t : ℝ, 1000000 ≤ t → t < 379017556 → RtT 2 1 1 10 t) ∧ InvT 379017556
  379000653421774662 379002353141333377 ∧
    ((19753093047 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((379017556 : ℕ) : ℝ) ∧ Real.log
      ((379017556 : ℕ) : ℝ) ≤ ((19753093123 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1297
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1298 378607006 378589563789888655 378591262527329601 19752009265 19752009339 379017556
      379000653421774662 379002353141333377 19753093047 19753093123 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1298)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 378607006 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1299 : (∀ t : ℝ, 1000000 ≤ t → t < 379430506 → RtT 2 1 1 10 t) ∧ InvT 379430506
  379412516286836808 379414216995456908 ∧
    ((19754181979 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((379430506 : ℕ) : ℝ) ∧ Real.log
      ((379430506 : ℕ) : ℝ) ≤ ((19754182058 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1298
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1299 379017556 379000653421774662 379002353141333377 19753093047 19753093123 379430506
      379412516286836808 379414216995456908 19754181979 19754182058 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1299)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 379017556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1300 : (∀ t : ℝ, 1000000 ≤ t → t < 379833976 → RtT 2 1 1 10 t) ∧ InvT 379833976
  379817270137846929 379818971795063493 ∧
    ((19755244775 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((379833976 : ℕ) : ℝ) ∧ Real.log
      ((379833976 : ℕ) : ℝ) ≤ ((19755244846 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1299
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1300 379430506 379412516286836808 379414216995456908 19754181979 19754182058 379833976
      379817270137846929 379818971795063493 19755244775 19755244846 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1300)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 379430506 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1301 : (∀ t : ℝ, 1000000 ≤ t → t < 380239510 → RtT 2 1 1 10 t) ∧ InvT 380239510
  380222658248887833 380224360820193287 ∧
    ((19756311864 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((380239510 : ℕ) : ℝ) ∧ Real.log
      ((380239510 : ℕ) : ℝ) ≤ ((19756311937 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1300
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1301 379833976 379817270137846929 379818971795063493 19755244775 19755244846 380239510
      380222658248887833 380224360820193287 19756311864 19756311937 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1301)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 379833976 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1302 : (∀ t : ℝ, 1000000 ≤ t → t < 380644698 → RtT 2 1 1 10 t) ∧ InvT 380644698
  380630913250753198 380632616640807475 ∧
    ((19757376910 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((380644698 : ℕ) : ℝ) ∧ Real.log
      ((380644698 : ℕ) : ℝ) ≤ ((19757376982 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1301
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1302 380239510 380222658248887833 380224360820193287 19756311864 19756311937 380644698
      380630913250753198 380632616640807475 19757376910 19757376982 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1302)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 380239510 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1303 : (∀ t : ℝ, 1000000 ≤ t → t < 381058126 → RtT 2 1 1 10 t) ∧ InvT 381058126
  381043734806735817 381045438930255340 ∧
    ((19758462450 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((381058126 : ℕ) : ℝ) ∧ Real.log
      ((381058126 : ℕ) : ℝ) ≤ ((19758462521 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1302
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1303 380644698 380630913250753198 380632616640807475 19757376910 19757376982 381058126
      381043734806735817 381045438930255340 19758462450 19758462521 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1303)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 380644698 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1304 : (∀ t : ℝ, 1000000 ≤ t → t < 381461776 → RtT 2 1 1 10 t) ∧ InvT 381461776
  381447627956598574 381449332828060906 ∧
    ((19759521174 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((381461776 : ℕ) : ℝ) ∧ Real.log
      ((381461776 : ℕ) : ℝ) ≤ ((19759521243 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1303
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1304 381058126 381043734806735817 381045438930255340 19758462450 19758462521 381461776
      381447627956598574 381449332828060906 19759521174 19759521243 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1304)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 381058126 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1305 : (∀ t : ℝ, 1000000 ≤ t → t < 381874498 → RtT 2 1 1 10 t) ∧ InvT 381874498
  381860731411962698 381862437038249749 ∧
    ((19760602536 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((381874498 : ℕ) : ℝ) ∧ Real.log
      ((381874498 : ℕ) : ℝ) ≤ ((19760602612 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1304
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1305 381461776 381447627956598574 381449332828060906 19759521174 19759521243 381874498
      381860731411962698 381862437038249749 19760602536 19760602612 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1305)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 381461776 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1306 : (∀ t : ℝ, 1000000 ≤ t → t < 382283658 → RtT 2 1 1 10 t) ∧ InvT 382283658
  382269114723167395 382270821171748249 ∧
    ((19761673414 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((382283658 : ℕ) : ℝ) ∧ Real.log
      ((382283658 : ℕ) : ℝ) ≤ ((19761673488 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1305
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1306 381874498 381860731411962698 381862437038249749 19760602536 19760602612 382283658
      382269114723167395 382270821171748249 19761673414 19761673488 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1306)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 381874498 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1307 : (∀ t : ℝ, 1000000 ≤ t → t < 382690036 → RtT 2 1 1 10 t) ∧ InvT 382690036
  382676808638952344 382678515872611168 ∧
    ((19762735878 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((382690036 : ℕ) : ℝ) ∧ Real.log
      ((382690036 : ℕ) : ℝ) ≤ ((19762735948 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1306
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1307 382283658 382269114723167395 382270821171748249 19761673414 19761673488 382690036
      382676808638952344 382678515872611168 19762735878 19762735948 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1307)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 382283658 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1308 : (∀ t : ℝ, 1000000 ≤ t → t < 383102140 → RtT 2 1 1 10 t) ∧ InvT 383102140
  383087726243678565 383089434225070890 ∧
    ((19763812163 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((383102140 : ℕ) : ℝ) ∧ Real.log
      ((383102140 : ℕ) : ℝ) ≤ ((19763812233 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1307
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1308 382690036 382676808638952344 382678515872611168 19762735878 19762735948 383102140
      383087726243678565 383089434225070890 19763812163 19763812233 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1308)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 382690036 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1309 : (∀ t : ℝ, 1000000 ≤ t → t < 383515882 → RtT 2 1 1 10 t) ∧ InvT 383515882
  383501927357049763 383503636093832893 ∧
    ((19764891555 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((383515882 : ℕ) : ℝ) ∧ Real.log
      ((383515882 : ℕ) : ℝ) ≤ ((19764891628 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1308
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1309 383102140 383087726243678565 383089434225070890 19763812163 19763812233 383515882
      383501927357049763 383503636093832893 19764891555 19764891628 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1309)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 383102140 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1310 : (∀ t : ℝ, 1000000 ≤ t → t < 383920000 → RtT 2 1 1 10 t) ∧ InvT 383920000
  383904350856086121 383906060360414751 ∧
    ((19765944719 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((383920000 : ℕ) : ℝ) ∧ Real.log
      ((383920000 : ℕ) : ℝ) ≤ ((19765944791 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1309
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1310 383515882 383501927357049763 383503636093832893 19764891555 19764891628 383920000
      383904350856086121 383906060360414751 19765944719 19765944791 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1310)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 383515882 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1311 : (∀ t : ℝ, 1000000 ≤ t → t < 384329020 → RtT 2 1 1 10 t) ∧ InvT 384329020
  384314366474085352 384316076800737363 ∧
    ((19767009531 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((384329020 : ℕ) : ℝ) ∧ Real.log
      ((384329020 : ℕ) : ℝ) ≤ ((19767009603 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1310
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1311 383920000 383904350856086121 383906060360414751 19765944719 19765944791 384329020
      384314366474085352 384316076800737363 19767009531 19767009603 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1311)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 383920000 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1312 : (∀ t : ℝ, 1000000 ≤ t → t < 384742116 → RtT 2 1 1 10 t) ∧ InvT 384742116
  384725293819132927 384727005043828064 ∧
    ((19768083803 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((384742116 : ℕ) : ℝ) ∧ Real.log
      ((384742116 : ℕ) : ℝ) ≤ ((19768083877 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1311
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1312 384329020 384314366474085352 384316076800737363 19767009531 19767009603 384742116
      384725293819132927 384727005043828064 19768083803 19768083877 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1312)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 384329020 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1313 : (∀ t : ℝ, 1000000 ≤ t → t < 385158156 → RtT 2 1 1 10 t) ∧ InvT 385158156
  385141225176687604 385142937278194343 ∧
    ((19769164568 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((385158156 : ℕ) : ℝ) ∧ Real.log
      ((385158156 : ℕ) : ℝ) ≤ ((19769164638 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1312
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1313 384742116 384725293819132927 384727005043828064 19768083803 19768083877 385158156
      385141225176687604 385142937278194343 19769164568 19769164638 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1313)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 384742116 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1314 : (∀ t : ℝ, 1000000 ≤ t → t < 385561572 → RtT 2 1 1 10 t) ∧ InvT 385561572
  385544150712967687 385545863704737243 ∧
    ((19770211421 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((385561572 : ℕ) : ℝ) ∧ Real.log
      ((385561572 : ℕ) : ℝ) ≤ ((19770211494 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1313
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1314 385158156 385141225176687604 385142937278194343 19769164568 19769164638 385561572
      385544150712967687 385545863704737243 19770211421 19770211494 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1314)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 385158156 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1315 : (∀ t : ℝ, 1000000 ≤ t → t < 385974780 → RtT 2 1 1 10 t) ∧ InvT 385974780
  385958070602937451 385959784529998076 ∧
    ((19771282551 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((385974780 : ℕ) : ℝ) ∧ Real.log
      ((385974780 : ℕ) : ℝ) ≤ ((19771282625 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1314
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1315 385561572 385544150712967687 385545863704737243 19770211421 19770211494 385974780
      385958070602937451 385959784529998076 19771282551 19771282625 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1315)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 385561572 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1316 : (∀ t : ℝ, 1000000 ≤ t → t < 386389056 → RtT 2 1 1 10 t) ∧ InvT 386389056
  386370431200060222 386372146145070523 ∧
    ((19772355301 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((386389056 : ℕ) : ℝ) ∧ Real.log
      ((386389056 : ℕ) : ℝ) ≤ ((19772355375 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1315
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1316 385974780 385958070602937451 385959784529998076 19771282551 19771282625 386389056
      386370431200060222 386372146145070523 19772355301 19772355375 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1316)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 385974780 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1317 : (∀ t : ℝ, 1000000 ≤ t → t < 386789461 → RtT 2 1 1 10 t) ∧ InvT 386789461
  386769981172959585 386771697115504301 ∧
    ((19773391037 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((386789461 : ℕ) : ℝ) ∧ Real.log
      ((386789461 : ℕ) : ℝ) ≤ ((19773391111 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1316
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1317 386389056 386370431200060222 386372146145070523 19772355301 19772355375 386789461
      386769981172959585 386771697115504301 19773391037 19773391111 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1317)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 386389056 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1318 : (∀ t : ℝ, 1000000 ≤ t → t < 387198588 → RtT 2 1 1 10 t) ∧ InvT 387198588
  387181100234640224 387182817177611286 ∧
    ((19774448230 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((387198588 : ℕ) : ℝ) ∧ Real.log
      ((387198588 : ℕ) : ℝ) ≤ ((19774448303 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1317
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1318 386789461 386769981172959585 386771697115504301 19773391037 19773391111 387198588
      387181100234640224 387182817177611286 19774448230 19774448303 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1318)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 386789461 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1319 : (∀ t : ℝ, 1000000 ≤ t → t < 387613768 → RtT 2 1 1 10 t) ∧ InvT 387613768
  387597521393569405 387599239278295179 ∧
    ((19775519921 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((387613768 : ℕ) : ℝ) ∧ Real.log
      ((387613768 : ℕ) : ℝ) ≤ ((19775519994 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1318
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1319 387198588 387181100234640224 387182817177611286 19774448230 19774448303 387613768
      387597521393569405 387599239278295179 19775519921 19775519994 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1319)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 387198588 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
