/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1440
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1445
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1450
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1455
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1460
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1465
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1470
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1475
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1480
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1485
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1490
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1495
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1500
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1505
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1510
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1515
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1520
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1525
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1530
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1535
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1540
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1545
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1550
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1555
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage11

/-! Sieve estimates for checkpoints 1440 through 1559. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg1440 : (∀ t : ℝ, 1000000 ≤ t → t < 437195719 → RtT 2 1 1 10 t) ∧ InvT 437195719
  437170494740037622 437172325601936070 ∧
    ((19895891493 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((437195719 : ℕ) : ℝ) ∧ Real.log
      ((437195719 : ℕ) : ℝ) ≤ ((19895891553 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1439
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1440 436792679 436769005367220617 436770835417673262 19894969190 19894969252 437195719
      437170494740037622 437172325601936070 19895891493 19895891553 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1440)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 436792679 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1441 : (∀ t : ℝ, 1000000 ≤ t → t < 437600807 → RtT 2 1 1 10 t) ∧ InvT 437600807
  437574847933179433 437576679580502493 ∧
    ((19896817623 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((437600807 : ℕ) : ℝ) ∧ Real.log
      ((437600807 : ℕ) : ℝ) ≤ ((19896817685 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1440
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1441 437195719 437170494740037622 437172325601936070 19895891493 19895891553 437600807
      437574847933179433 437576679580502493 19896817623 19896817685 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1441)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 437195719 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1442 : (∀ t : ℝ, 1000000 ≤ t → t < 438008859 → RtT 2 1 1 10 t) ∧ InvT 438008859
  437984333610941581 437986166059187511 ∧
    ((19897749661 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((438008859 : ℕ) : ℝ) ∧ Real.log
      ((438008859 : ℕ) : ℝ) ≤ ((19897749727 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1441
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1442 437600807 437574847933179433 437576679580502493 19896817623 19896817685 438008859
      437984333610941581 437986166059187511 19897749661 19897749727 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1442)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 437600807 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1443 : (∀ t : ℝ, 1000000 ≤ t → t < 438417367 → RtT 2 1 1 10 t) ∧ InvT 438417367
  438392465524125566 438394298769909986 ∧
    ((19898681877 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((438417367 : ℕ) : ℝ) ∧ Real.log
      ((438417367 : ℕ) : ℝ) ≤ ((19898681937 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1442
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1443 438008859 437984333610941581 437986166059187511 19897749661 19897749727 438417367
      438392465524125566 438394298769909986 19898681877 19898681937 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1443)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 438008859 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1444 : (∀ t : ℝ, 1000000 ≤ t → t < 438822512 → RtT 2 1 1 10 t) ∧ InvT 438822512
  438799701105338661 438801535175531695 ∧
    ((19899605556 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((438822512 : ℕ) : ℝ) ∧ Real.log
      ((438822512 : ℕ) : ℝ) ≤ ((19899605618 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1443
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1444 438417367 438392465524125566 438394298769909986 19898681877 19898681937 438822512
      438799701105338661 438801535175531695 19899605556 19899605618 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1444)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 438417367 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1445 : (∀ t : ℝ, 1000000 ≤ t → t < 439224153 → RtT 2 1 1 10 t) ∧ InvT 439224153
  439201323736009511 439203158686479510 ∧
    ((19900520410 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((439224153 : ℕ) : ℝ) ∧ Real.log
      ((439224153 : ℕ) : ℝ) ≤ ((19900520474 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1444
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1445 438822512 438799701105338661 438801535175531695 19899605556 19899605618 439224153
      439201323736009511 439203158686479510 19900520410 19900520474 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1445)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 438822512 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1446 : (∀ t : ℝ, 1000000 ≤ t → t < 439627265 → RtT 2 1 1 10 t) ∧ InvT 439627265
  439604437636155118 439606273396693201 ∧
    ((19901437771 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((439627265 : ℕ) : ℝ) ∧ Real.log
      ((439627265 : ℕ) : ℝ) ≤ ((19901437832 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1445
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1446 439224153 439201323736009511 439203158686479510 19900520410 19900520474 439627265
      439604437636155118 439606273396693201 19901437771 19901437832 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1446)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 439224153 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1447 : (∀ t : ℝ, 1000000 ≤ t → t < 440042139 → RtT 2 1 1 10 t) ∧ InvT 440042139
  440016267403748966 440018104015611358 ∧
    ((19902381020 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((440042139 : ℕ) : ℝ) ∧ Real.log
      ((440042139 : ℕ) : ℝ) ≤ ((19902381080 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1446
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1447 439627265 439604437636155118 439606273396693201 19901437771 19901437832 440042139
      440016267403748966 440018104015611358 19902381020 19902381080 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1447)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 439627265 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1448 : (∀ t : ℝ, 1000000 ≤ t → t < 440446802 → RtT 2 1 1 10 t) ∧ InvT 440446802
  440421687905948949 440423525267766262 ∧
    ((19903300200 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((440446802 : ℕ) : ℝ) ∧ Real.log
      ((440446802 : ℕ) : ℝ) ≤ ((19903300258 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1447
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1448 440042139 440016267403748966 440018104015611358 19902381020 19902381080 440446802
      440421687905948949 440423525267766262 19903300200 19903300258 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1448)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 440042139 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1449 : (∀ t : ℝ, 1000000 ≤ t → t < 440859047 → RtT 2 1 1 10 t) ∧ InvT 440859047
  440836163543201451 440838001756388683 ∧
    ((19904235730 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((440859047 : ℕ) : ℝ) ∧ Real.log
      ((440859047 : ℕ) : ℝ) ≤ ((19904235792 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1448
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1449 440446802 440421687905948949 440423525267766262 19903300200 19903300258 440859047
      440836163543201451 440838001756388683 19904235730 19904235792 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1449)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 440446802 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1450 : (∀ t : ℝ, 1000000 ≤ t → t < 441266714 → RtT 2 1 1 10 t) ∧ InvT 441266714
  441244547781553371 441246386898538049 ∧
    ((19905160013 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((441266714 : ℕ) : ℝ) ∧ Real.log
      ((441266714 : ℕ) : ℝ) ≤ ((19905160074 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1449
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1450 440859047 440836163543201451 440838001756388683 19904235730 19904235792 441266714
      441244547781553371 441246386898538049 19905160013 19905160074 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1450)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 440859047 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1451 : (∀ t : ℝ, 1000000 ≤ t → t < 441667750 → RtT 2 1 1 10 t) ∧ InvT 441667750
  441645884316277335 441647724349934901 ∧
    ((19906068428 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((441667750 : ℕ) : ℝ) ∧ Real.log
      ((441667750 : ℕ) : ℝ) ≤ ((19906068490 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1450
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1451 441266714 441244547781553371 441246386898538049 19905160013 19905160074 441667750
      441645884316277335 441647724349934901 19906068428 19906068490 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1451)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 441266714 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1452 : (∀ t : ℝ, 1000000 ≤ t → t < 442081545 → RtT 2 1 1 10 t) ∧ InvT 442081545
  442059840309511871 442061681271350996 ∧
    ((19907004882 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((442081545 : ℕ) : ℝ) ∧ Real.log
      ((442081545 : ℕ) : ℝ) ≤ ((19907004947 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1451
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1452 441667750 441645884316277335 441647724349934901 19906068428 19906068490 442081545
      442059840309511871 442061681271350996 19907004882 19907004947 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1452)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 441667750 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1453 : (∀ t : ℝ, 1000000 ≤ t → t < 442492473 → RtT 2 1 1 10 t) ∧ InvT 442492473
  442470610503901912 442472452425350806 ∧
    ((19907933982 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((442492473 : ℕ) : ℝ) ∧ Real.log
      ((442492473 : ℕ) : ℝ) ≤ ((19907934045 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1452
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1453 442081545 442059840309511871 442061681271350996 19907004882 19907004947 442492473
      442470610503901912 442472452425350806 19907933982 19907934045 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1453)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 442081545 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1454 : (∀ t : ℝ, 1000000 ≤ t → t < 442909650 → RtT 2 1 1 10 t) ∧ InvT 442909650
  442890438444368436 442892281313682454 ∧
    ((19908876323 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((442909650 : ℕ) : ℝ) ∧ Real.log
      ((442909650 : ℕ) : ℝ) ≤ ((19908876390 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1453
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1454 442492473 442470610503901912 442472452425350806 19907933982 19907934045 442909650
      442890438444368436 442892281313682454 19908876323 19908876390 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1454)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 442492473 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1455 : (∀ t : ℝ, 1000000 ≤ t → t < 443317836 → RtT 2 1 1 10 t) ∧ InvT 443317836
  443299236403927906 443301080133686054 ∧
    ((19909797505 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((443317836 : ℕ) : ℝ) ∧ Real.log
      ((443317836 : ℕ) : ℝ) ≤ ((19909797563 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1454
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1455 442909650 442890438444368436 442892281313682454 19908876323 19908876390 443317836
      443299236403927906 443301080133686054 19909797505 19909797563 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1455)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 442909650 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1456 : (∀ t : ℝ, 1000000 ≤ t → t < 443728500 → RtT 2 1 1 10 t) ∧ InvT 443728500
  443709805423411846 443711649985071010 ∧
    ((19910723414 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((443728500 : ℕ) : ℝ) ∧ Real.log
      ((443728500 : ℕ) : ℝ) ≤ ((19910723479 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1455
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1456 443317836 443299236403927906 443301080133686054 19909797505 19909797563 443728500
      443709805423411846 443711649985071010 19910723414 19910723479 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1456)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 443317836 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1457 : (∀ t : ℝ, 1000000 ≤ t → t < 444135102 → RtT 2 1 1 10 t) ∧ InvT 444135102
  444115296182056626 444117141632975952 ∧
    ((19911639324 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((444135102 : ℕ) : ℝ) ∧ Real.log
      ((444135102 : ℕ) : ℝ) ≤ ((19911639389 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1456
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1457 443728500 443709805423411846 443711649985071010 19910723414 19910723479 444135102
      444115296182056626 444117141632975952 19911639324 19911639389 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1457)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 443728500 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1458 : (∀ t : ℝ, 1000000 ≤ t → t < 444536568 → RtT 2 1 1 10 t) ∧ InvT 444536568
  444518057626313066 444519903992671511 ∧
    ((19912542846 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((444536568 : ℕ) : ℝ) ∧ Real.log
      ((444536568 : ℕ) : ℝ) ≤ ((19912542909 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1457
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1458 444135102 444115296182056626 444117141632975952 19911639324 19911639389 444536568
      444518057626313066 444519903992671511 19912542846 19912542909 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1458)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 444135102 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1459 : (∀ t : ℝ, 1000000 ≤ t → t < 444939658 → RtT 2 1 1 10 t) ∧ InvT 444939658
  444920040836419888 444921888075007204 ∧
    ((19913449200 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((444939658 : ℕ) : ℝ) ∧ Real.log
      ((444939658 : ℕ) : ℝ) ≤ ((19913449263 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1458
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1459 444536568 444518057626313066 444519903992671511 19912542846 19912542909 444939658
      444920040836419888 444921888075007204 19913449200 19913449263 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1459)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 444536568 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1460 : (∀ t : ℝ, 1000000 ≤ t → t < 445350538 → RtT 2 1 1 10 t) ∧ InvT 445350538
  445329848737373770 445331696927001619 ∧
    ((19914372223 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((445350538 : ℕ) : ℝ) ∧ Real.log
      ((445350538 : ℕ) : ℝ) ≤ ((19914372287 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1459
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1460 444939658 444920040836419888 444921888075007204 19913449200 19913449263 445350538
      445329848737373770 445331696927001619 19914372223 19914372287 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1460)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 444939658 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1461 : (∀ t : ℝ, 1000000 ≤ t → t < 445760460 → RtT 2 1 1 10 t) ∧ InvT 445760460
  445739854878959171 445741704016497462 ∧
    ((19915292250 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((445760460 : ℕ) : ℝ) ∧ Real.log
      ((445760460 : ℕ) : ℝ) ≤ ((19915292312 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1460
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1461 445350538 445329848737373770 445331696927001619 19914372223 19914372287 445760460
      445739854878959171 445741704016497462 19915292250 19915292312 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1461)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 445350538 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1462 : (∀ t : ℝ, 1000000 ≤ t → t < 446166691 → RtT 2 1 1 10 t) ∧ InvT 446166691
  446145100079451305 446146950145112766 ∧
    ((19916203154 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((446166691 : ℕ) : ℝ) ∧ Real.log
      ((446166691 : ℕ) : ℝ) ≤ ((19916203218 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1461
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1462 445760460 445739854878959171 445741704016497462 19915292250 19915292312 446166691
      446145100079451305 446146950145112766 19916203154 19916203218 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1462)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 445760460 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1463 : (∀ t : ℝ, 1000000 ≤ t → t < 446578212 → RtT 2 1 1 10 t) ∧ InvT 446578212
  446558250892441318 446560101915166400 ∧
    ((19917125076 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((446578212 : ℕ) : ℝ) ∧ Real.log
      ((446578212 : ℕ) : ℝ) ≤ ((19917125140 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1462
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1463 446166691 446145100079451305 446146950145112766 19916203154 19916203218 446578212
      446558250892441318 446560101915166400 19917125076 19917125140 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1463)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 446166691 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1464 : (∀ t : ℝ, 1000000 ≤ t → t < 446994204 → RtT 2 1 1 10 t) ∧ InvT 446994204
  446973153741120693 446975005734674596 ∧
    ((19918056154 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((446994204 : ℕ) : ℝ) ∧ Real.log
      ((446994204 : ℕ) : ℝ) ≤ ((19918056221 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1463
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1464 446578212 446558250892441318 446560101915166400 19917125076 19917125140 446994204
      446973153741120693 446975005734674596 19918056154 19918056221 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1464)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 446578212 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1465 : (∀ t : ℝ, 1000000 ≤ t → t < 447402990 → RtT 2 1 1 10 t) ∧ InvT 447402990
  447381801522346835 447383654455240419 ∧
    ((19918970258 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((447402990 : ℕ) : ℝ) ∧ Real.log
      ((447402990 : ℕ) : ℝ) ≤ ((19918970322 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1464
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1465 446994204 446973153741120693 446975005734674596 19918056154 19918056221 447402990
      447381801522346835 447383654455240419 19918970258 19918970322 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1465)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 446994204 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1466 : (∀ t : ℝ, 1000000 ≤ t → t < 447805020 → RtT 2 1 1 10 t) ∧ InvT 447805020
  447785786800592409 447787640645678873 ∧
    ((19919868441 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((447805020 : ℕ) : ℝ) ∧ Real.log
      ((447805020 : ℕ) : ℝ) ≤ ((19919868505 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1465
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1466 447402990 447381801522346835 447383654455240419 19918970258 19918970322 447805020
      447785786800592409 447787640645678873 19919868441 19919868505 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1466)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 447402990 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1467 : (∀ t : ℝ, 1000000 ≤ t → t < 448223178 → RtT 2 1 1 10 t) ∧ InvT 448223178
  448204571554845945 448206426292818972 ∧
    ((19920801800 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((448223178 : ℕ) : ℝ) ∧ Real.log
      ((448223178 : ℕ) : ℝ) ≤ ((19920801863 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1466
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1467 447805020 447785786800592409 447787640645678873 19919868441 19919868505 448223178
      448204571554845945 448206426292818972 19920801800 19920801863 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1467)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 447805020 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1468 : (∀ t : ℝ, 1000000 ≤ t → t < 448625608 → RtT 2 1 1 10 t) ∧ InvT 448625608
  448606462434407465 448608318035321259 ∧
    ((19921699233 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((448625608 : ℕ) : ℝ) ∧ Real.log
      ((448625608 : ℕ) : ℝ) ≤ ((19921699294 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1467
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1468 448223178 448204571554845945 448206426292818972 19920801800 19920801863 448625608
      448606462434407465 448608318035321259 19921699233 19921699294 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1468)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 448223178 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1469 : (∀ t : ℝ, 1000000 ≤ t → t < 449035162 → RtT 2 1 1 10 t) ∧ InvT 449035162
  449015643159640043 449017499698819775 ∧
    ((19922611723 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((449035162 : ℕ) : ℝ) ∧ Real.log
      ((449035162 : ℕ) : ℝ) ≤ ((19922611786 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1468
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1469 448625608 448606462434407465 448608318035321259 19921699233 19921699294 449035162
      449015643159640043 449017499698819775 19922611723 19922611786 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1469)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 448625608 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1470 : (∀ t : ℝ, 1000000 ≤ t → t < 449443996 → RtT 2 1 1 10 t) ∧ InvT 449443996
  449423906196260662 449425763669011191 ∧
    ((19923521781 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((449443996 : ℕ) : ℝ) ∧ Real.log
      ((449443996 : ℕ) : ℝ) ≤ ((19923521845 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1469
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1470 449035162 449015643159640043 449017499698819775 19922611723 19922611786 449443996
      449423906196260662 449425763669011191 19923521781 19923521845 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1470)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 449035162 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1471 : (∀ t : ℝ, 1000000 ≤ t → t < 449849890 → RtT 2 1 1 10 t) ∧ InvT 449849890
  449830713418679239 449832571770825905 ∧
    ((19924424475 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((449849890 : ℕ) : ℝ) ∧ Real.log
      ((449849890 : ℕ) : ℝ) ≤ ((19924424538 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1470
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1471 449443996 449423906196260662 449425763669011191 19923521781 19923521845 449849890
      449830713418679239 449832571770825905 19924424475 19924424538 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1471)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 449443996 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1472 : (∀ t : ℝ, 1000000 ≤ t → t < 450256843 → RtT 2 1 1 10 t) ∧ InvT 450256843
  450235048481802341 450236907753110596 ∧
    ((19925328709 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((450256843 : ℕ) : ℝ) ∧ Real.log
      ((450256843 : ℕ) : ℝ) ≤ ((19925328773 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1471
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1472 449849890 449830713418679239 449832571770825905 19924424475 19924424538 450256843
      450235048481802341 450236907753110596 19925328709 19925328773 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1472)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 449849890 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1473 : (∀ t : ℝ, 1000000 ≤ t → t < 450670361 → RtT 2 1 1 10 t) ∧ InvT 450670361
  450649245368473917 450651105595003254 ∧
    ((19926246693 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((450670361 : ℕ) : ℝ) ∧ Real.log
      ((450670361 : ℕ) : ℝ) ≤ ((19926246756 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1472
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1473 450256843 450235048481802341 450236907753110596 19925328709 19925328773 450670361
      450649245368473917 450651105595003254 19926246693 19926246756 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1473)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 450256843 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1474 : (∀ t : ℝ, 1000000 ≤ t → t < 451070486 → RtT 2 1 1 10 t) ∧ InvT 451070486
  451049193502241213 451051054666939164 ∧
    ((19927134142 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((451070486 : ℕ) : ℝ) ∧ Real.log
      ((451070486 : ℕ) : ℝ) ≤ ((19927134205 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1473
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1474 450670361 450649245368473917 450651105595003254 19926246693 19926246756 451070486
      451049193502241213 451051054666939164 19927134142 19927134205 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1474)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 450670361 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1475 : (∀ t : ℝ, 1000000 ≤ t → t < 451487116 → RtT 2 1 1 10 t) ∧ InvT 451487116
  451466855497823726 451468717630941552 ∧
    ((19928057360 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((451487116 : ℕ) : ℝ) ∧ Real.log
      ((451487116 : ℕ) : ℝ) ≤ ((19928057427 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1474
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1475 451070486 451049193502241213 451051054666939164 19927134142 19927134205 451487116
      451466855497823726 451468717630941552 19928057360 19928057427 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1475)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 451070486 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1476 : (∀ t : ℝ, 1000000 ≤ t → t < 451902276 → RtT 2 1 1 10 t) ∧ InvT 451902276
  451881567436654930 451883430481991083 ∧
    ((19928976478 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((451902276 : ℕ) : ℝ) ∧ Real.log
      ((451902276 : ℕ) : ℝ) ≤ ((19928976541 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1475
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1476 451487116 451466855497823726 451468717630941552 19928057360 19928057427 451902276
      451881567436654930 451883430481991083 19928976478 19928976541 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1476)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 451487116 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1477 : (∀ t : ℝ, 1000000 ≤ t → t < 452312280 → RtT 2 1 1 10 t) ∧ InvT 452312280
  452291375813903968 452293239792322065 ∧
    ((19929883355 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((452312280 : ℕ) : ℝ) ∧ Real.log
      ((452312280 : ℕ) : ℝ) ≤ ((19929883417 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1476
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1477 451902276 451881567436654930 451883430481991083 19928976478 19928976541 452312280
      452291375813903968 452293239792322065 19929883355 19929883417 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1477)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 451902276 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1478 : (∀ t : ℝ, 1000000 ≤ t → t < 452731399 → RtT 2 1 1 10 t) ∧ InvT 452731399
  452709234964573305 452711099914888004 ∧
    ((19930809536 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((452731399 : ℕ) : ℝ) ∧ Real.log
      ((452731399 : ℕ) : ℝ) ≤ ((19930809603 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1477
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1478 452312280 452291375813903968 452293239792322065 19929883355 19929883417 452731399
      452709234964573305 452711099914888004 19930809536 19930809603 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1478)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 452312280 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1479 : (∀ t : ℝ, 1000000 ≤ t → t < 453149188 → RtT 2 1 1 10 t) ∧ InvT 453149188
  453128548559166215 453130414480513646 ∧
    ((19931731933 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((453149188 : ℕ) : ℝ) ∧ Real.log
      ((453149188 : ℕ) : ℝ) ≤ ((19931731997 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1478
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1479 452731399 452709234964573305 452711099914888004 19930809536 19930809603 453149188
      453128548559166215 453130414480513646 19931731933 19931731997 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1479)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 452731399 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1480 : (∀ t : ℝ, 1000000 ≤ t → t < 453565260 → RtT 2 1 1 10 t) ∧ InvT 453565260
  453542758929783840 453544625805624940 ∧
    ((19932649689 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((453565260 : ℕ) : ℝ) ∧ Real.log
      ((453565260 : ℕ) : ℝ) ≤ ((19932649751 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1479
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1480 453149188 453128548559166215 453130414480513646 19931731933 19931731997 453565260
      453542758929783840 453544625805624940 19932649689 19932649751 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1480)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 453149188 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1481 : (∀ t : ℝ, 1000000 ≤ t → t < 453977070 → RtT 2 1 1 10 t) ∧ InvT 453977070
  453957606195952563 453959474017089070 ∧
    ((19933557218 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((453977070 : ℕ) : ℝ) ∧ Real.log
      ((453977070 : ℕ) : ℝ) ≤ ((19933557280 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1480
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1481 453565260 453542758929783840 453544625805624940 19932649689 19932649751 453977070
      453957606195952563 453959474017089070 19933557218 19933557280 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1481)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 453565260 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1482 : (∀ t : ℝ, 1000000 ≤ t → t < 454390445 → RtT 2 1 1 10 t) ∧ InvT 454390445
  454367907524714594 454369776283585810 ∧
    ((19934467365 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((454390445 : ℕ) : ℝ) ∧ Real.log
      ((454390445 : ℕ) : ℝ) ≤ ((19934467430 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1481
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1482 453977070 453957606195952563 453959474017089070 19933557218 19933557280 454390445
      454367907524714594 454369776283585810 19934467365 19934467430 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1482)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 453977070 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1483 : (∀ t : ℝ, 1000000 ≤ t → t < 454808558 → RtT 2 1 1 10 t) ∧ InvT 454808558
  454786919260002258 454788788986469154 ∧
    ((19935387106 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((454808558 : ℕ) : ℝ) ∧ Real.log
      ((454808558 : ℕ) : ℝ) ≤ ((19935387170 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1482
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1483 454390445 454367907524714594 454369776283585810 19934467365 19934467430 454808558
      454786919260002258 454788788986469154 19935387106 19935387170 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1483)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 454390445 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1484 : (∀ t : ℝ, 1000000 ≤ t → t < 455224618 → RtT 2 1 1 10 t) ∧ InvT 455224618
  455202561195702840 455204431876650178 ∧
    ((19936301491 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((455224618 : ℕ) : ℝ) ∧ Real.log
      ((455224618 : ℕ) : ℝ) ≤ ((19936301554 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1483
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1484 454808558 454786919260002258 454788788986469154 19935387106 19935387170 455224618
      455202561195702840 455204431876650178 19936301491 19936301554 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1484)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 454808558 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1485 : (∀ t : ℝ, 1000000 ≤ t → t < 455632210 → RtT 2 1 1 10 t) ∧ InvT 455632210
  455612041584984760 455613913185967992 ∧
    ((19937196453 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((455632210 : ℕ) : ℝ) ∧ Real.log
      ((455632210 : ℕ) : ℝ) ≤ ((19937196514 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1484
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1485 455224618 455202561195702840 455204431876650178 19936301491 19936301554 455632210
      455612041584984760 455613913185967992 19937196453 19937196514 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1485)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 455224618 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1486 : (∀ t : ℝ, 1000000 ≤ t → t < 456049050 → RtT 2 1 1 10 t) ∧ InvT 456049050
  456030053958884755 456031926432883628 ∧
    ((19938110898 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((456049050 : ℕ) : ℝ) ∧ Real.log
      ((456049050 : ℕ) : ℝ) ≤ ((19938110959 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1485
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1486 455632210 455612041584984760 455613913185967992 19937196453 19937196514 456049050
      456030053958884755 456031926432883628 19938110898 19938110959 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1486)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 455632210 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1487 : (∀ t : ℝ, 1000000 ≤ t → t < 456464440 → RtT 2 1 1 10 t) ∧ InvT 456464440
  456446869270110199 456448742610302077 ∧
    ((19939021327 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((456464440 : ℕ) : ℝ) ∧ Real.log
      ((456464440 : ℕ) : ℝ) ≤ ((19939021392 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1486
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1487 456049050 456030053958884755 456031926432883628 19938110898 19938110959 456464440
      456446869270110199 456448742610302077 19939021327 19939021392 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1487)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 456049050 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1488 : (∀ t : ℝ, 1000000 ≤ t → t < 456873772 → RtT 2 1 1 10 t) ∧ InvT 456873772
  456858798383955053 456860672438870180 ∧
    ((19939917670 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((456873772 : ℕ) : ℝ) ∧ Real.log
      ((456873772 : ℕ) : ℝ) ≤ ((19939917728 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1487
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1488 456464440 456446869270110199 456448742610302077 19939021327 19939021392 456873772
      456858798383955053 456860672438870180 19939917670 19939917728 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1488)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 456464440 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1489 : (∀ t : ℝ, 1000000 ≤ t → t < 457276612 → RtT 2 1 1 10 t) ∧ InvT 457276612
  457258542380581407 457260417175800920 ∧
    ((19940799013 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((457276612 : ℕ) : ℝ) ∧ Real.log
      ((457276612 : ℕ) : ℝ) ≤ ((19940799075 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1488
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1489 456873772 456858798383955053 456860672438870180 19939917670 19939917728 457276612
      457258542380581407 457260417175800920 19940799013 19940799075 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1489)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 456873772 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1490 : (∀ t : ℝ, 1000000 ≤ t → t < 457682352 → RtT 2 1 1 10 t) ∧ InvT 457682352
  457662750948364079 457664626601711251 ∧
    ((19941685914 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((457682352 : ℕ) : ℝ) ∧ Real.log
      ((457682352 : ℕ) : ℝ) ≤ ((19941685976 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1489
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1490 457276612 457258542380581407 457260417175800920 19940799013 19940799075 457682352
      457662750948364079 457664626601711251 19941685914 19941685976 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1490)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 457276612 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1491 : (∀ t : ℝ, 1000000 ≤ t → t < 458089308 → RtT 2 1 1 10 t) ∧ InvT 458089308
  458068552902803794 458070429461979630 ∧
    ((19942574687 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((458089308 : ℕ) : ℝ) ∧ Real.log
      ((458089308 : ℕ) : ℝ) ≤ ((19942574750 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1490
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1491 457682352 457662750948364079 457664626601711251 19941685914 19941685976 458089308
      458068552902803794 458070429461979630 19942574687 19942574750 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1491)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 457682352 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1492 : (∀ t : ℝ, 1000000 ≤ t → t < 458503068 → RtT 2 1 1 10 t) ∧ InvT 458503068
  458481991288771658 458483868784963587 ∧
    ((19943477509 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((458503068 : ℕ) : ℝ) ∧ Real.log
      ((458503068 : ℕ) : ℝ) ≤ ((19943477571 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1491
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1492 458089308 458068552902803794 458070429461979630 19942574687 19942574750 458503068
      458481991288771658 458483868784963587 19943477509 19943477571 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1492)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 458089308 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1493 : (∀ t : ℝ, 1000000 ≤ t → t < 458903736 → RtT 2 1 1 10 t) ∧ InvT 458903736
  458883561562974991 458885439985534463 ∧
    ((19944350990 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((458903736 : ℕ) : ℝ) ∧ Real.log
      ((458903736 : ℕ) : ℝ) ≤ ((19944351050 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1492
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1493 458503068 458481991288771658 458483868784963587 19943477509 19943477571 458903736
      458883561562974991 458885439985534463 19944350990 19944351050 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1493)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 458503068 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1494 : (∀ t : ℝ, 1000000 ≤ t → t < 459322780 → RtT 2 1 1 10 t) ∧ InvT 459322780
  459302641421282716 459304520803532404 ∧
    ((19945263713 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((459322780 : ℕ) : ℝ) ∧ Real.log
      ((459322780 : ℕ) : ℝ) ≤ ((19945263776 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1493
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1494 458903736 458883561562974991 458885439985534463 19944350990 19944351050 459322780
      459302641421282716 459304520803532404 19945263713 19945263776 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1494)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 458903736 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1495 : (∀ t : ℝ, 1000000 ≤ t → t < 459732232 → RtT 2 1 1 10 t) ∧ InvT 459732232
  459711986757549472 459713867055060171 ∧
    ((19946154744 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((459732232 : ℕ) : ℝ) ∧ Real.log
      ((459732232 : ℕ) : ℝ) ≤ ((19946154806 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1494
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1495 459322780 459302641421282716 459304520803532404 19945263713 19945263776 459732232
      459711986757549472 459713867055060171 19946154744 19946154806 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1495)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 459322780 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1496 : (∀ t : ℝ, 1000000 ≤ t → t < 460133991 → RtT 2 1 1 10 t) ∧ InvT 460133991
  460112015198371247 460113896418694041 ∧
    ((19947028262 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((460133991 : ℕ) : ℝ) ∧ Real.log
      ((460133991 : ℕ) : ℝ) ≤ ((19947028322 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1495
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1496 459732232 459711986757549472 459713867055060171 19946154744 19946154806 460133991
      460112015198371247 460113896418694041 19947028262 19947028322 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1496)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 459732232 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1497 : (∀ t : ℝ, 1000000 ≤ t → t < 460543231 → RtT 2 1 1 10 t) ∧ InvT 460543231
  460520159982554064 460522042113362933 ∧
    ((19947917255 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((460543231 : ℕ) : ℝ) ∧ Real.log
      ((460543231 : ℕ) : ℝ) ≤ ((19947917317 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1496
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1497 460133991 460112015198371247 460113896418694041 19947028262 19947028322 460543231
      460520159982554064 460522042113362933 19947917255 19947917317 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1497)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 460133991 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1498 : (∀ t : ℝ, 1000000 ≤ t → t < 460949876 → RtT 2 1 1 10 t) ∧ InvT 460949876
  460926946441677133 460928829474237145 ∧
    ((19948799837 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((460949876 : ℕ) : ℝ) ∧ Real.log
      ((460949876 : ℕ) : ℝ) ≤ ((19948799897 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1497
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1498 460543231 460520159982554064 460522042113362933 19947917255 19947917317 460949876
      460926946441677133 460928829474237145 19948799837 19948799897 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1498)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 460543231 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1499 : (∀ t : ℝ, 1000000 ≤ t → t < 461361846 → RtT 2 1 1 10 t) ∧ InvT 461361846
  461339855478797303 461341739436753745 ∧
    ((19949693178 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((461361846 : ℕ) : ℝ) ∧ Real.log
      ((461361846 : ℕ) : ℝ) ≤ ((19949693240 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1498
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1499 460949876 460926946441677133 460928829474237145 19948799837 19948799897 461361846
      461339855478797303 461341739436753745 19949693178 19949693240 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1499)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 460949876 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1500 : (∀ t : ℝ, 1000000 ≤ t → t < 461779301 → RtT 2 1 1 10 t) ∧ InvT 461779301
  461755496369735945 461757381226726339 ∧
    ((19950597600 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((461779301 : ℕ) : ℝ) ∧ Real.log
      ((461779301 : ℕ) : ℝ) ≤ ((19950597662 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1499
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1500 461361846 461339855478797303 461341739436753745 19949693178 19949693240 461779301
      461755496369735945 461757381226726339 19950597600 19950597662 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1500)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 461361846 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1501 : (∀ t : ℝ, 1000000 ≤ t → t < 462187177 → RtT 2 1 1 10 t) ∧ InvT 462187177
  462164711653646882 462166597417506704 ∧
    ((19951480479 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((462187177 : ℕ) : ℝ) ∧ Real.log
      ((462187177 : ℕ) : ℝ) ≤ ((19951480542 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1500
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1501 461779301 461755496369735945 461757381226726339 19950597600 19950597662 462187177
      462164711653646882 462166597417506704 19951480479 19951480542 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1501)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 461779301 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1502 : (∀ t : ℝ, 1000000 ≤ t → t < 462589784 → RtT 2 1 1 10 t) ∧ InvT 462589784
  462568478175947222 462570364822352904 ∧
    ((19952351195 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((462589784 : ℕ) : ℝ) ∧ Real.log
      ((462589784 : ℕ) : ℝ) ≤ ((19952351253 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1501
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1502 462187177 462164711653646882 462166597417506704 19951480479 19951480542 462589784
      462568478175947222 462570364822352904 19952351195 19952351253 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1502)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 462187177 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1503 : (∀ t : ℝ, 1000000 ≤ t → t < 462994962 → RtT 2 1 1 10 t) ∧ InvT 462994962
  462975155453419978 462977042993191793 ∧
    ((19953226700 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((462994962 : ℕ) : ℝ) ∧ Real.log
      ((462994962 : ℕ) : ℝ) ≤ ((19953226761 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1502
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1503 462589784 462568478175947222 462570364822352904 19952351195 19952351253 462994962
      462975155453419978 462977042993191793 19953226700 19953226761 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1503)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 462589784 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1504 : (∀ t : ℝ, 1000000 ≤ t → t < 463408410 → RtT 2 1 1 10 t) ∧ InvT 463408410
  463389253588605062 463391142011701427 ∧
    ((19954119288 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((463408410 : ℕ) : ℝ) ∧ Real.log
      ((463408410 : ℕ) : ℝ) ≤ ((19954119349 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1503
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1504 462994962 462975155453419978 462977042993191793 19953226700 19953226761 463408410
      463389253588605062 463391142011701427 19954119288 19954119349 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1504)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 462994962 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1505 : (∀ t : ℝ, 1000000 ≤ t → t < 463823988 → RtT 2 1 1 10 t) ∧ InvT 463823988
  463804607479906038 463806496792285323 ∧
    ((19955015670 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((463823988 : ℕ) : ℝ) ∧ Real.log
      ((463823988 : ℕ) : ℝ) ≤ ((19955015733 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1504
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1505 463408410 463389253588605062 463391142011701427 19954119288 19954119349 463823988
      463804607479906038 463806496792285323 19955015670 19955015733 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1505)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 463408410 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1506 : (∀ t : ℝ, 1000000 ≤ t → t < 464225730 → RtT 2 1 1 10 t) ∧ InvT 464225730
  464205771414924604 464207661557652776 ∧
    ((19955881450 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((464225730 : ℕ) : ℝ) ∧ Real.log
      ((464225730 : ℕ) : ℝ) ≤ ((19955881508 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1505
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1506 463823988 463804607479906038 463806496792285323 19955015670 19955015733 464225730
      464205771414924604 464207661557652776 19955881450 19955881508 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1506)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 463823988 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1507 : (∀ t : ℝ, 1000000 ≤ t → t < 464641518 → RtT 2 1 1 10 t) ∧ InvT 464641518
  464620862583409931 464622753614083229 ∧
    ((19956776707 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((464641518 : ℕ) : ℝ) ∧ Real.log
      ((464641518 : ℕ) : ℝ) ≤ ((19956776767 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1506
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1507 464225730 464205771414924604 464207661557652776 19955881450 19955881508 464641518
      464620862583409931 464622753614083229 19956776707 19956776767 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1507)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 464225730 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1508 : (∀ t : ℝ, 1000000 ≤ t → t < 465049992 → RtT 2 1 1 10 t) ∧ InvT 465049992
  465030444083998022 465032336017182993 ∧
    ((19957655439 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((465049992 : ℕ) : ℝ) ∧ Real.log
      ((465049992 : ℕ) : ℝ) ≤ ((19957655499 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1507
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1508 464641518 464620862583409931 464622753614083229 19956776707 19956776767 465049992
      465030444083998022 465032336017182993 19957655439 19957655499 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1508)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 464641518 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1509 : (∀ t : ℝ, 1000000 ≤ t → t < 465465180 → RtT 2 1 1 10 t) ∧ InvT 465465180
  465445212901013498 465447105718211940 ∧
    ((19958547820 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((465465180 : ℕ) : ℝ) ∧ Real.log
      ((465465180 : ℕ) : ℝ) ≤ ((19958547880 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1508
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1509 465049992 465030444083998022 465032336017182993 19957655439 19957655499 465465180
      465445212901013498 465447105718211940 19958547820 19958547880 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1509)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 465049992 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1510 : (∀ t : ℝ, 1000000 ≤ t → t < 465873640 → RtT 2 1 1 10 t) ∧ InvT 465873640
  465854072307866501 465855966024321314 ∧
    ((19959424966 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((465873640 : ℕ) : ℝ) ∧ Real.log
      ((465873640 : ℕ) : ℝ) ≤ ((19959425025 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1509
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1510 465465180 465445212901013498 465447105718211940 19958547820 19958547880 465873640
      465854072307866501 465855966024321314 19959424966 19959425025 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1510)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 465465180 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1511 : (∀ t : ℝ, 1000000 ≤ t → t < 466279236 → RtT 2 1 1 10 t) ∧ InvT 466279236
  466259955627402677 466261850187356477 ∧
    ((19960295203 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((466279236 : ℕ) : ℝ) ∧ Real.log
      ((466279236 : ℕ) : ℝ) ≤ ((19960295262 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1510
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1511 465873640 465854072307866501 465855966024321314 19959424966 19959425025 466279236
      466259955627402677 466261850187356477 19960295203 19960295262 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1511)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 465873640 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1512 : (∀ t : ℝ, 1000000 ≤ t → t < 466694380 → RtT 2 1 1 10 t) ∧ InvT 466694380
  466675278303601514 466677173706256715 ∧
    ((19961185138 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((466694380 : ℕ) : ℝ) ∧ Real.log
      ((466694380 : ℕ) : ℝ) ≤ ((19961185199 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1511
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1512 466279236 466259955627402677 466261850187356477 19960295203 19960295262 466694380
      466675278303601514 466677173706256715 19961185138 19961185199 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1512)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 466279236 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1513 : (∀ t : ℝ, 1000000 ≤ t → t < 467096670 → RtT 2 1 1 10 t) ∧ InvT 467096670
  467079660326556907 467081556525501303 ∧
    ((19962046769 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((467096670 : ℕ) : ℝ) ∧ Real.log
      ((467096670 : ℕ) : ℝ) ≤ ((19962046828 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1512
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1513 466694380 466675278303601514 466677173706256715 19961185138 19961185199 467096670
      467079660326556907 467081556525501303 19962046769 19962046828 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1513)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 466694380 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1514 : (∀ t : ℝ, 1000000 ≤ t → t < 467514762 → RtT 2 1 1 10 t) ∧ InvT 467514762
  467496097532910128 467497994581198575 ∧
    ((19962941453 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((467514762 : ℕ) : ℝ) ∧ Real.log
      ((467514762 : ℕ) : ℝ) ≤ ((19962941513 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1513
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1514 467096670 467079660326556907 467081556525501303 19962046769 19962046828 467514762
      467496097532910128 467497994581198575 19962941453 19962941513 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1514)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 467096670 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1515 : (∀ t : ℝ, 1000000 ≤ t → t < 467928556 → RtT 2 1 1 10 t) ∧ InvT 467928556
  467912892672287611 467914790492159443 ∧
    ((19963826157 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((467928556 : ℕ) : ℝ) ∧ Real.log
      ((467928556 : ℕ) : ℝ) ≤ ((19963826213 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1514
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1515 467514762 467496097532910128 467497994581198575 19962941453 19962941513 467928556
      467912892672287611 467914790492159443 19963826157 19963826213 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1515)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 467514762 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1516 : (∀ t : ℝ, 1000000 ≤ t → t < 468337026 → RtT 2 1 1 10 t) ∧ InvT 468337026
  468318965396233815 468320863957551926 ∧
    ((19964698708 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((468337026 : ℕ) : ℝ) ∧ Real.log
      ((468337026 : ℕ) : ℝ) ≤ ((19964698764 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1515
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1516 467928556 467912892672287611 467914790492159443 19963826157 19963826213 468337026
      468318965396233815 468320863957551926 19964698708 19964698764 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1516)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 467928556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1517 : (∀ t : ℝ, 1000000 ≤ t → t < 468749286 → RtT 2 1 1 10 t) ∧ InvT 468749286
  468733081916078246 468734981238785132 ∧
    ((19965578584 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((468749286 : ℕ) : ℝ) ∧ Real.log
      ((468749286 : ℕ) : ℝ) ≤ ((19965578642 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1516
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1517 468337026 468318965396233815 468320863957551926 19964698708 19964698764 468749286
      468733081916078246 468734981238785132 19965578584 19965578642 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1517)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 468337026 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1518 : (∀ t : ℝ, 1000000 ≤ t → t < 469154448 → RtT 2 1 1 10 t) ∧ InvT 469154448
  469137233534896810 469139133587314175 ∧
    ((19966442555 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((469154448 : ℕ) : ℝ) ∧ Real.log
      ((469154448 : ℕ) : ℝ) ≤ ((19966442615 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1517
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1518 468749286 468733081916078246 468734981238785132 19965578584 19965578642 469154448
      469137233534896810 469139133587314175 19966442555 19966442615 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1518)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 468749286 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1519 : (∀ t : ℝ, 1000000 ≤ t → t < 469571548 → RtT 2 1 1 10 t) ∧ InvT 469571548
  469554121789304969 469556022649512091 ∧
    ((19967331207 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((469571548 : ℕ) : ℝ) ∧ Real.log
      ((469571548 : ℕ) : ℝ) ≤ ((19967331268 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1518
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1519 469154448 469137233534896810 469139133587314175 19966442555 19966442615 469571548
      469554121789304969 469556022649512091 19967331207 19967331268 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1519)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 469154448 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1520 : (∀ t : ℝ, 1000000 ≤ t → t < 469981408 → RtT 2 1 1 10 t) ∧ InvT 469981408
  469961543718644784 469963445428500541 ∧
    ((19968203662 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((469981408 : ℕ) : ℝ) ∧ Real.log
      ((469981408 : ℕ) : ℝ) ≤ ((19968203723 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1519
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1520 469571548 469554121789304969 469556022649512091 19967331207 19967331268 469981408
      469961543718644784 469963445428500541 19968203662 19968203723 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1520)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 469571548 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1521 : (∀ t : ℝ, 1000000 ≤ t → t < 470392060 → RtT 2 1 1 10 t) ∧ InvT 470392060
  470373336575032752 470375239104891034 ∧
    ((19969077046 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((470392060 : ℕ) : ℝ) ∧ Real.log
      ((470392060 : ℕ) : ℝ) ≤ ((19969077107 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1520
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1521 469981408 469961543718644784 469963445428500541 19968203662 19968203723 470392060
      470373336575032752 470375239104891034 19969077046 19969077107 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1521)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 469981408 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1522 : (∀ t : ℝ, 1000000 ≤ t → t < 470794810 → RtT 2 1 1 10 t) ∧ InvT 470794810
  470777219417757713 470779122735415443 ∧
    ((19969932879 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((470794810 : ℕ) : ℝ) ∧ Real.log
      ((470794810 : ℕ) : ℝ) ≤ ((19969932938 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1521
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1522 470392060 470373336575032752 470375239104891034 19969077046 19969077107 470794810
      470777219417757713 470779122735415443 19969932879 19969932938 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1522)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 470392060 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1523 : (∀ t : ℝ, 1000000 ≤ t → t < 471199360 → RtT 2 1 1 10 t) ∧ InvT 471199360
  471181558969080540 471183463077995975 ∧
    ((19970791804 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((471199360 : ℕ) : ℝ) ∧ Real.log
      ((471199360 : ℕ) : ℝ) ≤ ((19970791860 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1522
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1523 470794810 470777219417757713 470779122735415443 19969932879 19969932938 471199360
      471181558969080540 471183463077995975 19970791804 19970791860 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1523)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 470794810 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1524 : (∀ t : ℝ, 1000000 ≤ t → t < 471613408 → RtT 2 1 1 10 t) ∧ InvT 471613408
  471596880319959987 471598785224019909 ∧
    ((19971670131 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((471613408 : ℕ) : ℝ) ∧ Real.log
      ((471613408 : ℕ) : ℝ) ≤ ((19971670186 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1523
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1524 471199360 471181558969080540 471183463077995975 19970791804 19970791860 471613408
      471596880319959987 471598785224019909 19971670131 19971670186 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1524)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 471199360 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1525 : (∀ t : ℝ, 1000000 ≤ t → t < 472023198 → RtT 2 1 1 10 t) ∧ InvT 472023198
  472006987178280581 472008892859600400 ∧
    ((19972538662 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((472023198 : ℕ) : ℝ) ∧ Real.log
      ((472023198 : ℕ) : ℝ) ≤ ((19972538719 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1524
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1525 471613408 471596880319959987 471598785224019909 19971670131 19971670186 472023198
      472006987178280581 472008892859600400 19972538662 19972538719 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1525)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 471613408 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1526 : (∀ t : ℝ, 1000000 ≤ t → t < 472441530 → RtT 2 1 1 10 t) ∧ InvT 472441530
  472423363540725667 472425269993774141 ∧
    ((19973424521 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((472441530 : ℕ) : ℝ) ∧ Real.log
      ((472441530 : ℕ) : ℝ) ≤ ((19973424580 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1525
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1526 472023198 472006987178280581 472008892859600400 19972538662 19972538719 472441530
      472423363540725667 472425269993774141 19973424521 19973424580 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1526)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 472023198 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1527 : (∀ t : ℝ, 1000000 ≤ t → t < 472843308 → RtT 2 1 1 10 t) ∧ InvT 472843308
  472823339464412773 472825246729001888 ∧
    ((19974274589 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((472843308 : ℕ) : ℝ) ∧ Real.log
      ((472843308 : ℕ) : ℝ) ≤ ((19974274648 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1526
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1527 472441530 472423363540725667 472425269993774141 19973424521 19973424580 472843308
      472823339464412773 472825246729001888 19974274589 19974274648 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1527)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 472441530 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1528 : (∀ t : ℝ, 1000000 ≤ t → t < 473247916 → RtT 2 1 1 10 t) ∧ InvT 473247916
  473227846726290590 473229754857898835 ∧
    ((19975129916 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((473247916 : ℕ) : ℝ) ∧ Real.log
      ((473247916 : ℕ) : ℝ) ≤ ((19975129974 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1527
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1528 472843308 472823339464412773 472825246729001888 19974274589 19974274648 473247916
      473227846726290590 473229754857898835 19975129916 19975129974 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1528)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 472843308 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1529 : (∀ t : ℝ, 1000000 ≤ t → t < 473661676 → RtT 2 1 1 10 t) ∧ InvT 473661676
  473640960975613837 473642870011864049 ∧
    ((19976003831 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((473661676 : ℕ) : ℝ) ∧ Real.log
      ((473661676 : ℕ) : ℝ) ≤ ((19976003890 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1528
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1529 473247916 473227846726290590 473229754857898835 19975129916 19975129974 473661676
      473640960975613837 473642870011864049 19976003831 19976003890 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1529)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 473247916 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1530 : (∀ t : ℝ, 1000000 ≤ t → t < 474066616 → RtT 2 1 1 10 t) ∧ InvT 474066616
  474045063762145020 474046973708927025 ∧
    ((19976858380 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((474066616 : ℕ) : ℝ) ∧ Real.log
      ((474066616 : ℕ) : ℝ) ≤ ((19976858439 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1529
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1530 473661676 473640960975613837 473642870011864049 19976003831 19976003890 474066616
      474045063762145020 474046973708927025 19976858380 19976858439 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1530)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 473661676 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1531 : (∀ t : ℝ, 1000000 ≤ t → t < 474474088 → RtT 2 1 1 10 t) ∧ InvT 474474088
  474451581110584548 474453491978307031 ∧
    ((19977717537 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((474474088 : ℕ) : ℝ) ∧ Real.log
      ((474474088 : ℕ) : ℝ) ≤ ((19977717596 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1530
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1531 474066616 474045063762145020 474046973708927025 19976858380 19976858439 474474088
      474451581110584548 474453491978307031 19977717537 19977717596 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1531)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 474066616 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1532 : (∀ t : ℝ, 1000000 ≤ t → t < 474892848 → RtT 2 1 1 10 t) ∧ InvT 474892848
  474868584790012525 474870496536200369 ∧
    ((19978599722 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((474892848 : ℕ) : ℝ) ∧ Real.log
      ((474892848 : ℕ) : ℝ) ≤ ((19978599785 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1531
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1532 474474088 474451581110584548 474453491978307031 19977717537 19977717596 474892848
      474868584790012525 474870496536200369 19978599722 19978599785 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1532)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 474474088 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1533 : (∀ t : ℝ, 1000000 ≤ t → t < 475295882 → RtT 2 1 1 10 t) ∧ InvT 475295882
  475270542349969858 475272454910001325 ∧
    ((19979448048 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((475295882 : ℕ) : ℝ) ∧ Real.log
      ((475295882 : ℕ) : ℝ) ≤ ((19979448108 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1532
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1533 474892848 474868584790012525 474870496536200369 19978599722 19978599785 475295882
      475270542349969858 475272454910001325 19979448048 19979448108 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1533)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 474892848 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1534 : (∀ t : ℝ, 1000000 ≤ t → t < 475699174 → RtT 2 1 1 10 t) ∧ InvT 475699174
  475674535036957463 475676448344164261 ∧
    ((19980296199 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((475699174 : ℕ) : ℝ) ∧ Real.log
      ((475699174 : ℕ) : ℝ) ≤ ((19980296254 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1533
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1534 475295882 475270542349969858 475272454910001325 19979448048 19979448108 475699174
      475674535036957463 475676448344164261 19980296199 19980296254 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1534)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 475295882 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1535 : (∀ t : ℝ, 1000000 ≤ t → t < 476111034 → RtT 2 1 1 10 t) ∧ InvT 476111034
  476086357387236255 476088271546010623 ∧
    ((19981161620 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((476111034 : ℕ) : ℝ) ∧ Real.log
      ((476111034 : ℕ) : ℝ) ≤ ((19981161681 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1534
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1535 475699174 475674535036957463 475676448344164261 19980296199 19980296254 476111034
      476086357387236255 476088271546010623 19981161620 19981161681 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1535)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 475699174 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1536 : (∀ t : ℝ, 1000000 ≤ t → t < 476514259 → RtT 2 1 1 10 t) ∧ InvT 476514259
  476490404615062889 476492319590297569 ∧
    ((19982008177 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((476514259 : ℕ) : ℝ) ∧ Real.log
      ((476514259 : ℕ) : ℝ) ≤ ((19982008235 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1535
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1536 476111034 476086357387236255 476088271546010623 19981161620 19981161681 476514259
      476490404615062889 476492319590297569 19982008177 19982008235 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1536)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 476111034 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1537 : (∀ t : ℝ, 1000000 ≤ t → t < 476917742 → RtT 2 1 1 10 t) ∧ InvT 476917742
  476895328189883198 476897244023709216 ∧
    ((19982854556 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((476917742 : ℕ) : ℝ) ∧ Real.log
      ((476917742 : ℕ) : ℝ) ≤ ((19982854615 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1536
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1537 476514259 476490404615062889 476492319590297569 19982008177 19982008235 476917742
      476895328189883198 476897244023709216 19982854556 19982854615 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1537)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 476514259 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1538 : (∀ t : ℝ, 1000000 ≤ t → t < 477324259 → RtT 2 1 1 10 t) ∧ InvT 477324259
  477300488785610577 477302405483853429 ∧
    ((19983706576 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((477324259 : ℕ) : ℝ) ∧ Real.log
      ((477324259 : ℕ) : ℝ) ≤ ((19983706634 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1537
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1538 476917742 476895328189883198 476897244023709216 19982854556 19982854615 477324259
      477300488785610577 477302405483853429 19983706576 19983706634 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1538)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 476917742 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1539 : (∀ t : ℝ, 1000000 ≤ t → t < 477743500 → RtT 2 1 1 10 t) ∧ InvT 477743500
  477723073076895896 477724990704805580 ∧
    ((19984584506 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((477743500 : ℕ) : ℝ) ∧ Real.log
      ((477743500 : ℕ) : ℝ) ≤ ((19984584566 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1538
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1539 477324259 477300488785610577 477302405483853429 19983706576 19983706634 477743500
      477723073076895896 477724990704805580 19984584506 19984584566 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1539)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 477324259 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1540 : (∀ t : ℝ, 1000000 ≤ t → t < 478150236 → RtT 2 1 1 10 t) ∧ InvT 478150236
  478131086623019192 478133005121757142 ∧
    ((19985435514 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((478150236 : ℕ) : ℝ) ∧ Real.log
      ((478150236 : ℕ) : ℝ) ≤ ((19985435574 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1539
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1540 477743500 477723073076895896 477724990704805580 19984584506 19984584566 478150236
      478131086623019192 478133005121757142 19985435514 19985435574 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1540)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 477743500 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1541 : (∀ t : ℝ, 1000000 ≤ t → t < 478566270 → RtT 2 1 1 10 t) ∧ InvT 478566270
  478546612411860397 478548531733949184 ∧
    ((19986305224 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((478566270 : ℕ) : ℝ) ∧ Real.log
      ((478566270 : ℕ) : ℝ) ≤ ((19986305284 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1540
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1541 478150236 478131086623019192 478133005121757142 19985435514 19985435574 478566270
      478546612411860397 478548531733949184 19986305224 19986305284 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1541)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 478150236 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1542 : (∀ t : ℝ, 1000000 ≤ t → t < 478978306 → RtT 2 1 1 10 t) ∧ InvT 478978306
  478959058261698913 478960978430440474 ∧
    ((19987165835 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((478978306 : ℕ) : ℝ) ∧ Real.log
      ((478978306 : ℕ) : ℝ) ≤ ((19987165893 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1541
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1542 478566270 478546612411860397 478548531733949184 19986305224 19986305284 478978306
      478959058261698913 478960978430440474 19987165835 19987165893 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1542)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 478566270 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1543 : (∀ t : ℝ, 1000000 ≤ t → t < 479384130 → RtT 2 1 1 10 t) ∧ InvT 479384130
  479367744128089120 479369665087958083 ∧
    ((19988012747 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((479384130 : ℕ) : ℝ) ∧ Real.log
      ((479384130 : ℕ) : ℝ) ≤ ((19988012804 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1542
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1543 478978306 478959058261698913 478960978430440474 19987165835 19987165893 479384130
      479367744128089120 479369665087958083 19988012747 19988012804 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1543)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 478978306 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1544 : (∀ t : ℝ, 1000000 ≤ t → t < 479794546 → RtT 2 1 1 10 t) ∧ InvT 479794546
  479780305229701121 479782226898187728 ∧
    ((19988868513 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((479794546 : ℕ) : ℝ) ∧ Real.log
      ((479794546 : ℕ) : ℝ) ≤ ((19988868571 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1543
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1544 479384130 479367744128089120 479369665087958083 19988012747 19988012804 479794546
      479780305229701121 479782226898187728 19988868513 19988868571 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1544)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 479384130 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1545 : (∀ t : ℝ, 1000000 ≤ t → t < 480208726 → RtT 2 1 1 10 t) ∧ InvT 480208726
  480193903529410343 480195825860237143 ∧
    ((19989731385 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((480208726 : ℕ) : ℝ) ∧ Real.log
      ((480208726 : ℕ) : ℝ) ≤ ((19989731444 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1544
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1545 479794546 479780305229701121 479782226898187728 19988868513 19988868571 480208726
      480193903529410343 480195825860237143 19989731385 19989731444 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1545)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 479794546 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1546 : (∀ t : ℝ, 1000000 ≤ t → t < 480615132 → RtT 2 1 1 10 t) ∧ InvT 480615132
  480598923712036788 480600846703550669 ∧
    ((19990577336 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((480615132 : ℕ) : ℝ) ∧ Real.log
      ((480615132 : ℕ) : ℝ) ≤ ((19990577393 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1545
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1546 480208726 480193903529410343 480195825860237143 19989731385 19989731444 480615132
      480598923712036788 480600846703550669 19990577336 19990577393 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1546)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 480208726 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1547 : (∀ t : ℝ, 1000000 ≤ t → t < 481019602 → RtT 2 1 1 10 t) ∧ InvT 481019602
  481003501194060645 481005424896043445 ∧
    ((19991418552 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((481019602 : ℕ) : ℝ) ∧ Real.log
      ((481019602 : ℕ) : ℝ) ≤ ((19991418607 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1546
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1547 480615132 480598923712036788 480600846703550669 19990577336 19990577393 481019602
      481003501194060645 481005424896043445 19991418552 19991418607 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1547)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 480615132 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1548 : (∀ t : ℝ, 1000000 ≤ t → t < 481424472 → RtT 2 1 1 10 t) ∧ InvT 481424472
  481407236031428483 481409160442339484 ∧
    ((19992259890 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((481424472 : ℕ) : ℝ) ∧ Real.log
      ((481424472 : ℕ) : ℝ) ≤ ((19992259946 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1547
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1548 481019602 481003501194060645 481005424896043445 19991418552 19991418607 481424472
      481407236031428483 481409160442339484 19992259890 19992259946 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1548)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 481019602 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1549 : (∀ t : ℝ, 1000000 ≤ t → t < 481828198 → RtT 2 1 1 10 t) ∧ InvT 481828198
  481811807508774085 481813732599880180 ∧
    ((19993098144 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((481828198 : ℕ) : ℝ) ∧ Real.log
      ((481828198 : ℕ) : ℝ) ≤ ((19993098204 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1548
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1549 481424472 481407236031428483 481409160442339484 19992259890 19992259946 481828198
      481811807508774085 481813732599880180 19993098144 19993098204 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1549)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 481424472 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1550 : (∀ t : ℝ, 1000000 ≤ t → t < 482234842 → RtT 2 1 1 10 t) ∧ InvT 482234842
  482217655625500972 482219581462148746 ∧
    ((19993941749 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((482234842 : ℕ) : ℝ) ∧ Real.log
      ((482234842 : ℕ) : ℝ) ≤ ((19993941805 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1549
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1550 481828198 481811807508774085 481813732599880180 19993098144 19993098204 482234842
      482217655625500972 482219581462148746 19993941749 19993941805 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1550)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 481828198 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1551 : (∀ t : ℝ, 1000000 ≤ t → t < 482642946 → RtT 2 1 1 10 t) ∧ InvT 482642946
  482625640273738566 482627566861786088 ∧
    ((19994787667 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((482642946 : ℕ) : ℝ) ∧ Real.log
      ((482642946 : ℕ) : ℝ) ≤ ((19994787724 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1550
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1551 482234842 482217655625500972 482219581462148746 19993941749 19993941805 482642946
      482625640273738566 482627566861786088 19994787667 19994787724 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1551)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 482234842 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1552 : (∀ t : ℝ, 1000000 ≤ t → t < 483044226 → RtT 2 1 1 10 t) ∧ InvT 483044226
  483026503749496139 483028431095766658 ∧
    ((19995618743 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((483044226 : ℕ) : ℝ) ∧ Real.log
      ((483044226 : ℕ) : ℝ) ≤ ((19995618801 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1551
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1552 482642946 482625640273738566 482627566861786088 19994787667 19994787724 483044226
      483026503749496139 483028431095766658 19995618743 19995618801 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1552)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 482642946 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1553 : (∀ t : ℝ, 1000000 ≤ t → t < 483445008 → RtT 2 1 1 10 t) ∧ InvT 483445008
  483428243693936144 483430171765541183 ∧
    ((19996448101 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((483445008 : ℕ) : ℝ) ∧ Real.log
      ((483445008 : ℕ) : ℝ) ≤ ((19996448156 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1552
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1553 483044226 483026503749496139 483028431095766658 19995618743 19995618801 483445008
      483428243693936144 483430171765541183 19996448101 19996448156 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1553)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 483044226 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1554 : (∀ t : ℝ, 1000000 ≤ t → t < 483853458 → RtT 2 1 1 10 t) ∧ InvT 483853458
  483835319596916655 483837248385667190 ∧
    ((19997292620 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((483853458 : ℕ) : ℝ) ∧ Real.log
      ((483853458 : ℕ) : ℝ) ≤ ((19997292673 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1553
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1554 483445008 483428243693936144 483430171765541183 19996448101 19996448156 483853458
      483835319596916655 483837248385667190 19997292620 19997292673 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1554)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 483445008 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1555 : (∀ t : ℝ, 1000000 ≤ t → t < 484263876 → RtT 2 1 1 10 t) ∧ InvT 484263876
  484247412177920665 484249341728376911 ∧
    ((19998140486 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((484263876 : ℕ) : ℝ) ∧ Real.log
      ((484263876 : ℕ) : ℝ) ≤ ((19998140543 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1554
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1555 483853458 483835319596916655 483837248385667190 19997292620 19997292673 484263876
      484247412177920665 484249341728376911 19998140486 19998140543 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1555)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 483853458 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1556 : (∀ t : ℝ, 1000000 ≤ t → t < 484674690 → RtT 2 1 1 10 t) ∧ InvT 484674690
  484658242328976397 484660172577058924 ∧
    ((19998988454 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((484674690 : ℕ) : ℝ) ∧ Real.log
      ((484674690 : ℕ) : ℝ) ≤ ((19998988508 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1555
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1556 484263876 484247412177920665 484249341728376911 19998140486 19998140543 484674690
      484658242328976397 484660172577058924 19998988454 19998988508 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1556)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 484263876 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1557 : (∀ t : ℝ, 1000000 ≤ t → t < 485090296 → RtT 2 1 1 10 t) ∧ InvT 485090296
  485071289891303981 485073220879187400 ∧
    ((19999845584 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((485090296 : ℕ) : ℝ) ∧ Real.log
      ((485090296 : ℕ) : ℝ) ≤ ((19999845638 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1556
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1557 484674690 484658242328976397 484660172577058924 19998988454 19998988508 485090296
      485071289891303981 485073220879187400 19999845584 19999845638 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1557)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 484674690 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1558 : (∀ t : ℝ, 1000000 ≤ t → t < 485490490 → RtT 2 1 1 10 t) ∧ InvT 485490490
  485473194692151078 485475126435904326 ∧
    ((20000670231 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((485490490 : ℕ) : ℝ) ∧ Real.log
      ((485490490 : ℕ) : ℝ) ≤ ((20000670284 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1557
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1558 485090296 485071289891303981 485073220879187400 19999845584 19999845638 485490490
      485473194692151078 485475126435904326 20000670231 20000670284 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1558)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 485090296 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1559 : (∀ t : ℝ, 1000000 ≤ t → t < 485894446 → RtT 2 1 1 10 t) ∧ InvT 485894446
  485877896320088219 485879828796347154 ∧
    ((20001501941 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((485894446 : ℕ) : ℝ) ∧ Real.log
      ((485894446 : ℕ) : ℝ) ≤ ((20001502000 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1558
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1559 485490490 485473194692151078 485475126435904326 20000670231 20000670284 485894446
      485877896320088219 485879828796347154 20001501941 20001502000 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1559)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 485490490 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
