/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1560
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1565
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1570
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1575
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1580
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1585
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1590
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1595
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1600
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1605
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1610
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1615
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1620
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1621
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1622
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1623
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1624
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1625
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1626
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1627
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1628
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1629
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1630
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1631
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1632
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1633
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1634
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1635
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1636
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1637
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1638
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1639
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1640
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1641
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1646
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1647
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1648
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1649
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1650
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1651
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1652
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1653
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1654
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1655
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1656
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1657
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1658
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1659
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1660
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1661
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1662
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1663
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1664
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1669
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1673
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1674
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1676
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1677
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage12

/-! Sieve estimates for checkpoints 1560 through 1679. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg1560 : (∀ t : ℝ, 1000000 ≤ t → t < 486299170 → RtT 2 1 1 10 t) ∧ InvT 486299170
  486281894702345074 486283827880112176 ∧
    ((20002334543 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((486299170 : ℕ) : ℝ) ∧ Real.log
      ((486299170 : ℕ) : ℝ) ≤ ((20002334596 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1559
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1560 485894446 485877896320088219 485879828796347154 20001501941 20001502000 486299170
      486281894702345074 486283827880112176 20002334543 20002334596 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1560)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 485894446 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1561 : (∀ t : ℝ, 1000000 ≤ t → t < 486710148 → RtT 2 1 1 10 t) ∧ InvT 486710148
  486693811118018928 486695745021581592 ∧
    ((20003179299 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((486710148 : ℕ) : ℝ) ∧ Real.log
      ((486710148 : ℕ) : ℝ) ≤ ((20003179354 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1560
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1561 486299170 486281894702345074 486283827880112176 20002334543 20002334596 486710148
      486693811118018928 486695745021581592 20003179299 20003179354 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1561)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 486299170 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1562 : (∀ t : ℝ, 1000000 ≤ t → t < 487119120 → RtT 2 1 1 10 t) ∧ InvT 487119120
  487099683745939604 487101618363264125 ∧
    ((20004019223 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((487119120 : ℕ) : ℝ) ∧ Real.log
      ((487119120 : ℕ) : ℝ) ≤ ((20004019278 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1561
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1562 486710148 486693811118018928 486695745021581592 20003179299 20003179354 487119120
      487099683745939604 487101618363264125 20004019223 20004019278 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1562)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 486710148 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1563 : (∀ t : ℝ, 1000000 ≤ t → t < 487529026 → RtT 2 1 1 10 t) ∧ InvT 487529026
  487511434734037354 487513370139490085 ∧
    ((20004860359 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((487529026 : ℕ) : ℝ) ∧ Real.log
      ((487529026 : ℕ) : ℝ) ≤ ((20004860416 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1562
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1563 487119120 487099683745939604 487101618363264125 20004019223 20004019278 487529026
      487511434734037354 487513370139490085 20004860359 20004860416 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1563)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 487119120 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1564 : (∀ t : ℝ, 1000000 ≤ t → t < 487944868 → RtT 2 1 1 10 t) ∧ InvT 487944868
  487929144769859370 487931080919025254 ∧
    ((20005712952 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((487944868 : ℕ) : ℝ) ∧ Real.log
      ((487944868 : ℕ) : ℝ) ≤ ((20005713009 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1563
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1564 487529026 487511434734037354 487513370139490085 20004860359 20004860416 487944868
      487929144769859370 487931080919025254 20005712952 20005713009 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1564)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 487529026 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1565 : (∀ t : ℝ, 1000000 ≤ t → t < 488351556 → RtT 2 1 1 10 t) ∧ InvT 488351556
  488333588341808788 488335525224783773 ∧
    ((20006546076 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((488351556 : ℕ) : ℝ) ∧ Real.log
      ((488351556 : ℕ) : ℝ) ≤ ((20006546134 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1564
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1565 487944868 487929144769859370 487931080919025254 20005712952 20005713009 488351556
      488333588341808788 488335525224783773 20006546076 20006546134 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1565)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 487944868 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1566 : (∀ t : ℝ, 1000000 ≤ t → t < 488754306 → RtT 2 1 1 10 t) ∧ InvT 488754306
  488735287673676231 488737225345877419 ∧
    ((20007370452 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((488754306 : ℕ) : ℝ) ∧ Real.log
      ((488754306 : ℕ) : ℝ) ≤ ((20007370508 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1565
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1566 488351556 488333588341808788 488335525224783773 20006546076 20006546134 488754306
      488735287673676231 488737225345877419 20007370452 20007370508 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1566)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 488351556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1567 : (∀ t : ℝ, 1000000 ≤ t → t < 489168696 → RtT 2 1 1 10 t) ∧ InvT 489168696
  489148868394041700 489150806943075298 ∧
    ((20008217941 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((489168696 : ℕ) : ℝ) ∧ Real.log
      ((489168696 : ℕ) : ℝ) ≤ ((20008218000 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1566
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1567 488754306 488735287673676231 488737225345877419 20007370452 20007370508 489168696
      489148868394041700 489150806943075298 20008217941 20008218000 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1567)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 488754306 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1568 : (∀ t : ℝ, 1000000 ≤ t → t < 489572860 → RtT 2 1 1 10 t) ∧ InvT 489572860
  489554222842302204 489556162191096290 ∧
    ((20009043827 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((489572860 : ℕ) : ℝ) ∧ Real.log
      ((489572860 : ℕ) : ℝ) ≤ ((20009043881 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1567
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1568 489168696 489148868394041700 489150806943075298 20008217941 20008218000 489572860
      489554222842302204 489556162191096290 20009043827 20009043881 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1568)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 489168696 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1569 : (∀ t : ℝ, 1000000 ≤ t → t < 489974340 → RtT 2 1 1 10 t) ∧ InvT 489974340
  489957352958836173 489959293095690096 ∧
    ((20009863551 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((489974340 : ℕ) : ℝ) ∧ Real.log
      ((489974340 : ℕ) : ℝ) ≤ ((20009863609 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1568
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1569 489572860 489554222842302204 489556162191096290 20009043827 20009043881 489974340
      489957352958836173 489959293095690096 20009863551 20009863609 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1569)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 489572860 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1570 : (∀ t : ℝ, 1000000 ≤ t → t < 490378848 → RtT 2 1 1 10 t) ∧ InvT 490378848
  490362340585813237 490364281419551364 ∧
    ((20010688781 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((490378848 : ℕ) : ℝ) ∧ Real.log
      ((490378848 : ℕ) : ℝ) ≤ ((20010688836 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1569
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1570 489974340 489957352958836173 489959293095690096 20009863551 20009863609 490378848
      490362340585813237 490364281419551364 20010688781 20010688836 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1570)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 489974340 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1571 : (∀ t : ℝ, 1000000 ≤ t → t < 490783276 → RtT 2 1 1 10 t) ∧ InvT 490783276
  490766144268992339 490768085859970218 ∧
    ((20011513169 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((490783276 : ℕ) : ℝ) ∧ Real.log
      ((490783276 : ℕ) : ℝ) ≤ ((20011513223 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1570
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1571 490378848 490362340585813237 490364281419551364 20010688781 20010688836 490783276
      490766144268992339 490768085859970218 20011513169 20011513223 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1571)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 490378848 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1572 : (∀ t : ℝ, 1000000 ≤ t → t < 491192332 → RtT 2 1 1 10 t) ∧ InvT 491192332
  491176288439349179 491178230773872009 ∧
    ((20012346295 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((491192332 : ℕ) : ℝ) ∧ Real.log
      ((491192332 : ℕ) : ℝ) ≤ ((20012346351 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1571
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1572 490783276 490766144268992339 490768085859970218 20011513169 20011513223 491192332
      491176288439349179 491178230773872009 20012346295 20012346351 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1572)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 490783276 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1573 : (∀ t : ℝ, 1000000 ≤ t → t < 491609176 → RtT 2 1 1 10 t) ∧ InvT 491609176
  491590972688329113 491592915756328367 ∧
    ((20013194573 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((491609176 : ℕ) : ℝ) ∧ Real.log
      ((491609176 : ℕ) : ℝ) ≤ ((20013194631 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1572
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1573 491192332 491176288439349179 491178230773872009 20012346295 20012346351 491609176
      491590972688329113 491592915756328367 20013194573 20013194631 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1573)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 491192332 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1574 : (∀ t : ℝ, 1000000 ≤ t → t < 492025948 → RtT 2 1 1 10 t) ∧ InvT 492025948
  492006475011454727 492008418880477145 ∧
    ((20014041983 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((492025948 : ℕ) : ℝ) ∧ Real.log
      ((492025948 : ℕ) : ℝ) ≤ ((20014042041 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1573
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1574 491609176 491590972688329113 491592915756328367 20013194573 20013194631 492025948
      492006475011454727 492008418880477145 20014041983 20014042041 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1574)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 491609176 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1575 : (∀ t : ℝ, 1000000 ≤ t → t < 492434170 → RtT 2 1 1 10 t) ∧ InvT 492434170
  492414829541973734 492416774181902045 ∧
    ((20014871316 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((492434170 : ℕ) : ℝ) ∧ Real.log
      ((492434170 : ℕ) : ℝ) ≤ ((20014871371 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1574
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1575 492025948 492006475011454727 492008418880477145 20014041983 20014042041 492434170
      492414829541973734 492416774181902045 20014871316 20014871371 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1575)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 492025948 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1576 : (∀ t : ℝ, 1000000 ≤ t → t < 492839062 → RtT 2 1 1 10 t) ∧ InvT 492839062
  492820258703064853 492822204137060619 ∧
    ((20015693204 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((492839062 : ℕ) : ℝ) ∧ Real.log
      ((492839062 : ℕ) : ℝ) ≤ ((20015693262 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1575
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1576 492434170 492414829541973734 492416774181902045 20014871316 20014871371 492839062
      492820258703064853 492822204137060619 20015693204 20015693262 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1576)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 492434170 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1577 : (∀ t : ℝ, 1000000 ≤ t → t < 493246422 → RtT 2 1 1 10 t) ∧ InvT 493246422
  493227005601839980 493228951836745855 ∧
    ((20016519422 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((493246422 : ℕ) : ℝ) ∧ Real.log
      ((493246422 : ℕ) : ℝ) ≤ ((20016519475 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1576
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1577 492839062 492820258703064853 492822204137060619 20015693204 20015693262 493246422
      493227005601839980 493228951836745855 20016519422 20016519475 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1577)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 492839062 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1578 : (∀ t : ℝ, 1000000 ≤ t → t < 493652602 → RtT 2 1 1 10 t) ∧ InvT 493652602
  493632588255198231 493634535324861925 ∧
    ((20017342567 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((493652602 : ℕ) : ℝ) ∧ Real.log
      ((493652602 : ℕ) : ℝ) ≤ ((20017342623 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1577
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1578 493246422 493227005601839980 493228951836745855 20016519422 20016519475 493652602
      493632588255198231 493634535324861925 20017342567 20017342623 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1578)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 493246422 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1579 : (∀ t : ℝ, 1000000 ≤ t → t < 494062212 → RtT 2 1 1 10 t) ∧ InvT 494062212
  494044993696953598 494046941547323588 ∧
    ((20018171974 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((494062212 : ℕ) : ℝ) ∧ Real.log
      ((494062212 : ℕ) : ℝ) ≤ ((20018172031 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1578
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1579 493652602 493632588255198231 493634535324861925 20017342567 20017342623 494062212
      494044993696953598 494046941547323588 20018171974 20018172031 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1579)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 493652602 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1580 : (∀ t : ℝ, 1000000 ≤ t → t < 494472360 → RtT 2 1 1 10 t) ∧ InvT 494472360
  494454113199048462 494456061821419599 ∧
    ((20019001782 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((494472360 : ℕ) : ℝ) ∧ Real.log
      ((494472360 : ℕ) : ℝ) ≤ ((20019001842 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1579
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1580 494062212 494044993696953598 494046941547323588 20018171974 20018172031 494472360
      494454113199048462 494456061821419599 20019001782 20019001842 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1580)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 494062212 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1581 : (∀ t : ℝ, 1000000 ≤ t → t < 494887720 → RtT 2 1 1 10 t) ∧ InvT 494887720
  494868815124894755 494870764538532901 ∧
    ((20019841440 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((494887720 : ℕ) : ℝ) ∧ Real.log
      ((494887720 : ℕ) : ℝ) ≤ ((20019841493 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1580
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1581 494472360 494454113199048462 494456061821419599 20019001782 20019001842 494887720
      494868815124894755 494870764538532901 20019841440 20019841493 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1581)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 494472360 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1582 : (∀ t : ℝ, 1000000 ≤ t → t < 495295336 → RtT 2 1 1 10 t) ∧ InvT 495295336
  495278649366294168 495280599547827253 ∧
    ((20020664753 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((495295336 : ℕ) : ℝ) ∧ Real.log
      ((495295336 : ℕ) : ℝ) ≤ ((20020664809 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1581
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1582 494887720 494868815124894755 494870764538532901 20019841440 20019841493 495295336
      495278649366294168 495280599547827253 20020664753 20020664809 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1582)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 494887720 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1583 : (∀ t : ℝ, 1000000 ≤ t → t < 495708462 → RtT 2 1 1 10 t) ∧ InvT 495708462
  495691263466693297 495693214336553284 ∧
    ((20021498508 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((495708462 : ℕ) : ℝ) ∧ Real.log
      ((495708462 : ℕ) : ℝ) ≤ ((20021498562 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1582
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1583 495295336 495278649366294168 495280599547827253 20020664753 20020664809 495708462
      495691263466693297 495693214336553284 20021498508 20021498562 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1583)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 495295336 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1584 : (∀ t : ℝ, 1000000 ≤ t → t < 496117240 → RtT 2 1 1 10 t) ∧ InvT 496117240
  496103374143249609 496105325696055826 ∧
    ((20022322800 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((496117240 : ℕ) : ℝ) ∧ Real.log
      ((496117240 : ℕ) : ℝ) ≤ ((20022322855 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1583
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1584 495708462 495691263466693297 495693214336553284 20021498508 20021498562 496117240
      496103374143249609 496105325696055826 20022322800 20022322855 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1584)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 495708462 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1585 : (∀ t : ℝ, 1000000 ≤ t → t < 496531696 → RtT 2 1 1 10 t) ∧ InvT 496531696
  496516342876515456 496518295093385161 ∧
    ((20023157852 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((496531696 : ℕ) : ℝ) ∧ Real.log
      ((496531696 : ℕ) : ℝ) ≤ ((20023157906 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1584
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1585 496117240 496103374143249609 496105325696055826 20022322800 20022322855 496531696
      496516342876515456 496518295093385161 20023157852 20023157906 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1585)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 496117240 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1586 : (∀ t : ℝ, 1000000 ≤ t → t < 496940986 → RtT 2 1 1 10 t) ∧ InvT 496940986
  496924983559019330 496926936423578862 ∧
    ((20023981809 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((496940986 : ℕ) : ℝ) ∧ Real.log
      ((496940986 : ℕ) : ℝ) ≤ ((20023981864 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1585
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1586 496531696 496516342876515456 496518295093385161 20023157852 20023157906 496940986
      496924983559019330 496926936423578862 20023981809 20023981864 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1586)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 496531696 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1587 : (∀ t : ℝ, 1000000 ≤ t → t < 497346528 → RtT 2 1 1 10 t) ∧ InvT 497346528
  497332139152489673 497334092633354967 ∧
    ((20024797554 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((497346528 : ℕ) : ℝ) ∧ Real.log
      ((497346528 : ℕ) : ℝ) ≤ ((20024797608 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1586
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1587 496940986 496924983559019330 496926936423578862 20023981809 20023981864 497346528
      497332139152489673 497334092633354967 20024797554 20024797608 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1587)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 496940986 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1588 : (∀ t : ℝ, 1000000 ≤ t → t < 497760076 → RtT 2 1 1 10 t) ∧ InvT 497760076
  497745619441092344 497747573514519872 ∧
    ((20025628718 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((497760076 : ℕ) : ℝ) ∧ Real.log
      ((497760076 : ℕ) : ℝ) ≤ ((20025628772 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1587
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1588 497346528 497332139152489673 497334092633354967 20024797554 20024797608 497760076
      497745619441092344 497747573514519872 20025628718 20025628772 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1588)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 497346528 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1589 : (∀ t : ℝ, 1000000 ≤ t → t < 498169882 → RtT 2 1 1 10 t) ∧ InvT 498169882
  498153930064482301 498155884784606338 ∧
    ((20026451679 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((498169882 : ℕ) : ℝ) ∧ Real.log
      ((498169882 : ℕ) : ℝ) ≤ ((20026451734 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1588
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1589 497760076 497745619441092344 497747573514519872 20025628718 20025628772 498169882
      498153930064482301 498155884784606338 20026451679 20026451734 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1589)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 497760076 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1590 : (∀ t : ℝ, 1000000 ≤ t → t < 498572050 → RtT 2 1 1 10 t) ∧ InvT 498572050
  498557130420144833 498559085766393097 ∧
    ((20027258644 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((498572050 : ℕ) : ℝ) ∧ Real.log
      ((498572050 : ℕ) : ℝ) ≤ ((20027258697 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1589
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1590 498169882 498153930064482301 498155884784606338 20026451679 20026451734 498572050
      498557130420144833 498559085766393097 20027258644 20027258697 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1590)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 498169882 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1591 : (∀ t : ℝ, 1000000 ≤ t → t < 498976800 → RtT 2 1 1 10 t) ∧ InvT 498976800
  498960647479047300 498962603455283578 ∧
    ((20028070133 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((498976800 : ℕ) : ℝ) ∧ Real.log
      ((498976800 : ℕ) : ℝ) ≤ ((20028070188 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1590
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1591 498572050 498557130420144833 498559085766393097 20027258644 20027258697 498976800
      498960647479047300 498962603455283578 20028070133 20028070188 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1591)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 498572050 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1592 : (∀ t : ℝ, 1000000 ≤ t → t < 499384956 → RtT 2 1 1 10 t) ∧ InvT 499384956
  499368567183580505 499370523854717376 ∧
    ((20028887785 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((499384956 : ℕ) : ℝ) ∧ Real.log
      ((499384956 : ℕ) : ℝ) ≤ ((20028887838 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1591
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1592 498976800 498960647479047300 498962603455283578 20028070133 20028070188 499384956
      499368567183580505 499370523854717376 20028887785 20028887838 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1592)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 498976800 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1593 : (∀ t : ℝ, 1000000 ≤ t → t < 499801570 → RtT 2 1 1 10 t) ∧ InvT 499801570
  499784815842055453 499786773207278161 ∧
    ((20029721690 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((499801570 : ℕ) : ℝ) ∧ Real.log
      ((499801570 : ℕ) : ℝ) ≤ ((20029721747 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1592
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1593 499384956 499368567183580505 499370523854717376 20028887785 20028887838 499801570
      499784815842055453 499786773207278161 20029721690 20029721747 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1593)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 499384956 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1594 : (∀ t : ℝ, 1000000 ≤ t → t < 500213200 → RtT 2 1 1 10 t) ∧ InvT 500213200
  500195132765812191 500197090865370292 ∧
    ((20030544937 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((500213200 : ℕ) : ℝ) ∧ Real.log
      ((500213200 : ℕ) : ℝ) ≤ ((20030544993 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1593
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1594 499801570 499784815842055453 499786773207278161 20029721690 20029721747 500213200
      500195132765812191 500197090865370292 20030544937 20030544993 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1594)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 499801570 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1595 : (∀ t : ℝ, 1000000 ≤ t → t < 500629368 → RtT 2 1 1 10 t) ∧ InvT 500629368
  500612237081848499 500614195904682859 ∧
    ((20031376572 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((500629368 : ℕ) : ℝ) ∧ Real.log
      ((500629368 : ℕ) : ℝ) ≤ ((20031376629 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1594
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1595 500213200 500195132765812191 500197090865370292 20030544937 20030544993 500629368
      500612237081848499 500614195904682859 20031376572 20031376629 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1595)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 500213200 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1596 : (∀ t : ℝ, 1000000 ≤ t → t < 501038332 → RtT 2 1 1 10 t) ∧ InvT 501038332
  501022026961126052 501023986480850185 ∧
    ((20032193141 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((501038332 : ℕ) : ℝ) ∧ Real.log
      ((501038332 : ℕ) : ℝ) ≤ ((20032193198 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1595
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1596 500629368 500612237081848499 500614195904682859 20031376572 20031376629 501038332
      501022026961126052 501023986480850185 20032193141 20032193198 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1596)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 500629368 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1597 : (∀ t : ℝ, 1000000 ≤ t → t < 501455080 → RtT 2 1 1 10 t) ∧ InvT 501455080
  501434718359430325 501436678660051837 ∧
    ((20033024562 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((501455080 : ℕ) : ℝ) ∧ Real.log
      ((501455080 : ℕ) : ℝ) ≤ ((20033024620 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1596
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1597 501038332 501022026961126052 501023986480850185 20032193141 20032193198 501455080
      501434718359430325 501436678660051837 20033024562 20033024620 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1597)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 501038332 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1598 : (∀ t : ℝ, 1000000 ≤ t → t < 501867240 → RtT 2 1 1 10 t) ∧ InvT 501867240
  501846324919810311 501848286110256472 ∧
    ((20033846151 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((501867240 : ℕ) : ℝ) ∧ Real.log
      ((501867240 : ℕ) : ℝ) ≤ ((20033846209 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1597
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1598 501455080 501434718359430325 501436678660051837 20033024562 20033024620 501867240
      501846324919810311 501848286110256472 20033846151 20033846209 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1598)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 501455080 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1599 : (∀ t : ℝ, 1000000 ≤ t → t < 502281774 → RtT 2 1 1 10 t) ∧ InvT 502281774
  502258809817234567 502260771903354999 ∧
    ((20034671793 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((502281774 : ℕ) : ℝ) ∧ Real.log
      ((502281774 : ℕ) : ℝ) ≤ ((20034671852 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1598
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1599 501867240 501846324919810311 501848286110256472 20033846151 20033846209 502281774
      502258809817234567 502260771903354999 20034671793 20034671852 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1599)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 501867240 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1600 : (∀ t : ℝ, 1000000 ≤ t → t < 502700825 → RtT 2 1 1 10 t) ∧ InvT 502700825
  502677662899714003 502679625904124394 ∧
    ((20035505741 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((502700825 : ℕ) : ℝ) ∧ Real.log
      ((502700825 : ℕ) : ℝ) ≤ ((20035505800 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1599
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1600 502281774 502258809817234567 502260771903354999 20034671793 20034671852 502700825
      502677662899714003 502679625904124394 20035505741 20035505800 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1600)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 502281774 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1601 : (∀ t : ℝ, 1000000 ≤ t → t < 503116027 → RtT 2 1 1 10 t) ∧ InvT 503116027
  503090502625062045 503092466443489871 ∧
    ((20036331343 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((503116027 : ℕ) : ℝ) ∧ Real.log
      ((503116027 : ℕ) : ℝ) ≤ ((20036331399 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1600
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1601 502700825 502677662899714003 502679625904124394 20035505741 20035505800 503116027
      503090502625062045 503092466443489871 20036331343 20036331399 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1601)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 502700825 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1602 : (∀ t : ℝ, 1000000 ≤ t → t < 503521747 → RtT 2 1 1 10 t) ∧ InvT 503521747
  503497227869600787 503499192506951615 ∧
    ((20037137433 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((503521747 : ℕ) : ℝ) ∧ Real.log
      ((503521747 : ℕ) : ℝ) ≤ ((20037137489 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1601
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1602 503116027 503090502625062045 503092466443489871 20036331343 20036331399 503521747
      503497227869600787 503499192506951615 20037137433 20037137489 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1602)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 503116027 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1603 : (∀ t : ℝ, 1000000 ≤ t → t < 503937864 → RtT 2 1 1 10 t) ∧ InvT 503937864
  503914128711714796 503916094210281474 ∧
    ((20037963505 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((503937864 : ℕ) : ℝ) ∧ Real.log
      ((503937864 : ℕ) : ℝ) ≤ ((20037963563 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1602
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1603 503521747 503497227869600787 503499192506951615 20037137433 20037137489 503937864
      503914128711714796 503916094210281474 20037963505 20037963563 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1603)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 503521747 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1604 : (∀ t : ℝ, 1000000 ≤ t → t < 504352375 → RtT 2 1 1 10 t) ∧ InvT 504352375
  504327740379402549 504329706727344635 ∧
    ((20038785711 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((504352375 : ℕ) : ℝ) ∧ Real.log
      ((504352375 : ℕ) : ℝ) ≤ ((20038785766 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1603
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1604 503937864 503914128711714796 503916094210281474 20037963505 20037963563 504352375
      504327740379402549 504329706727344635 20038785711 20038785766 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1604)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 503937864 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1605 : (∀ t : ℝ, 1000000 ≤ t → t < 504766422 → RtT 2 1 1 10 t) ∧ InvT 504766422
  504741308917804505 504743276073571515 ∧
    ((20039606323 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((504766422 : ℕ) : ℝ) ∧ Real.log
      ((504766422 : ℕ) : ℝ) ≤ ((20039606377 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1604
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1605 504352375 504327740379402549 504329706727344635 20038785711 20038785766 504766422
      504741308917804505 504743276073571515 20039606323 20039606377 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1605)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 504352375 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1606 : (∀ t : ℝ, 1000000 ≤ t → t < 505168462 → RtT 2 1 1 10 t) ∧ InvT 505168462
  505142148711877281 505144116626930161 ∧
    ((20040402493 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((505168462 : ℕ) : ℝ) ∧ Real.log
      ((505168462 : ℕ) : ℝ) ≤ ((20040402545 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1605
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1606 504766422 504741308917804505 504743276073571515 20039606323 20039606377 505168462
      505142148711877281 505144116626930161 20040402493 20040402545 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1606)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 504766422 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1607 : (∀ t : ℝ, 1000000 ≤ t → t < 505576249 → RtT 2 1 1 10 t) ∧ InvT 505576249
  505549197231954888 505551165831529076 ∧
    ((20041209399 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((505576249 : ℕ) : ℝ) ∧ Real.log
      ((505576249 : ℕ) : ℝ) ≤ ((20041209451 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1606
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1607 505168462 505142148711877281 505144116626930161 20040402493 20040402545 505576249
      505549197231954888 505551165831529076 20041209399 20041209451 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1607)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 505168462 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1608 : (∀ t : ℝ, 1000000 ≤ t → t < 505985135 → RtT 2 1 1 10 t) ∧ InvT 505985135
  505957845461727086 505959814722598254 ∧
    ((20042017821 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((505985135 : ℕ) : ℝ) ∧ Real.log
      ((505985135 : ℕ) : ℝ) ≤ ((20042017876 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1607
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1608 505576249 505549197231954888 505551165831529076 20041209399 20041209451 505985135
      505957845461727086 505959814722598254 20042017821 20042017876 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1608)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 505576249 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1609 : (∀ t : ℝ, 1000000 ≤ t → t < 506398708 → RtT 2 1 1 10 t) ∧ InvT 506398708
  506371240167209438 506373210161683266 ∧
    ((20042834852 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((506398708 : ℕ) : ℝ) ∧ Real.log
      ((506398708 : ℕ) : ℝ) ≤ ((20042834907 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1608
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1609 505985135 505957845461727086 505959814722598254 20042017821 20042017876 506398708
      506371240167209438 506373210161683266 20042834852 20042834907 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1609)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 505985135 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1610 : (∀ t : ℝ, 1000000 ≤ t → t < 506802295 → RtT 2 1 1 10 t) ∧ InvT 506802295
  506775952756063619 506777923482832333 ∧
    ((20043631505 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((506802295 : ℕ) : ℝ) ∧ Real.log
      ((506802295 : ℕ) : ℝ) ≤ ((20043631563 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1609
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1610 506398708 506371240167209438 506373210161683266 20042834852 20042834907 506802295
      506775952756063619 506777923482832333 20043631505 20043631563 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1610)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 506398708 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1611 : (∀ t : ℝ, 1000000 ≤ t → t < 507204255 → RtT 2 1 1 10 t) ∧ InvT 507204255
  507176812906656528 507178784354978039 ∧
    ((20044424324 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((507204255 : ℕ) : ℝ) ∧ Real.log
      ((507204255 : ℕ) : ℝ) ≤ ((20044424379 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1610
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1611 506802295 506775952756063619 506777923482832333 20043631505 20043631563 507204255
      507176812906656528 507178784354978039 20044424324 20044424379 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1611)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 506802295 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1612 : (∀ t : ℝ, 1000000 ≤ t → t < 507611282 → RtT 2 1 1 10 t) ∧ InvT 507611282
  507581236983493611 507583209080592912 ∧
    ((20045226492 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((507611282 : ℕ) : ℝ) ∧ Real.log
      ((507611282 : ℕ) : ℝ) ≤ ((20045226546 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1611
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1612 507204255 507176812906656528 507178784354978039 20044424324 20044424379 507611282
      507581236983493611 507583209080592912 20045226492 20045226546 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1612)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 507204255 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1613 : (∀ t : ℝ, 1000000 ≤ t → t < 508024440 → RtT 2 1 1 10 t) ∧ InvT 508024440
  507996702463130172 507998675211250142 ∧
    ((20046040089 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((508024440 : ℕ) : ℝ) ∧ Real.log
      ((508024440 : ℕ) : ℝ) ≤ ((20046040142 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1612
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1613 507611282 507581236983493611 507583209080592912 20045226492 20045226546 508024440
      507996702463130172 507998675211250142 20046040089 20046040142 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1613)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 507611282 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1614 : (∀ t : ℝ, 1000000 ≤ t → t < 508433966 → RtT 2 1 1 10 t) ∧ InvT 508433966
  508404587118213845 508406560523333978 ∧
    ((20046845879 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((508433966 : ℕ) : ℝ) ∧ Real.log
      ((508433966 : ℕ) : ℝ) ≤ ((20046845933 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1613
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1614 508024440 507996702463130172 507998675211250142 20046040089 20046040142 508433966
      508404587118213845 508406560523333978 20046845879 20046845933 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1614)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 508024440 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1615 : (∀ t : ℝ, 1000000 ≤ t → t < 508848019 → RtT 2 1 1 10 t) ∧ InvT 508848019
  508820066090867892 508822040172359687 ∧
    ((20047659916 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((508848019 : ℕ) : ℝ) ∧ Real.log
      ((508848019 : ℕ) : ℝ) ≤ ((20047659972 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1614
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1615 508433966 508404587118213845 508406560523333978 20046845879 20046845933 508848019
      508820066090867892 508822040172359687 20047659916 20047659972 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1615)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 508433966 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1616 : (∀ t : ℝ, 1000000 ≤ t → t < 509262671 → RtT 2 1 1 10 t) ∧ InvT 509262671
  509235361501792624 509237336259572152 ∧
    ((20048474467 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((509262671 : ℕ) : ℝ) ∧ Real.log
      ((509262671 : ℕ) : ℝ) ≤ ((20048474524 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1615
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1616 508848019 508820066090867892 508822040172359687 20047659916 20047659972 509262671
      509235361501792624 509237336259572152 20048474467 20048474524 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1616)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 508848019 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1617 : (∀ t : ℝ, 1000000 ≤ t → t < 509665489 → RtT 2 1 1 10 t) ∧ InvT 509665489
  509638062719276507 509640038199922234 ∧
    ((20049265138 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((509665489 : ℕ) : ℝ) ∧ Real.log
      ((509665489 : ℕ) : ℝ) ≤ ((20049265193 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1616
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1617 509262671 509235361501792624 509237336259572152 20048474467 20048474524 509665489
      509638062719276507 509640038199922234 20049265138 20049265193 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1617)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 509262671 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1618 : (∀ t : ℝ, 1000000 ≤ t → t < 510078670 → RtT 2 1 1 10 t) ∧ InvT 510078670
  510048980421162039 510050956543484727 ∧
    ((20050075500 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((510078670 : ℕ) : ℝ) ∧ Real.log
      ((510078670 : ℕ) : ℝ) ≤ ((20050075553 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1617
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1618 509665489 509638062719276507 509640038199922234 20049265138 20049265193 510078670
      510048980421162039 510050956543484727 20050075500 20050075553 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1618)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 509665489 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1619 : (∀ t : ℝ, 1000000 ≤ t → t < 510485712 → RtT 2 1 1 10 t) ∧ InvT 510485712
  510455222784203918 510457199506088852 ∧
    ((20050873178 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((510485712 : ℕ) : ℝ) ∧ Real.log
      ((510485712 : ℕ) : ℝ) ≤ ((20050873234 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1618
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1619 510078670 510048980421162039 510050956543484727 20050075500 20050075553 510485712
      510455222784203918 510457199506088852 20050873178 20050873234 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1619)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 510078670 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1620 : (∀ t : ℝ, 1000000 ≤ t → t < 510894054 → RtT 2 1 1 10 t) ∧ InvT 510894054
  510860538902593256 510862516184323739 ∧
    ((20051672770 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((510894054 : ℕ) : ℝ) ∧ Real.log
      ((510894054 : ℕ) : ℝ) ≤ ((20051672821 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1619
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1620 510485712 510455222784203918 510457199506088852 20050873178 20050873234 510894054
      510860538902593256 510862516184323739 20051672770 20051672821 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1620)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 510485712 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1621 : (∀ t : ℝ, 1000000 ≤ t → t < 511301549 → RtT 2 1 1 10 t) ∧ InvT 511301549
  511266212164279953 511268189862846622 ∧
    ((20052470060 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((511301549 : ℕ) : ℝ) ∧ Real.log
      ((511301549 : ℕ) : ℝ) ≤ ((20052470122 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1620
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1621 510894054 510860538902593256 510862516184323739 20051672770 20051672821 511301549
      511266212164279953 511268189862846622 20052470060 20052470122 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1621)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 510894054 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1622 : (∀ t : ℝ, 1000000 ≤ t → t < 511682610 → RtT 2 1 1 10 t) ∧ InvT 511682610
  511647677231041747 511649655285919989 ∧
    ((20053215059 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((511682610 : ℕ) : ℝ) ∧ Real.log
      ((511682610 : ℕ) : ℝ) ≤ ((20053215120 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1621
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1622 511301549 511266212164279953 511268189862846622 20052470060 20052470122 511682610
      511647677231041747 511649655285919989 20053215059 20053215120 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1622)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 511301549 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1623 : (∀ t : ℝ, 1000000 ≤ t → t < 512084882 → RtT 2 1 1 10 t) ∧ InvT 512084882
  512052619545613965 512054598035061282 ∧
    ((20054000925 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((512084882 : ℕ) : ℝ) ∧ Real.log
      ((512084882 : ℕ) : ℝ) ≤ ((20054000982 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1622
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1623 511682610 511647677231041747 511649655285919989 20053215059 20053215120 512084882
      512052619545613965 512054598035061282 20054000925 20054000982 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1623)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 511682610 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1624 : (∀ t : ℝ, 1000000 ≤ t → t < 512491282 → RtT 2 1 1 10 t) ∧ InvT 512491282
  512458139285131849 512460118262852894 ∧
    ((20054794232 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((512491282 : ℕ) : ℝ) ∧ Real.log
      ((512491282 : ℕ) : ℝ) ≤ ((20054794284 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1623
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1624 512084882 512052619545613965 512054598035061282 20054000925 20054000982 512491282
      512458139285131849 512460118262852894 20054794232 20054794284 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1624)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 512084882 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1625 : (∀ t : ℝ, 1000000 ≤ t → t < 512899061 → RtT 2 1 1 10 t) ∧ InvT 512899061
  512865480026981730 512867459495250401 ∧
    ((20055589593 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((512899061 : ℕ) : ℝ) ∧ Real.log
      ((512899061 : ℕ) : ℝ) ≤ ((20055589650 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1624
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1625 512491282 512458139285131849 512460118262852894 20054794232 20054794284 512899061
      512865480026981730 512867459495250401 20055589593 20055589650 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1625)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 512491282 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1626 : (∀ t : ℝ, 1000000 ≤ t → t < 513309966 → RtT 2 1 1 10 t) ∧ InvT 513309966
  513275684942704141 513277664880105632 ∧
    ((20056390416 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((513309966 : ℕ) : ℝ) ∧ Real.log
      ((513309966 : ℕ) : ℝ) ≤ ((20056390472 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1625
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1626 512899061 512865480026981730 512867459495250401 20055589593 20055589650 513309966
      513275684942704141 513277664880105632 20056390416 20056390472 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1626)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 512899061 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1627 : (∀ t : ℝ, 1000000 ≤ t → t < 513711580 → RtT 2 1 1 10 t) ∧ InvT 513711580
  513677482188609061 513679462588188272 ∧
    ((20057172510 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((513711580 : ℕ) : ℝ) ∧ Real.log
      ((513711580 : ℕ) : ℝ) ≤ ((20057172564 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1626
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1627 513309966 513275684942704141 513277664880105632 20056390416 20056390472 513711580
      513677482188609061 513679462588188272 20057172510 20057172564 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1627)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 513309966 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1628 : (∀ t : ℝ, 1000000 ≤ t → t < 514117362 → RtT 2 1 1 10 t) ∧ InvT 514117362
  514081461411818504 514083442243414022 ∧
    ((20057962101 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((514117362 : ℕ) : ℝ) ∧ Real.log
      ((514117362 : ℕ) : ℝ) ≤ ((20057962156 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1627
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1628 513711580 513677482188609061 513679462588188272 20057172510 20057172564 514117362
      514081461411818504 514083442243414022 20057962101 20057962156 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1628)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 513711580 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1629 : (∀ t : ℝ, 1000000 ≤ t → t < 514482679 → RtT 2 1 1 10 t) ∧ InvT 514482679
  514446161575949413 514448142731315906 ∧
    ((20058672419 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((514482679 : ℕ) : ℝ) ∧ Real.log
      ((514482679 : ℕ) : ℝ) ≤ ((20058672476 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1628
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1629 514117362 514081461411818504 514083442243414022 20057962101 20057962156 514482679
      514446161575949413 514448142731315906 20058672419 20058672476 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1629)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 514117362 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1630 : (∀ t : ℝ, 1000000 ≤ t → t < 514799765 → RtT 2 1 1 10 t) ∧ InvT 514799765
  514762090408425512 514764071807199856 ∧
    ((20059288549 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((514799765 : ℕ) : ℝ) ∧ Real.log
      ((514799765 : ℕ) : ℝ) ≤ ((20059288602 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1629
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1630 514482679 514446161575949413 514448142731315906 20058672419 20058672476 514799765
      514762090408425512 514764071807199856 20059288549 20059288602 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1630)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 514482679 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1631 : (∀ t : ℝ, 1000000 ≤ t → t < 515095215 → RtT 2 1 1 10 t) ∧ InvT 515095215
  515056143608536695 515058125218789300 ∧
    ((20059862297 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((515095215 : ℕ) : ℝ) ∧ Real.log
      ((515095215 : ℕ) : ℝ) ≤ ((20059862351 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1630
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1631 514799765 514762090408425512 514764071807199856 20059288549 20059288602 515095215
      515056143608536695 515058125218789300 20059862297 20059862351 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1631)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 514799765 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1632 : (∀ t : ℝ, 1000000 ≤ t → t < 515371776 → RtT 2 1 1 10 t) ∧ InvT 515371776
  515333835903282103 515335817700236063 ∧
    ((20060399068 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((515371776 : ℕ) : ℝ) ∧ Real.log
      ((515371776 : ℕ) : ℝ) ≤ ((20060399120 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1631
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1632 515095215 515056143608536695 515058125218789300 20059862297 20059862351 515371776
      515333835903282103 515335817700236063 20060399068 20060399120 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1632)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 515095215 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1633 : (∀ t : ℝ, 1000000 ≤ t → t < 515674746 → RtT 2 1 1 10 t) ∧ InvT 515674746
  515637293896382248 515639275917312835 ∧
    ((20060986761 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((515674746 : ℕ) : ℝ) ∧ Real.log
      ((515674746 : ℕ) : ℝ) ≤ ((20060986813 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1632
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1633 515371776 515333835903282103 515335817700236063 20060399068 20060399120 515674746
      515637293896382248 515639275917312835 20060986761 20060986813 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1633)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 515371776 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1634 : (∀ t : ℝ, 1000000 ≤ t → t < 515967272 → RtT 2 1 1 10 t) ∧ InvT 515967272
  515928021715616988 515930003943588945 ∧
    ((20061553869 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((515967272 : ℕ) : ℝ) ∧ Real.log
      ((515967272 : ℕ) : ℝ) ≤ ((20061553923 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1633
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1634 515674746 515637293896382248 515639275917312835 20060986761 20060986813 515967272
      515928021715616988 515930003943588945 20061553869 20061553923 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1634)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 515674746 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1635 : (∀ t : ℝ, 1000000 ≤ t → t < 516220984 → RtT 2 1 1 10 t) ∧ InvT 516220984
  516183287990334756 516185270375806473 ∧
    ((20062045473 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((516220984 : ℕ) : ℝ) ∧ Real.log
      ((516220984 : ℕ) : ℝ) ≤ ((20062045521 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1634
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1635 515967272 515928021715616988 515930003943588945 20061553869 20061553923 516220984
      516183287990334756 516185270375806473 20062045473 20062045521 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1635)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 515967272 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1636 : (∀ t : ℝ, 1000000 ≤ t → t < 516591753 → RtT 2 1 1 10 t) ∧ InvT 516591753
  516556829720865857 516558812445048999 ∧
    ((20062763445 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((516591753 : ℕ) : ℝ) ∧ Real.log
      ((516591753 : ℕ) : ℝ) ≤ ((20062763501 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1635
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1636 516220984 516183287990334756 516185270375806473 20062045473 20062045521 516591753
      516556829720865857 516558812445048999 20062763445 20062763501 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1636)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 516220984 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1637 : (∀ t : ℝ, 1000000 ≤ t → t < 516999213 → RtT 2 1 1 10 t) ∧ InvT 516999213
  516964472760551937 516966455896633061 ∧
    ((20063551879 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((516999213 : ℕ) : ℝ) ∧ Real.log
      ((516999213 : ℕ) : ℝ) ≤ ((20063551941 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1636
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1637 516591753 516556829720865857 516558812445048999 20062763445 20062763501 516999213
      516964472760551937 516966455896633061 20063551879 20063551941 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1637)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 516591753 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1638 : (∀ t : ℝ, 1000000 ≤ t → t < 517400288 → RtT 2 1 1 10 t) ∧ InvT 517400288
  517364728095621542 517366711629966116 ∧
    ((20064327353 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((517400288 : ℕ) : ℝ) ∧ Real.log
      ((517400288 : ℕ) : ℝ) ≤ ((20064327414 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1637
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1638 516999213 516964472760551937 516966455896633061 20063551879 20063551941 517400288
      517364728095621542 517366711629966116 20064327353 20064327414 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1638)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 516999213 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1639 : (∀ t : ℝ, 1000000 ≤ t → t < 517807559 → RtT 2 1 1 10 t) ∧ InvT 517807559
  517773446244791924 517775430201909618 ∧
    ((20065114198 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((517807559 : ℕ) : ℝ) ∧ Real.log
      ((517807559 : ℕ) : ℝ) ≤ ((20065114252 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1638
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1639 517400288 517364728095621542 517366711629966116 20064327353 20064327414 517807559
      517773446244791924 517775430201909618 20065114198 20065114252 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1639)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 517400288 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1640 : (∀ t : ℝ, 1000000 ≤ t → t < 518213742 → RtT 2 1 1 10 t) ∧ InvT 518213742
  518180655349325863 518182639804967994 ∧
    ((20065898320 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((518213742 : ℕ) : ℝ) ∧ Real.log
      ((518213742 : ℕ) : ℝ) ≤ ((20065898371 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1639
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1640 517807559 517773446244791924 517775430201909618 20065114198 20065114252 518213742
      518180655349325863 518182639804967994 20065898320 20065898371 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1640)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 517807559 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1641 : (∀ t : ℝ, 1000000 ≤ t → t < 518620603 → RtT 2 1 1 10 t) ∧ InvT 518620603
  518586957335429743 518588942288525225 ∧
    ((20066683132 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((518620603 : ℕ) : ℝ) ∧ Real.log
      ((518620603 : ℕ) : ℝ) ≤ ((20066683185 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1640
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1641 518213742 518180655349325863 518182639804967994 20065898320 20065898371 518620603
      518586957335429743 518588942288525225 20066683132 20066683185 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1641)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 518213742 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1642 : (∀ t : ℝ, 1000000 ≤ t → t < 519027099 → RtT 2 1 1 10 t) ∧ InvT 519027099
  518995161501087478 518997146969479566 ∧
    ((20067466628 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((519027099 : ℕ) : ℝ) ∧ Real.log
      ((519027099 : ℕ) : ℝ) ≤ ((20067466681 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1641
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1642 518620603 518586957335429743 518588942288525225 20066683132 20066683185 519027099
      518995161501087478 518997146969479566 20067466628 20067466681 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1642)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 518620603 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1643 : (∀ t : ℝ, 1000000 ≤ t → t < 519428613 → RtT 2 1 1 10 t) ∧ InvT 519428613
  519397100316170095 519399086287174042 ∧
    ((20068239918 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((519428613 : ℕ) : ℝ) ∧ Real.log
      ((519428613 : ℕ) : ℝ) ≤ ((20068239971 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1642
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1643 519027099 518995161501087478 518997146969479566 20067466628 20067466681 519428613
      519397100316170095 519399086287174042 20068239918 20068239971 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1643)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 519027099 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1644 : (∀ t : ℝ, 1000000 ≤ t → t < 519841784 → RtT 2 1 1 10 t) ∧ InvT 519841784
  519811336821615423 519813323340885936 ∧
    ((20069035034 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((519841784 : ℕ) : ℝ) ∧ Real.log
      ((519841784 : ℕ) : ℝ) ≤ ((20069035087 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1643
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1644 519428613 519397100316170095 519399086287174042 20068239918 20068239971 519841784
      519811336821615423 519813323340885936 20069035034 20069035087 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1644)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 519428613 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1645 : (∀ t : ℝ, 1000000 ≤ t → t < 520248407 → RtT 2 1 1 10 t) ∧ InvT 520248407
  520215474548839903 520217461632392170 ∧
    ((20069816935 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((520248407 : ℕ) : ℝ) ∧ Real.log
      ((520248407 : ℕ) : ℝ) ≤ ((20069816988 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1644
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1645 519841784 519811336821615423 519813323340885936 20069035034 20069035087 520248407
      520215474548839903 520217461632392170 20069816935 20069816988 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1645)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 519841784 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1646 : (∀ t : ℝ, 1000000 ≤ t → t < 520659402 → RtT 2 1 1 10 t) ∧ InvT 520659402
  520625930226454224 520627917786035928 ∧
    ((20070606617 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((520659402 : ℕ) : ℝ) ∧ Real.log
      ((520659402 : ℕ) : ℝ) ≤ ((20070606676 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1645
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1646 520248407 520215474548839903 520217461632392170 20069816935 20069816988 520659402
      520625930226454224 520627917786035928 20070606617 20070606676 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1646)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 520248407 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1647 : (∀ t : ℝ, 1000000 ≤ t → t < 521070333 → RtT 2 1 1 10 t) ∧ InvT 521070333
  521036442170046203 521038430205463475 ∧
    ((20071395561 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((521070333 : ℕ) : ℝ) ∧ Real.log
      ((521070333 : ℕ) : ℝ) ≤ ((20071395612 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1646
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1647 520659402 520625930226454224 520627917786035928 20070606617 20070606676 521070333
      521036442170046203 521038430205463475 20071395561 20071395612 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1647)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 520659402 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1648 : (∀ t : ℝ, 1000000 ≤ t → t < 521473633 → RtT 2 1 1 10 t) ∧ InvT 521473633
  521438339310025105 521440327736797944 ∧
    ((20072169241 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((521473633 : ℕ) : ℝ) ∧ Real.log
      ((521473633 : ℕ) : ℝ) ≤ ((20072169303 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1647
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1648 521070333 521036442170046203 521038430205463475 20071395561 20071395612 521473633
      521438339310025105 521440327736797944 20072169241 20072169303 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1648)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 521070333 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1649 : (∀ t : ℝ, 1000000 ≤ t → t < 521884033 → RtT 2 1 1 10 t) ∧ InvT 521884033
  521850549258658914 521852538113637608 ∧
    ((20072955934 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((521884033 : ℕ) : ℝ) ∧ Real.log
      ((521884033 : ℕ) : ℝ) ≤ ((20072955992 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1648
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1649 521473633 521438339310025105 521440327736797944 20072169241 20072169303 521884033
      521850549258658914 521852538113637608 20072955934 20072955992 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1649)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 521473633 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1650 : (∀ t : ℝ, 1000000 ≤ t → t < 522285959 → RtT 2 1 1 10 t) ∧ InvT 522285959
  522249065073830909 522251054344916028 ∧
    ((20073725783 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((522285959 : ℕ) : ℝ) ∧ Real.log
      ((522285959 : ℕ) : ℝ) ≤ ((20073725836 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1649
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1650 521884033 521850549258658914 521852538113637608 20072955934 20072955992 522285959
      522249065073830909 522251054344916028 20073725783 20073725836 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1650)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 521884033 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1651 : (∀ t : ℝ, 1000000 ≤ t → t < 522658389 → RtT 2 1 1 10 t) ∧ InvT 522658389
  522622583354563699 522624572959904519 ∧
    ((20074438602 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((522658389 : ℕ) : ℝ) ∧ Real.log
      ((522658389 : ℕ) : ℝ) ≤ ((20074438658 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1650
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1651 522285959 522249065073830909 522251054344916028 20073725783 20073725836 522658389
      522622583354563699 522624572959904519 20074438602 20074438658 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1651)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 522285959 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1652 : (∀ t : ℝ, 1000000 ≤ t → t < 523060244 → RtT 2 1 1 10 t) ∧ InvT 523060244
  523025324224006952 523027314247227756 ∧
    ((20075207173 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((523060244 : ℕ) : ℝ) ∧ Real.log
      ((523060244 : ℕ) : ℝ) ≤ ((20075207233 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1651
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1652 522658389 522622583354563699 522624572959904519 20074438602 20074438658 523060244
      523025324224006952 523027314247227756 20075207173 20075207233 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1652)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 522658389 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1653 : (∀ t : ℝ, 1000000 ≤ t → t < 523462334 → RtT 2 1 1 10 t) ∧ InvT 523462334
  523430630062236224 523432620589680976 ∧
    ((20075975609 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((523462334 : ℕ) : ℝ) ∧ Real.log
      ((523462334 : ℕ) : ℝ) ≤ ((20075975661 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1652
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1653 523060244 523025324224006952 523027314247227756 20075207173 20075207233 523462334
      523430630062236224 523432620589680976 20075975609 20075975661 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1653)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 523060244 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1654 : (∀ t : ℝ, 1000000 ≤ t → t < 523867432 → RtT 2 1 1 10 t) ∧ InvT 523867432
  523832839681210788 523834830683184468 ∧
    ((20076749192 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((523867432 : ℕ) : ℝ) ∧ Real.log
      ((523867432 : ℕ) : ℝ) ≤ ((20076749245 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1653
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1654 523462334 523430630062236224 523432620589680976 20075975609 20075975661 523867432
      523832839681210788 523834830683184468 20076749192 20076749245 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1654)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 523462334 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1655 : (∀ t : ℝ, 1000000 ≤ t → t < 524278168 → RtT 2 1 1 10 t) ∧ InvT 524278168
  524244320430127835 524246311906168404 ∧
    ((20077532930 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((524278168 : ℕ) : ℝ) ∧ Real.log
      ((524278168 : ℕ) : ℝ) ≤ ((20077532986 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1654
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1655 523867432 523832839681210788 523834830683184468 20076749192 20076749245 524278168
      524244320430127835 524246311906168404 20077532930 20077532986 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1655)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 523867432 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1656 : (∀ t : ℝ, 1000000 ≤ t → t < 524685144 → RtT 2 1 1 10 t) ∧ InvT 524685144
  524651058733563589 524653050661379048 ∧
    ((20078308887 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((524685144 : ℕ) : ℝ) ∧ Real.log
      ((524685144 : ℕ) : ℝ) ≤ ((20078308943 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1655
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1656 524278168 524244320430127835 524246311906168404 20077532930 20077532986 524685144
      524651058733563589 524653050661379048 20078308887 20078308943 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1656)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 524278168 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1657 : (∀ t : ℝ, 1000000 ≤ t → t < 525088723 → RtT 2 1 1 10 t) ∧ InvT 525088723
  525055001660577042 525056994044398768 ∧
    ((20079077774 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((525088723 : ℕ) : ℝ) ∧ Real.log
      ((525088723 : ℕ) : ℝ) ≤ ((20079077830 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1656
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1657 524685144 524651058733563589 524653050661379048 20078308887 20078308943 525088723
      525055001660577042 525056994044398768 20079077774 20079077830 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1657)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 524685144 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1658 : (∀ t : ℝ, 1000000 ≤ t → t < 525492035 → RtT 2 1 1 10 t) ∧ InvT 525492035
  525459140740736238 525461133608926876 ∧
    ((20079845561 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((525492035 : ℕ) : ℝ) ∧ Real.log
      ((525492035 : ℕ) : ℝ) ≤ ((20079845621 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1657
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1658 525088723 525055001660577042 525056994044398768 20079077774 20079077830 525492035
      525459140740736238 525461133608926876 20079845561 20079845621 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1658)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 525088723 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1659 : (∀ t : ℝ, 1000000 ≤ t → t < 525892653 → RtT 2 1 1 10 t) ∧ InvT 525892653
  525856528270437149 525858521529020448 ∧
    ((20080607639 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((525892653 : ℕ) : ℝ) ∧ Real.log
      ((525892653 : ℕ) : ℝ) ≤ ((20080607696 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1658
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1659 525492035 525459140740736238 525461133608926876 20079845561 20079845621 525892653
      525856528270437149 525858521529020448 20080607639 20080607696 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1659)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 525492035 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1660 : (∀ t : ℝ, 1000000 ≤ t → t < 526283084 → RtT 2 1 1 10 t) ∧ InvT 526283084
  526246922396544627 526248916016723570 ∧
    ((20081349779 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((526283084 : ℕ) : ℝ) ∧ Real.log
      ((526283084 : ℕ) : ℝ) ≤ ((20081349835 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1659
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1660 525892653 525856528270437149 525858521529020448 20080607639 20080607696 526283084
      526246922396544627 526248916016723570 20081349779 20081349835 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1660)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 525892653 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1661 : (∀ t : ℝ, 1000000 ≤ t → t < 526687025 → RtT 2 1 1 10 t) ∧ InvT 526687025
  526653818293560014 526655812325003781 ∧
    ((20082117021 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((526687025 : ℕ) : ℝ) ∧ Real.log
      ((526687025 : ℕ) : ℝ) ≤ ((20082117078 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1660
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1661 526283084 526246922396544627 526248916016723570 20081349779 20081349835 526687025
      526653818293560014 526655812325003781 20082117021 20082117078 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1661)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 526283084 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1662 : (∀ t : ℝ, 1000000 ≤ t → t < 527089455 → RtT 2 1 1 10 t) ∧ InvT 527089455
  527054624565322954 527056619059932054 ∧
    ((20082880809 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((527089455 : ℕ) : ℝ) ∧ Real.log
      ((527089455 : ℕ) : ℝ) ≤ ((20082880861 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1661
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1662 526687025 526653818293560014 526655812325003781 20082117021 20082117078 527089455
      527054624565322954 527056619059932054 20082880809 20082880861 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1662)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 526687025 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1663 : (∀ t : ℝ, 1000000 ≤ t → t < 527493185 → RtT 2 1 1 10 t) ∧ InvT 527493185
  527460426806307392 527462421734170699 ∧
    ((20083646478 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((527493185 : ℕ) : ℝ) ∧ Real.log
      ((527493185 : ℕ) : ℝ) ≤ ((20083646532 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1662
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1663 527089455 527054624565322954 527056619059932054 20082880809 20082880861 527493185
      527460426806307392 527462421734170699 20083646478 20083646532 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1663)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 527089455 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1664 : (∀ t : ℝ, 1000000 ≤ t → t < 527894682 → RtT 2 1 1 10 t) ∧ InvT 527894682
  527863091264925859 527865086673477649 ∧
    ((20084407331 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((527894682 : ℕ) : ℝ) ∧ Real.log
      ((527894682 : ℕ) : ℝ) ≤ ((20084407384 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1663
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1664 527493185 527460426806307392 527462421734170699 20083646478 20083646532 527894682
      527863091264925859 527865086673477649 20084407331 20084407384 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1664)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 527493185 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1665 : (∀ t : ℝ, 1000000 ≤ t → t < 528303947 → RtT 2 1 1 10 t) ∧ InvT 528303947
  528271756312695961 528273752265784446 ∧
    ((20085182308 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((528303947 : ℕ) : ℝ) ∧ Real.log
      ((528303947 : ℕ) : ℝ) ≤ ((20085182357 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1664
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1665 527894682 527863091264925859 527865086673477649 20084407331 20084407384 528303947
      528271756312695961 528273752265784446 20085182308 20085182357 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1665)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 527894682 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1666 : (∀ t : ℝ, 1000000 ≤ t → t < 528707402 → RtT 2 1 1 10 t) ∧ InvT 528707402
  528674471560031327 528676468061351396 ∧
    ((20085945695 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((528707402 : ℕ) : ℝ) ∧ Real.log
      ((528707402 : ℕ) : ℝ) ≤ ((20085945747 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1665
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1666 528303947 528271756312695961 528273752265784446 20085182308 20085182357 528707402
      528674471560031327 528676468061351396 20085945695 20085945747 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1666)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 528303947 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1667 : (∀ t : ℝ, 1000000 ≤ t → t < 529114087 → RtT 2 1 1 10 t) ∧ InvT 529114087
  529082525103042777 529084522126489178 ∧
    ((20086714607 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((529114087 : ℕ) : ℝ) ∧ Real.log
      ((529114087 : ℕ) : ℝ) ≤ ((20086714658 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1666
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1667 528707402 528674471560031327 528676468061351396 20085945695 20085945747 529114087
      529082525103042777 529084522126489178 20086714607 20086714658 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1667)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 528707402 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1668 : (∀ t : ℝ, 1000000 ≤ t → t < 529515484 → RtT 2 1 1 10 t) ∧ InvT 529515484
  529482780275938100 529484777821235251 ∧
    ((20087472942 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((529515484 : ℕ) : ℝ) ∧ Real.log
      ((529515484 : ℕ) : ℝ) ≤ ((20087472991 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1667
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1668 529114087 529082525103042777 529084522126489178 20086714607 20086714658 529515484
      529482780275938100 529484777821235251 20087472942 20087472991 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1668)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 529114087 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1669 : (∀ t : ℝ, 1000000 ≤ t → t < 529920451 → RtT 2 1 1 10 t) ∧ InvT 529920451
  529889036763281491 529891034862235816 ∧
    ((20088237433 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((529920451 : ℕ) : ℝ) ∧ Real.log
      ((529920451 : ℕ) : ℝ) ≤ ((20088237487 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1668
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1669 529515484 529482780275938100 529484777821235251 20087472942 20087472991 529920451
      529889036763281491 529891034862235816 20088237433 20088237487 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1669)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 529515484 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1670 : (∀ t : ℝ, 1000000 ≤ t → t < 530331542 → RtT 2 1 1 10 t) ∧ InvT 530331542
  530301054130133688 530303052842846131 ∧
    ((20089012895 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((530331542 : ℕ) : ℝ) ∧ Real.log
      ((530331542 : ℕ) : ℝ) ≤ ((20089012944 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1669
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1670 529920451 529889036763281491 529891034862235816 20088237433 20088237487 530331542
      530301054130133688 530303052842846131 20089012895 20089012944 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1670)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 529920451 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1671 : (∀ t : ℝ, 1000000 ≤ t → t < 530741121 → RtT 2 1 1 10 t) ∧ InvT 530741121
  530708928890146590 530710928184576986 ∧
    ((20089784902 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((530741121 : ℕ) : ℝ) ∧ Real.log
      ((530741121 : ℕ) : ℝ) ≤ ((20089784957 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1670
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1671 530331542 530301054130133688 530303052842846131 20089012895 20089012944 530741121
      530708928890146590 530710928184576986 20089784902 20089784957 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1671)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 530331542 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1672 : (∀ t : ℝ, 1000000 ≤ t → t < 531141796 → RtT 2 1 1 10 t) ∧ InvT 531141796
  531107497350917048 531109497145713586 ∧
    ((20090539553 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((531141796 : ℕ) : ℝ) ∧ Real.log
      ((531141796 : ℕ) : ℝ) ≤ ((20090539606 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1671
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1672 530741121 530708928890146590 530710928184576986 20089784902 20089784957 531141796
      531107497350917048 531109497145713586 20090539553 20090539606 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1672)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 530741121 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1673 : (∀ t : ℝ, 1000000 ≤ t → t < 531553979 → RtT 2 1 1 10 t) ∧ InvT 531553979
  531520606726563860 531522607021420320 ∧
    ((20091315286 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((531553979 : ℕ) : ℝ) ∧ Real.log
      ((531553979 : ℕ) : ℝ) ≤ ((20091315337 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1672
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1673 531141796 531107497350917048 531109497145713586 20090539553 20090539606 531553979
      531520606726563860 531522607021420320 20091315286 20091315337 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1673)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 531141796 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1674 : (∀ t : ℝ, 1000000 ≤ t → t < 531960009 → RtT 2 1 1 10 t) ∧ InvT 531960009
  531926478857199001 531928479635453351 ∧
    ((20092078849 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((531960009 : ℕ) : ℝ) ∧ Real.log
      ((531960009 : ℕ) : ℝ) ≤ ((20092078899 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1673
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1674 531553979 531520606726563860 531522607021420320 20091315286 20091315337 531960009
      531926478857199001 531928479635453351 20092078849 20092078899 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1674)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 531553979 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1675 : (∀ t : ℝ, 1000000 ≤ t → t < 532370595 → RtT 2 1 1 10 t) ∧ InvT 532370595
  532337108278656808 532339109566830313 ∧
    ((20092850384 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((532370595 : ℕ) : ℝ) ∧ Real.log
      ((532370595 : ℕ) : ℝ) ≤ ((20092850439 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1674
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1675 531960009 531926478857199001 531928479635453351 20092078849 20092078899 532370595
      532337108278656808 532339109566830313 20092850384 20092850439 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1675)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 531960009 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1676 : (∀ t : ℝ, 1000000 ≤ t → t < 532782262 → RtT 2 1 1 10 t) ∧ InvT 532782262
  532750405842400792 532752407628704267 ∧
    ((20093623360 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((532782262 : ℕ) : ℝ) ∧ Real.log
      ((532782262 : ℕ) : ℝ) ≤ ((20093623413 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1675
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1676 532370595 532337108278656808 532339109566830313 20092850384 20092850439 532782262
      532750405842400792 532752407628704267 20093623360 20093623413 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1676)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 532370595 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1677 : (∀ t : ℝ, 1000000 ≤ t → t < 533186952 → RtT 2 1 1 10 t) ∧ InvT 533186952
  533154696926435010 533156699240407844 ∧
    ((20094382649 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((533186952 : ℕ) : ℝ) ∧ Real.log
      ((533186952 : ℕ) : ℝ) ≤ ((20094382700 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1676
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1677 532782262 532750405842400792 532752407628704267 20093623360 20093623413 533186952
      533154696926435010 533156699240407844 20094382649 20094382700 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1677)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 532782262 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1678 : (∀ t : ℝ, 1000000 ≤ t → t < 533592722 → RtT 2 1 1 10 t) ∧ InvT 533592722
  533560711351289256 533562714196088591 ∧
    ((20095143387 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((533592722 : ℕ) : ℝ) ∧ Real.log
      ((533592722 : ℕ) : ℝ) ≤ ((20095143441 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1677
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1678 533186952 533154696926435010 533156699240407844 20094382649 20094382700 533592722
      533560711351289256 533562714196088591 20095143387 20095143441 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1678)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 533186952 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1679 : (∀ t : ℝ, 1000000 ≤ t → t < 533995493 → RtT 2 1 1 10 t) ∧ InvT 533995493
  533963706703576678 533965710053949690 ∧
    ((20095897930 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((533995493 : ℕ) : ℝ) ∧ Real.log
      ((533995493 : ℕ) : ℝ) ≤ ((20095897984 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1678
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1679 533592722 533560711351289256 533562714196088591 20095143387 20095143441 533995493
      533963706703576678 533965710053949690 20095897930 20095897984 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1679)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 533592722 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
