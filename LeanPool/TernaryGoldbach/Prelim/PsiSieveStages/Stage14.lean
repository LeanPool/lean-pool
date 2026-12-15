/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1680
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1681
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1686
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1691
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1696
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1701
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1703
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1704
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1705
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1706
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1707
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1708
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1709
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1710
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1712
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.From1714
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1716
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1721
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1726
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1731
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1736
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1741
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1746
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1751
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1756
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1761
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1766
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1771
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1776
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1781
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1786
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1791
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1796
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage13

/-! Sieve estimates for checkpoints 1680 through 1799. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg1680 : (∀ t : ℝ, 1000000 ≤ t → t < 534406942 → RtT 2 1 1 10 t) ∧ InvT 534406942
  534373992188285801 534375996046728079 ∧
    ((20096668145 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((534406942 : ℕ) : ℝ) ∧ Real.log
      ((534406942 : ℕ) : ℝ) ≤ ((20096668196 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1679
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1680 533995493 533963706703576678 533965710053949690 20095897930 20095897984 534406942
      534373992188285801 534375996046728079 20096668145 20096668196 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1680)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 533995493 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1681 : (∀ t : ℝ, 1000000 ≤ t → t < 534819310 → RtT 2 1 1 10 t) ∧ InvT 534819310
  534785258068531756 534787262406558996 ∧
    ((20097439482 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((534819310 : ℕ) : ℝ) ∧ Real.log
      ((534819310 : ℕ) : ℝ) ≤ ((20097439537 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1680
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1681 534406942 534373992188285801 534375996046728079 20096668145 20096668196 534819310
      534785258068531756 534787262406558996 20097439482 20097439537 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1681)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 534406942 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1682 : (∀ t : ℝ, 1000000 ≤ t → t < 535224800 → RtT 2 1 1 10 t) ∧ InvT 535224800
  535195072449764691 535197077308562608 ∧
    ((20098197376 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((535224800 : ℕ) : ℝ) ∧ Real.log
      ((535224800 : ℕ) : ℝ) ≤ ((20098197429 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1681
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1682 534819310 534785258068531756 534787262406558996 20097439482 20097439537 535224800
      535195072449764691 535197077308562608 20098197376 20098197429 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1682)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 534819310 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1683 : (∀ t : ℝ, 1000000 ≤ t → t < 535639752 → RtT 2 1 1 10 t) ∧ InvT 535639752
  535611434396522783 535613439925957301 ∧
    ((20098972362 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((535639752 : ℕ) : ℝ) ∧ Real.log
      ((535639752 : ℕ) : ℝ) ≤ ((20098972415 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1682
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1683 535224800 535195072449764691 535197077308562608 20098197376 20098197429 535639752
      535611434396522783 535613439925957301 20098972362 20098972415 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1683)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 535224800 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1684 : (∀ t : ℝ, 1000000 ≤ t → t < 536053736 → RtT 2 1 1 10 t) ∧ InvT 536053736
  536023229823065785 536025235941019056 ∧
    ((20099744942 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((536053736 : ℕ) : ℝ) ∧ Real.log
      ((536053736 : ℕ) : ℝ) ≤ ((20099744993 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1683
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1684 535639752 535611434396522783 535613439925957301 20098972362 20098972415 536053736
      536023229823065785 536025235941019056 20099744942 20099744993 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1684)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 535639752 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1685 : (∀ t : ℝ, 1000000 ≤ t → t < 536465323 → RtT 2 1 1 10 t) ∧ InvT 536465323
  536436327355493762 536438334105593397 ∧
    ((20100512459 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((536465323 : ℕ) : ℝ) ∧ Real.log
      ((536465323 : ℕ) : ℝ) ≤ ((20100512510 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1684
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1685 536053736 536023229823065785 536025235941019056 20099744942 20099744993 536465323
      536436327355493762 536438334105593397 20100512459 20100512510 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1685)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 536053736 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1686 : (∀ t : ℝ, 1000000 ≤ t → t < 536878775 → RtT 2 1 1 10 t) ∧ InvT 536878775
  536849581381876740 536851588792644353 ∧
    ((20101282856 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((536878775 : ℕ) : ℝ) ∧ Real.log
      ((536878775 : ℕ) : ℝ) ≤ ((20101282908 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1685
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1686 536465323 536436327355493762 536438334105593397 20100512459 20100512510 536878775
      536849581381876740 536851588792644353 20101282856 20101282908 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1686)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 536465323 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1687 : (∀ t : ℝ, 1000000 ≤ t → t < 537283438 → RtT 2 1 1 10 t) ∧ InvT 537283438
  537253624424348317 537255632467064406 ∧
    ((20102036305 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((537283438 : ℕ) : ℝ) ∧ Real.log
      ((537283438 : ℕ) : ℝ) ≤ ((20102036356 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1686
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1687 536878775 536849581381876740 536851588792644353 20101282856 20101282908 537283438
      537253624424348317 537255632467064406 20102036305 20102036356 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1687)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 536878775 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1688 : (∀ t : ℝ, 1000000 ≤ t → t < 537688780 → RtT 2 1 1 10 t) ∧ InvT 537688780
  537658486728447378 537660495381028603 ∧
    ((20102790452 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((537688780 : ℕ) : ℝ) ∧ Real.log
      ((537688780 : ℕ) : ℝ) ≤ ((20102790500 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1687
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1688 537283438 537253624424348317 537255632467064406 20102036305 20102036356 537688780
      537658486728447378 537660495381028603 20102790452 20102790500 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1688)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 537283438 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1689 : (∀ t : ℝ, 1000000 ≤ t → t < 538092809 → RtT 2 1 1 10 t) ∧ InvT 538092809
  538064429650046114 538066438936042005 ∧
    ((20103541584 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((538092809 : ℕ) : ℝ) ∧ Real.log
      ((538092809 : ℕ) : ℝ) ≤ ((20103541634 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1688
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1689 537688780 537658486728447378 537660495381028603 20102790452 20102790500 538092809
      538064429650046114 538066438936042005 20103541584 20103541634 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1689)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 537688780 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1690 : (∀ t : ℝ, 1000000 ≤ t → t < 538496050 → RtT 2 1 1 10 t) ∧ InvT 538496050
  538465582847213411 538467592785459287 ∧
    ((20104290692 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((538496050 : ℕ) : ℝ) ∧ Real.log
      ((538496050 : ℕ) : ℝ) ≤ ((20104290746 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1689
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1690 538092809 538064429650046114 538066438936042005 20103541584 20103541634 538496050
      538465582847213411 538467592785459287 20104290692 20104290746 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1690)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 538092809 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1691 : (∀ t : ℝ, 1000000 ≤ t → t < 538896591 → RtT 2 1 1 10 t) ∧ InvT 538896591
  538867434526940498 538869445085573670 ∧
    ((20105034232 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((538896591 : ℕ) : ℝ) ∧ Real.log
      ((538896591 : ℕ) : ℝ) ≤ ((20105034282 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1690
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1691 538496050 538465582847213411 538467592785459287 20104290692 20104290746 538896591
      538867434526940498 538869445085573670 20105034232 20105034282 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1691)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 538496050 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1692 : (∀ t : ℝ, 1000000 ≤ t → t < 539300184 → RtT 2 1 1 10 t) ∧ InvT 539300184
  539271593200458976 539273604362799745 ∧
    ((20105782878 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((539300184 : ℕ) : ℝ) ∧ Real.log
      ((539300184 : ℕ) : ℝ) ≤ ((20105782929 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1691
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1692 538896591 538867434526940498 538869445085573670 20105034232 20105034282 539300184
      539271593200458976 539273604362799745 20105782878 20105782929 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1692)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 538896591 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1693 : (∀ t : ℝ, 1000000 ≤ t → t < 539705158 → RtT 2 1 1 10 t) ∧ InvT 539705158
  539678119276158811 539680131129114524 ∧
    ((20106533519 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((539705158 : ℕ) : ℝ) ∧ Real.log
      ((539705158 : ℕ) : ℝ) ≤ ((20106533567 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1692
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1693 539300184 539271593200458976 539273604362799745 20105782878 20105782929 539705158
      539678119276158811 539680131129114524 20106533519 20106533567 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1693)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 539300184 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1694 : (∀ t : ℝ, 1000000 ≤ t → t < 540117367 → RtT 2 1 1 10 t) ∧ InvT 540117367
  540088340243732052 540090352775288650 ∧
    ((20107296996 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((540117367 : ℕ) : ℝ) ∧ Real.log
      ((540117367 : ℕ) : ℝ) ≤ ((20107297047 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1693
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1694 539705158 539678119276158811 539680131129114524 20106533519 20106533567 540117367
      540088340243732052 540090352775288650 20107296996 20107297047 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1694)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 539705158 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1695 : (∀ t : ℝ, 1000000 ≤ t → t < 540528405 → RtT 2 1 1 10 t) ∧ InvT 540528405
  540498536575007712 540500549728465253 ∧
    ((20108057720 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((540528405 : ℕ) : ℝ) ∧ Real.log
      ((540528405 : ℕ) : ℝ) ≤ ((20108057773 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1694
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1695 540117367 540088340243732052 540090352775288650 20107296996 20107297047 540528405
      540498536575007712 540500549728465253 20108057720 20108057773 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1695)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 540117367 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1696 : (∀ t : ℝ, 1000000 ≤ t → t < 540939277 → RtT 2 1 1 10 t) ∧ InvT 540939277
  540910256466963079 540912270297822841 ∧
    ((20108817561 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((540939277 : ℕ) : ℝ) ∧ Real.log
      ((540939277 : ℕ) : ℝ) ≤ ((20108817613 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1695
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1696 540528405 540498536575007712 540500549728465253 20108057720 20108057773 540939277
      540910256466963079 540912270297822841 20108817561 20108817613 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1696)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 540528405 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1697 : (∀ t : ℝ, 1000000 ≤ t → t < 541352296 → RtT 2 1 1 10 t) ∧ InvT 541352296
  541323821909751076 541325836423706742 ∧
    ((20109580793 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((541352296 : ℕ) : ℝ) ∧ Real.log
      ((541352296 : ℕ) : ℝ) ≤ ((20109580844 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1696
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1697 540939277 540910256466963079 540912270297822841 20108817561 20108817613 541352296
      541323821909751076 541325836423706742 20109580793 20109580844 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1697)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 540939277 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1698 : (∀ t : ℝ, 1000000 ≤ t → t < 541753868 → RtT 2 1 1 10 t) ∧ InvT 541753868
  541723084588721267 541725099717907826 ∧
    ((20110322310 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((541753868 : ℕ) : ℝ) ∧ Real.log
      ((541753868 : ℕ) : ℝ) ≤ ((20110322362 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1697
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1698 541352296 541323821909751076 541325836423706742 20109580793 20109580844 541753868
      541723084588721267 541725099717907826 20110322310 20110322362 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1698)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 541352296 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1699 : (∀ t : ℝ, 1000000 ≤ t → t < 542164646 → RtT 2 1 1 10 t) ∧ InvT 542164646
  542132578367695400 542134594091555537 ∧
    ((20111080265 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((542164646 : ℕ) : ℝ) ∧ Real.log
      ((542164646 : ℕ) : ℝ) ≤ ((20111080311 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1698
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1699 541753868 541723084588721267 541725099717907826 20110322310 20110322362 542164646
      542132578367695400 542134594091555537 20111080265 20111080311 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1699)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 541753868 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1700 : (∀ t : ℝ, 1000000 ≤ t → t < 542565222 → RtT 2 1 1 10 t) ∧ InvT 542565222
  542533399246256967 542535415536962375 ∧
    ((20111818837 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((542565222 : ℕ) : ℝ) ∧ Real.log
      ((542565222 : ℕ) : ℝ) ≤ ((20111818884 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1699
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1700 542164646 542132578367695400 542134594091555537 20111080265 20111080311 542565222
      542533399246256967 542535415536962375 20111818837 20111818884 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1700)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 542164646 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1701 : (∀ t : ℝ, 1000000 ≤ t → t < 542979691 → RtT 2 1 1 10 t) ∧ InvT 542979691
  542947891337516284 542949908171582292 ∧
    ((20112582450 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((542979691 : ℕ) : ℝ) ∧ Real.log
      ((542979691 : ℕ) : ℝ) ≤ ((20112582501 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1700
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1701 542565222 542533399246256967 542535415536962375 20111818837 20111818884 542979691
      542947891337516284 542949908171582292 20112582450 20112582501 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1701)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 542565222 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1702 : (∀ t : ℝ, 1000000 ≤ t → t < 543382611 → RtT 2 1 1 10 t) ∧ InvT 543382611
  543348118774875533 543350136087566780 ∧
    ((20113324228 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((543382611 : ℕ) : ℝ) ∧ Real.log
      ((543382611 : ℕ) : ℝ) ≤ ((20113324280 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1701
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1702 542979691 542947891337516284 542949908171582292 20112582450 20112582501 543382611
      543348118774875533 543350136087566780 20113324228 20113324280 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1702)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 542979691 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1703 : (∀ t : ℝ, 1000000 ≤ t → t < 543788200 → RtT 2 1 1 10 t) ∧ InvT 543788200
  543753067617908535 543755085373630657 ∧
    ((20114070364 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((543788200 : ℕ) : ℝ) ∧ Real.log
      ((543788200 : ℕ) : ℝ) ≤ ((20114070418 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1702
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1703 543382611 543348118774875533 543350136087566780 20113324228 20113324280 543788200
      543753067617908535 543755085373630657 20114070364 20114070418 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1703)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 543382611 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1704 : (∀ t : ℝ, 1000000 ≤ t → t < 544197365 → RtT 2 1 1 10 t) ∧ InvT 544197365
  544162798695215161 544164816877682409 ∧
    ((20114822513 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((544197365 : ℕ) : ℝ) ∧ Real.log
      ((544197365 : ℕ) : ℝ) ≤ ((20114822571 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1703
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1704 543788200 543753067617908535 543755085373630657 20114070364 20114070418 544197365
      544162798695215161 544164816877682409 20114822513 20114822571 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1704)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 543788200 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1705 : (∀ t : ℝ, 1000000 ≤ t → t < 544600410 → RtT 2 1 1 10 t) ∧ InvT 544600410
  544563694305227291 544565712878954342 ∧
    ((20115562864 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((544600410 : ℕ) : ℝ) ∧ Real.log
      ((544600410 : ℕ) : ℝ) ≤ ((20115562922 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1704
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1705 544197365 544162798695215161 544164816877682409 20114822513 20114822571 544600410
      544563694305227291 544565712878954342 20115562864 20115562922 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1705)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 544197365 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1706 : (∀ t : ℝ, 1000000 ≤ t → t < 545003228 → RtT 2 1 1 10 t) ∧ InvT 545003228
  544967280070470709 544969299025733846 ∧
    ((20116302250 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((545003228 : ℕ) : ℝ) ∧ Real.log
      ((545003228 : ℕ) : ℝ) ≤ ((20116302303 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1705
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1706 544600410 544563694305227291 544565712878954342 20115562864 20115562922 545003228
      544967280070470709 544969299025733846 20116302250 20116302303 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1706)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 544600410 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1707 : (∀ t : ℝ, 1000000 ≤ t → t < 545409038 → RtT 2 1 1 10 t) ∧ InvT 545409038
  545373515973793160 545375535347452946 ∧
    ((20117046572 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((545409038 : ℕ) : ℝ) ∧ Real.log
      ((545409038 : ℕ) : ℝ) ≤ ((20117046629 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1706
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1707 545003228 544967280070470709 544969299025733846 20116302250 20116302303 545409038
      545373515973793160 545375535347452946 20117046572 20117046629 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1707)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 545003228 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1708 : (∀ t : ℝ, 1000000 ≤ t → t < 545813716 → RtT 2 1 1 10 t) ∧ InvT 545813716
  545778600069516060 545780619872346045 ∧
    ((20117788270 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((545813716 : ℕ) : ℝ) ∧ Real.log
      ((545813716 : ℕ) : ℝ) ≤ ((20117788321 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1707
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1708 545409038 545373515973793160 545375535347452946 20117046572 20117046629 545813716
      545778600069516060 545780619872346045 20117788270 20117788321 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1708)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 545409038 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1709 : (∀ t : ℝ, 1000000 ≤ t → t < 546218671 → RtT 2 1 1 10 t) ∧ InvT 546218671
  546182833997067311 546184854239685507 ∧
    ((20118529921 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((546218671 : ℕ) : ℝ) ∧ Real.log
      ((546218671 : ℕ) : ℝ) ≤ ((20118529976 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1708
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1709 545813716 545778600069516060 545780619872346045 20117788270 20117788321 546218671
      546182833997067311 546184854239685507 20118529921 20118529976 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1709)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 545813716 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1710 : (∀ t : ℝ, 1000000 ≤ t → t < 546626197 → RtT 2 1 1 10 t) ∧ InvT 546626197
  546590462881283638 546592483533556165 ∧
    ((20119275729 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((546626197 : ℕ) : ℝ) ∧ Real.log
      ((546626197 : ℕ) : ℝ) ≤ ((20119275787 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1709
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1710 546218671 546182833997067311 546184854239685507 20118529921 20118529976 546626197
      546590462881283638 546592483533556165 20119275729 20119275787 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1710)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 546218671 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1711 : (∀ t : ℝ, 1000000 ≤ t → t < 547010015 → RtT 2 1 1 10 t) ∧ InvT 547010015
  546972916723983542 546974937711743722 ∧
    ((20119977641 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((547010015 : ℕ) : ℝ) ∧ Real.log
      ((547010015 : ℕ) : ℝ) ≤ ((20119977699 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1710
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1711 546626197 546590462881283638 546592483533556165 20119275729 20119275787 547010015
      546972916723983542 546974937711743722 20119977641 20119977699 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1711)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 546626197 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1712 : (∀ t : ℝ, 1000000 ≤ t → t < 547423263 → RtT 2 1 1 10 t) ∧ InvT 547423263
  547389971208211328 547391992648011279 ∧
    ((20120732823 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((547423263 : ℕ) : ℝ) ∧ Real.log
      ((547423263 : ℕ) : ℝ) ≤ ((20120732878 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1711
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1712 547010015 546972916723983542 546974937711743722 20119977641 20119977699 547423263
      547389971208211328 547391992648011279 20120732823 20120732878 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1712)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 547010015 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1713 : (∀ t : ℝ, 1000000 ≤ t → t < 547827694 → RtT 2 1 1 10 t) ∧ InvT 547827694
  547794042927721076 547796064863170065 ∧
    ((20121471345 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((547827694 : ℕ) : ℝ) ∧ Real.log
      ((547827694 : ℕ) : ℝ) ≤ ((20121471397 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1712
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1713 547423263 547389971208211328 547391992648011279 20120732823 20120732878 547827694
      547794042927721076 547796064863170065 20121471345 20121471397 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1713)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 547423263 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1714 : (∀ t : ℝ, 1000000 ≤ t → t < 548240349 → RtT 2 1 1 10 t) ∧ InvT 548240349
  548207526561381779 548209548982240897 ∧
    ((20122224318 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((548240349 : ℕ) : ℝ) ∧ Real.log
      ((548240349 : ℕ) : ℝ) ≤ ((20122224369 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1713
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1714 547827694 547794042927721076 547796064863170065 20121471345 20121471397 548240349
      548207526561381779 548209548982240897 20122224318 20122224369 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1714)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 547827694 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1715 : (∀ t : ℝ, 1000000 ≤ t → t < 548647446 → RtT 2 1 1 10 t) ∧ InvT 548647446
  548614465547402287 548616488486700749 ∧
    ((20122966593 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((548647446 : ℕ) : ℝ) ∧ Real.log
      ((548647446 : ℕ) : ℝ) ≤ ((20122966640 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1714
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1715 548240349 548207526561381779 548209548982240897 20122224318 20122224369 548647446
      548614465547402287 548616488486700749 20122966593 20122966640 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1715)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 548240349 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1716 : (∀ t : ℝ, 1000000 ≤ t → t < 549052626 → RtT 2 1 1 10 t) ∧ InvT 549052626
  549019427292446284 549021450744764628 ∧
    ((20123704828 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((549052626 : ℕ) : ℝ) ∧ Real.log
      ((549052626 : ℕ) : ℝ) ≤ ((20123704879 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1715
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1716 548647446 548614465547402287 548616488486700749 20122966593 20122966640 549052626
      549019427292446284 549021450744764628 20123704828 20123704879 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1716)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 548647446 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1717 : (∀ t : ℝ, 1000000 ≤ t → t < 549460920 → RtT 2 1 1 10 t) ∧ InvT 549460920
  549427664082571621 549429688022726929 ∧
    ((20124448185 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((549460920 : ℕ) : ℝ) ∧ Real.log
      ((549460920 : ℕ) : ℝ) ≤ ((20124448235 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1716
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1717 549052626 549019427292446284 549021450744764628 20123704828 20123704879 549460920
      549427664082571621 549429688022726929 20124448185 20124448235 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1717)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 549052626 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1718 : (∀ t : ℝ, 1000000 ≤ t → t < 549863412 → RtT 2 1 1 10 t) ∧ InvT 549863412
  549830723584316770 549832748049681083 ∧
    ((20125180438 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((549863412 : ℕ) : ℝ) ∧ Real.log
      ((549863412 : ℕ) : ℝ) ≤ ((20125180487 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1717
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1718 549460920 549427664082571621 549429688022726929 20124448185 20124448235 549863412
      549830723584316770 549832748049681083 20125180438 20125180487 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1718)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 549460920 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1719 : (∀ t : ℝ, 1000000 ≤ t → t < 550275319 → RtT 2 1 1 10 t) ∧ InvT 550275319
  550245027974520201 550247053012665779 ∧
    ((20125929268 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((550275319 : ℕ) : ℝ) ∧ Real.log
      ((550275319 : ℕ) : ℝ) ≤ ((20125929316 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1718
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1719 549863412 549830723584316770 549832748049681083 20125180438 20125180487 550275319
      550245027974520201 550247053012665779 20125929268 20125929316 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1719)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 549863412 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1720 : (∀ t : ℝ, 1000000 ≤ t → t < 550684986 → RtT 2 1 1 10 t) ∧ InvT 550684986
  550654396608179619 550656422277826097 ∧
    ((20126673466 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((550684986 : ℕ) : ℝ) ∧ Real.log
      ((550684986 : ℕ) : ℝ) ≤ ((20126673515 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1719
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1720 550275319 550245027974520201 550247053012665779 20125929268 20125929316 550684986
      550654396608179619 550656422277826097 20126673466 20126673515 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1720)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 550275319 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1721 : (∀ t : ℝ, 1000000 ≤ t → t < 551100445 → RtT 2 1 1 10 t) ∧ InvT 551100445
  551072113051001661 551074139402560545 ∧
    ((20127427621 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((551100445 : ℕ) : ℝ) ∧ Real.log
      ((551100445 : ℕ) : ℝ) ≤ ((20127427672 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1720
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1721 550684986 550654396608179619 550656422277826097 20126673466 20126673515 551100445
      551072113051001661 551074139402560545 20127427621 20127427672 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1721)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 550684986 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1722 : (∀ t : ℝ, 1000000 ≤ t → t < 551507385 → RtT 2 1 1 10 t) ∧ InvT 551507385
  551478352025566712 551480379055475934 ∧
    ((20128165763 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((551507385 : ℕ) : ℝ) ∧ Real.log
      ((551507385 : ℕ) : ℝ) ≤ ((20128165810 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1721
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1722 551100445 551072113051001661 551074139402560545 20127427621 20127427672 551507385
      551478352025566712 551480379055475934 20128165763 20128165810 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1722)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 551100445 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1723 : (∀ t : ℝ, 1000000 ≤ t → t < 551921285 → RtT 2 1 1 10 t) ∧ InvT 551921285
  551893744412289978 551895772116115622 ∧
    ((20128915969 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((551921285 : ℕ) : ℝ) ∧ Real.log
      ((551921285 : ℕ) : ℝ) ≤ ((20128916020 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1722
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1723 551507385 551478352025566712 551480379055475934 20128165763 20128165810 551921285
      551893744412289978 551895772116115622 20128915969 20128916020 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1723)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 551507385 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1724 : (∀ t : ℝ, 1000000 ≤ t → t < 552340796 → RtT 2 1 1 10 t) ∧ InvT 552340796
  552314406060921893 552316434521760767 ∧
    ((20129675774 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((552340796 : ℕ) : ℝ) ∧ Real.log
      ((552340796 : ℕ) : ℝ) ≤ ((20129675823 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1723
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1724 551921285 551893744412289978 551895772116115622 20128915969 20128916020 552340796
      552314406060921893 552316434521760767 20129675774 20129675823 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1724)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 551921285 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1725 : (∀ t : ℝ, 1000000 ≤ t → t < 552757847 → RtT 2 1 1 10 t) ∧ InvT 552757847
  552730675074191719 552732704278907309 ∧
    ((20130430548 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((552757847 : ℕ) : ℝ) ∧ Real.log
      ((552757847 : ℕ) : ℝ) ≤ ((20130430598 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1724
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1725 552340796 552314406060921893 552316434521760767 20129675774 20129675823 552757847
      552730675074191719 552732704278907309 20130430548 20130430598 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1725)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 552340796 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1726 : (∀ t : ℝ, 1000000 ≤ t → t < 553164968 → RtT 2 1 1 10 t) ∧ InvT 553164968
  553140014320389214 553142044315015856 ∧
    ((20131166804 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((553164968 : ℕ) : ℝ) ∧ Real.log
      ((553164968 : ℕ) : ℝ) ≤ ((20131166857 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1725
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1726 552757847 552730675074191719 552732704278907309 20130430548 20130430598 553164968
      553140014320389214 553142044315015856 20131166804 20131166857 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1726)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 552757847 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1727 : (∀ t : ℝ, 1000000 ≤ t → t < 553581186 → RtT 2 1 1 10 t) ∧ InvT 553581186
  553557944696414046 553559975559418084 ∧
    ((20131918952 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((553581186 : ℕ) : ℝ) ∧ Real.log
      ((553581186 : ℕ) : ℝ) ≤ ((20131919002 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1726
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1727 553164968 553140014320389214 553142044315015856 20131166804 20131166857 553581186
      553557944696414046 553559975559418084 20131918952 20131919002 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1727)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 553164968 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1728 : (∀ t : ℝ, 1000000 ≤ t → t < 553988879 → RtT 2 1 1 10 t) ∧ InvT 553988879
  553965119820705288 553967151511765674 ∧
    ((20132655145 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((553988879 : ℕ) : ℝ) ∧ Real.log
      ((553988879 : ℕ) : ℝ) ≤ ((20132655195 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1727
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1728 553581186 553557944696414046 553559975559418084 20131918952 20131919002 553988879
      553965119820705288 553967151511765674 20132655145 20132655195 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1728)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 553581186 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1729 : (∀ t : ℝ, 1000000 ≤ t → t < 554397233 → RtT 2 1 1 10 t) ∧ InvT 554397233
  554372088345531179 554374120864788888 ∧
    ((20133391989 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((554397233 : ℕ) : ℝ) ∧ Real.log
      ((554397233 : ℕ) : ℝ) ≤ ((20133392041 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1728
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1729 553988879 553965119820705288 553967151511765674 20132655145 20132655195 554397233
      554372088345531179 554374120864788888 20133391989 20133392041 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1729)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 553988879 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1730 : (∀ t : ℝ, 1000000 ≤ t → t < 554805421 → RtT 2 1 1 10 t) ∧ InvT 554805421
  554778951027995110 554780984292805847 ∧
    ((20134127994 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((554805421 : ℕ) : ℝ) ∧ Real.log
      ((554805421 : ℕ) : ℝ) ≤ ((20134128040 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1729
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1730 554397233 554372088345531179 554374120864788888 20133391989 20133392041 554805421
      554778951027995110 554780984292805847 20134127994 20134128040 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1730)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 554397233 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1731 : (∀ t : ℝ, 1000000 ≤ t → t < 555215818 → RtT 2 1 1 10 t) ∧ InvT 555215818
  555190378999463997 555192413020788753 ∧
    ((20134867433 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((555215818 : ℕ) : ℝ) ∧ Real.log
      ((555215818 : ℕ) : ℝ) ≤ ((20134867482 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1730
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1731 554805421 554778951027995110 554780984292805847 20134127994 20134128040 555215818
      555190378999463997 555192413020788753 20134867433 20134867482 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1731)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 554805421 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1732 : (∀ t : ℝ, 1000000 ≤ t → t < 555625446 → RtT 2 1 1 10 t) ∧ InvT 555625446
  555598580288048485 555600615058505802 ∧
    ((20135604941 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((555625446 : ℕ) : ℝ) ∧ Real.log
      ((555625446 : ℕ) : ℝ) ≤ ((20135604994 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1731
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1732 555215818 555190378999463997 555192413020788753 20134867433 20134867482 555625446
      555598580288048485 555600615058505802 20135604941 20135604994 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1732)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 555215818 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1733 : (∀ t : ℝ, 1000000 ≤ t → t < 556044472 → RtT 2 1 1 10 t) ∧ InvT 556044472
  556016320985840672 556018356501929400 ∧
    ((20136358809 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((556044472 : ℕ) : ℝ) ∧ Real.log
      ((556044472 : ℕ) : ℝ) ≤ ((20136358859 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1732
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1733 555625446 555598580288048485 555600615058505802 20135604941 20135604994 556044472
      556016320985840672 556018356501929400 20136358809 20136358859 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1733)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 555625446 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1734 : (∀ t : ℝ, 1000000 ≤ t → t < 556457070 → RtT 2 1 1 10 t) ∧ InvT 556457070
  556430351924202501 556432388167431660 ∧
    ((20137100558 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((556457070 : ℕ) : ℝ) ∧ Real.log
      ((556457070 : ℕ) : ℝ) ≤ ((20137100606 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1733
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1734 556044472 556016320985840672 556018356501929400 20136358809 20136358859 556457070
      556430351924202501 556432388167431660 20137100558 20137100606 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1734)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 556044472 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1735 : (∀ t : ℝ, 1000000 ≤ t → t < 556864447 → RtT 2 1 1 10 t) ∧ InvT 556864447
  556836302720735254 556838339702979755 ∧
    ((20137832379 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((556864447 : ℕ) : ℝ) ∧ Real.log
      ((556864447 : ℕ) : ℝ) ≤ ((20137832430 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1734
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1735 556457070 556430351924202501 556432388167431660 20137100558 20137100606 556864447
      556836302720735254 556838339702979755 20137832379 20137832430 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1735)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 556457070 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1736 : (∀ t : ℝ, 1000000 ≤ t → t < 557278344 → RtT 2 1 1 10 t) ∧ InvT 557278344
  557251189675641569 557253227354897057 ∧
    ((20138575368 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((557278344 : ℕ) : ℝ) ∧ Real.log
      ((557278344 : ℕ) : ℝ) ≤ ((20138575416 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1735
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1736 556864447 556836302720735254 556838339702979755 20137832379 20137832430 557278344
      557251189675641569 557253227354897057 20138575368 20138575416 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1736)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 556864447 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1737 : (∀ t : ℝ, 1000000 ≤ t → t < 557686999 → RtT 2 1 1 10 t) ∧ InvT 557686999
  557658720952937354 557660759339939354 ∧
    ((20139308402 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((557686999 : ℕ) : ℝ) ∧ Real.log
      ((557686999 : ℕ) : ℝ) ≤ ((20139308455 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1736
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1737 557278344 557251189675641569 557253227354897057 20138575368 20138575416 557686999
      557658720952937354 557660759339939354 20139308402 20139308455 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1737)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 557278344 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1738 : (∀ t : ℝ, 1000000 ≤ t → t < 558088459 → RtT 2 1 1 10 t) ∧ InvT 558088459
  558061795949948999 558063835024977697 ∧
    ((20140028011 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((558088459 : ℕ) : ℝ) ∧ Real.log
      ((558088459 : ℕ) : ℝ) ≤ ((20140028060 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1737
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1738 557686999 557658720952937354 557660759339939354 20139308402 20139308455 558088459
      558061795949948999 558063835024977697 20140028011 20140028060 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1738)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 557686999 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1739 : (∀ t : ℝ, 1000000 ≤ t → t < 558503348 → RtT 2 1 1 10 t) ∧ InvT 558503348
  558476808637750762 558478848479498676 ∧
    ((20140771145 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((558503348 : ℕ) : ℝ) ∧ Real.log
      ((558503348 : ℕ) : ℝ) ≤ ((20140771198 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1738
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1739 558088459 558061795949948999 558063835024977697 20140028011 20140028060 558503348
      558476808637750762 558478848479498676 20140771145 20140771198 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1739)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 558088459 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1740 : (∀ t : ℝ, 1000000 ≤ t → t < 558918413 → RtT 2 1 1 10 t) ∧ InvT 558918413
  558891977683305610 558894018255349719 ∧
    ((20141514043 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((558918413 : ℕ) : ℝ) ∧ Real.log
      ((558918413 : ℕ) : ℝ) ≤ ((20141514094 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1739
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1740 558503348 558476808637750762 558478848479498676 20140771145 20140771198 558918413
      558891977683305610 558894018255349719 20141514043 20141514094 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1740)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 558503348 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1741 : (∀ t : ℝ, 1000000 ≤ t → t < 559335346 → RtT 2 1 1 10 t) ∧ InvT 559335346
  559306074356240651 559308115660727282 ∧
    ((20142259728 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((559335346 : ℕ) : ℝ) ∧ Real.log
      ((559335346 : ℕ) : ℝ) ≤ ((20142259779 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1740
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1741 558918413 558891977683305610 558894018255349719 20141514043 20141514094 559335346
      559306074356240651 559308115660727282 20142259728 20142259779 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1741)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 558918413 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1742 : (∀ t : ℝ, 1000000 ≤ t → t < 559750281 → RtT 2 1 1 10 t) ∧ InvT 559750281
  559723530038640715 559725572042744383 ∧
    ((20143001292 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((559750281 : ℕ) : ℝ) ∧ Real.log
      ((559750281 : ℕ) : ℝ) ≤ ((20143001339 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1741
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1742 559335346 559306074356240651 559308115660727282 20142259728 20142259779 559750281
      559723530038640715 559725572042744383 20143001292 20143001339 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1742)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 559335346 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1743 : (∀ t : ℝ, 1000000 ≤ t → t < 560156992 → RtT 2 1 1 10 t) ∧ InvT 560156992
  560126397005337203 560128439671843272 ∧
    ((20143727619 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((560156992 : ℕ) : ℝ) ∧ Real.log
      ((560156992 : ℕ) : ℝ) ≤ ((20143727668 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1742
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1743 559750281 559723530038640715 559725572042744383 20143001292 20143001339 560156992
      560126397005337203 560128439671843272 20143727619 20143727668 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1743)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 559750281 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1744 : (∀ t : ℝ, 1000000 ≤ t → t < 560564966 → RtT 2 1 1 10 t) ∧ InvT 560564966
  560537094390458769 560539137732901005 ∧
    ((20144455677 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((560564966 : ℕ) : ℝ) ∧ Real.log
      ((560564966 : ℕ) : ℝ) ≤ ((20144455724 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1743
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1744 560156992 560126397005337203 560128439671843272 20143727619 20143727668 560564966
      560537094390458769 560539137732901005 20144455677 20144455724 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1744)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 560156992 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1745 : (∀ t : ℝ, 1000000 ≤ t → t < 560982283 → RtT 2 1 1 10 t) ∧ InvT 560982283
  560953205601474706 560955249643845782 ∧
    ((20145199858 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((560982283 : ℕ) : ℝ) ∧ Real.log
      ((560982283 : ℕ) : ℝ) ≤ ((20145199908 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1744
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1745 560564966 560537094390458769 560539137732901005 20144455677 20144455724 560982283
      560953205601474706 560955249643845782 20145199858 20145199908 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1745)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 560564966 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1746 : (∀ t : ℝ, 1000000 ≤ t → t < 561393510 → RtT 2 1 1 10 t) ∧ InvT 561393510
  561362019268276689 561364063931196992 ∧
    ((20145932636 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((561393510 : ℕ) : ℝ) ∧ Real.log
      ((561393510 : ℕ) : ℝ) ≤ ((20145932684 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1745
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1746 560982283 560953205601474706 560955249643845782 20145199858 20145199908 561393510
      561362019268276689 561364063931196992 20145932636 20145932684 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1746)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 560982283 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1747 : (∀ t : ℝ, 1000000 ≤ t → t < 561800119 → RtT 2 1 1 10 t) ∧ InvT 561800119
  561770404530293998 561772449782143481 ∧
    ((20146656660 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((561800119 : ℕ) : ℝ) ∧ Real.log
      ((561800119 : ℕ) : ℝ) ≤ ((20146656708 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1746
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1747 561393510 561362019268276689 561364063931196992 20145932636 20145932684 561800119
      561770404530293998 561772449782143481 20146656660 20146656708 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1747)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 561393510 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1748 : (∀ t : ℝ, 1000000 ≤ t → t < 562209039 → RtT 2 1 1 10 t) ∧ InvT 562209039
  562181665327240584 562183711257045088 ∧
    ((20147384273 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((562209039 : ℕ) : ℝ) ∧ Real.log
      ((562209039 : ℕ) : ℝ) ≤ ((20147384319 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1747
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1748 561800119 561770404530293998 561772449782143481 20146656660 20146656708 562209039
      562181665327240584 562183711257045088 20147384273 20147384319 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1748)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 561800119 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1749 : (∀ t : ℝ, 1000000 ≤ t → t < 562626900 → RtT 2 1 1 10 t) ∧ InvT 562626900
  562599610013486655 562601656678155232 ∧
    ((20148127241 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((562626900 : ℕ) : ℝ) ∧ Real.log
      ((562626900 : ℕ) : ℝ) ≤ ((20148127292 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1748
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1749 562209039 562181665327240584 562183711257045088 20147384273 20147384319 562626900
      562599610013486655 562601656678155232 20148127241 20148127292 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1749)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 562209039 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1750 : (∀ t : ℝ, 1000000 ≤ t → t < 563032908 → RtT 2 1 1 10 t) ∧ InvT 563032908
  563005541281043319 563007588639512014 ∧
    ((20148848612 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((563032908 : ℕ) : ℝ) ∧ Real.log
      ((563032908 : ℕ) : ℝ) ≤ ((20148848659 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1749
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1750 562626900 562599610013486655 562601656678155232 20148127241 20148127292 563032908
      563005541281043319 563007588639512014 20148848612 20148848659 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1750)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 562626900 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1751 : (∀ t : ℝ, 1000000 ≤ t → t < 563444271 → RtT 2 1 1 10 t) ∧ InvT 563444271
  563416544602216198 563418592670821921 ∧
    ((20149578963 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((563444271 : ℕ) : ℝ) ∧ Real.log
      ((563444271 : ℕ) : ℝ) ≤ ((20149579015 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1750
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1751 563032908 563005541281043319 563007588639512014 20148848612 20148848659 563444271
      563416544602216198 563418592670821921 20149578963 20149579015 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1751)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 563032908 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1752 : (∀ t : ℝ, 1000000 ≤ t → t < 563856172 → RtT 2 1 1 10 t) ∧ InvT 563856172
  563828630767045738 563830679548215002 ∧
    ((20150309738 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((563856172 : ℕ) : ℝ) ∧ Real.log
      ((563856172 : ℕ) : ℝ) ≤ ((20150309786 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1751
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1752 563444271 563416544602216198 563418592670821921 20149578963 20149579015 563856172
      563828630767045738 563830679548215002 20150309738 20150309786 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1752)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 563444271 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1753 : (∀ t : ℝ, 1000000 ≤ t → t < 564274980 → RtT 2 1 1 10 t) ∧ InvT 564274980
  564246595811801140 564248645327075434 ∧
    ((20151052218 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((564274980 : ℕ) : ℝ) ∧ Real.log
      ((564274980 : ℕ) : ℝ) ≤ ((20151052270 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1752
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1753 563856172 563828630767045738 563830679548215002 20150309738 20150309786 564274980
      564246595811801140 564248645327075434 20151052218 20151052270 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1753)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 563856172 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1754 : (∀ t : ℝ, 1000000 ≤ t → t < 564684493 → RtT 2 1 1 10 t) ∧ InvT 564684493
  564655407282290156 564657457438930733 ∧
    ((20151777687 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((564684493 : ℕ) : ℝ) ∧ Real.log
      ((564684493 : ℕ) : ℝ) ≤ ((20151777735 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1753
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1754 564274980 564246595811801140 564248645327075434 20151052218 20151052270 564684493
      564655407282290156 564657457438930733 20151777687 20151777735 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1754)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 564274980 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1755 : (∀ t : ℝ, 1000000 ≤ t → t < 565086988 → RtT 2 1 1 10 t) ∧ InvT 565086988
  565057945841257574 565059996645572119 ∧
    ((20152490214 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((565086988 : ℕ) : ℝ) ∧ Real.log
      ((565086988 : ℕ) : ℝ) ≤ ((20152490261 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1754
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1755 564684493 564655407282290156 564657457438930733 20151777687 20151777735 565086988
      565057945841257574 565059996645572119 20152490214 20152490261 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1755)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 564684493 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1756 : (∀ t : ℝ, 1000000 ≤ t → t < 565488509 → RtT 2 1 1 10 t) ∧ InvT 565488509
  565459511080675234 565461562559764924 ∧
    ((20153200512 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((565488509 : ℕ) : ℝ) ∧ Real.log
      ((565488509 : ℕ) : ℝ) ≤ ((20153200558 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1755
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1756 565086988 565057945841257574 565059996645572119 20152490214 20152490261 565488509
      565459511080675234 565461562559764924 20153200512 20153200558 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1756)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 565086988 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1757 : (∀ t : ℝ, 1000000 ≤ t → t < 565902439 → RtT 2 1 1 10 t) ∧ InvT 565902439
  565872840258027927 565874892390446000 ∧
    ((20153932226 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((565902439 : ℕ) : ℝ) ∧ Real.log
      ((565902439 : ℕ) : ℝ) ≤ ((20153932276 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1756
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1757 565488509 565459511080675234 565461562559764924 20153200512 20153200558 565902439
      565872840258027927 565874892390446000 20153932226 20153932276 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1757)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 565488509 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1758 : (∀ t : ℝ, 1000000 ≤ t → t < 566302780 → RtT 2 1 1 10 t) ∧ InvT 566302780
  566273990850097825 566276043622969622 ∧
    ((20154639417 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((566302780 : ℕ) : ℝ) ∧ Real.log
      ((566302780 : ℕ) : ℝ) ≤ ((20154639466 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1757
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1758 565902439 565872840258027927 565874892390446000 20153932226 20153932276 566302780
      566273990850097825 566276043622969622 20154639417 20154639466 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1758)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 565902439 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1759 : (∀ t : ℝ, 1000000 ≤ t → t < 566720025 → RtT 2 1 1 10 t) ∧ InvT 566720025
  566691400755306259 566693454192310165 ∧
    ((20155375932 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((566720025 : ℕ) : ℝ) ∧ Real.log
      ((566720025 : ℕ) : ℝ) ≤ ((20155375982 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1758
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1759 566302780 566273990850097825 566276043622969622 20154639417 20154639466 566720025
      566691400755306259 566693454192310165 20155375932 20155375982 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1759)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 566302780 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1760 : (∀ t : ℝ, 1000000 ≤ t → t < 567123861 → RtT 2 1 1 10 t) ∧ InvT 567123861
  567094978713245301 567097032773037354 ∧
    ((20156088265 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((567123861 : ℕ) : ℝ) ∧ Real.log
      ((567123861 : ℕ) : ℝ) ≤ ((20156088314 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1759
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1760 566720025 566691400755306259 566693454192310165 20155375932 20155375982 567123861
      567094978713245301 567097032773037354 20156088265 20156088314 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1760)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 566720025 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1761 : (∀ t : ℝ, 1000000 ≤ t → t < 567524486 → RtT 2 1 1 10 t) ∧ InvT 567524486
  567493995341968191 567496050010750115 ∧
    ((20156794431 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((567524486 : ℕ) : ℝ) ∧ Real.log
      ((567524486 : ℕ) : ℝ) ≤ ((20156794479 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1760
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1761 567123861 567094978713245301 567097032773037354 20156088265 20156088314 567524486
      567493995341968191 567496050010750115 20156794431 20156794479 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1761)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 567123861 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1762 : (∀ t : ℝ, 1000000 ≤ t → t < 567926678 → RtT 2 1 1 10 t) ∧ InvT 567926678
  567896089822982738 567898145107224181 ∧
    ((20157502857 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((567926678 : ℕ) : ℝ) ∧ Real.log
      ((567926678 : ℕ) : ℝ) ≤ ((20157502904 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1761
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1762 567524486 567493995341968191 567496050010750115 20156794431 20156794479 567926678
      567896089822982738 567898145107224181 20157502857 20157502904 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1762)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 567524486 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1763 : (∀ t : ℝ, 1000000 ≤ t → t < 568328560 → RtT 2 1 1 10 t) ∧ InvT 568328560
  568300476260494228 568302532191264581 ∧
    ((20158210238 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((568328560 : ℕ) : ℝ) ∧ Real.log
      ((568328560 : ℕ) : ℝ) ≤ ((20158210285 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1762
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1763 567926678 567896089822982738 567898145107224181 20157502857 20157502904 568328560
      568300476260494228 568302532191264581 20158210238 20158210285 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1763)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 567926678 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1764 : (∀ t : ℝ, 1000000 ≤ t → t < 568741868 → RtT 2 1 1 10 t) ∧ InvT 568741868
  568713000991736789 568715057599436898 ∧
    ((20158937206 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((568741868 : ℕ) : ℝ) ∧ Real.log
      ((568741868 : ℕ) : ℝ) ≤ ((20158937255 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1763
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1764 568328560 568300476260494228 568302532191264581 20158210238 20158210285 568741868
      568713000991736789 568715057599436898 20158937206 20158937255 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1764)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 568328560 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1765 : (∀ t : ℝ, 1000000 ≤ t → t < 569154787 → RtT 2 1 1 10 t) ∧ InvT 569154787
  569126810623263254 569128867909688315 ∧
    ((20159662965 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((569154787 : ℕ) : ℝ) ∧ Real.log
      ((569154787 : ℕ) : ℝ) ≤ ((20159663013 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1764
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1765 568741868 568713000991736789 568715057599436898 20158937206 20158937255 569154787
      569126810623263254 569128867909688315 20159662965 20159663013 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1765)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 568741868 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1766 : (∀ t : ℝ, 1000000 ≤ t → t < 569569414 → RtT 2 1 1 10 t) ∧ InvT 569569414
  569541159348011759 569543217315553658 ∧
    ((20160391195 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((569569414 : ℕ) : ℝ) ∧ Real.log
      ((569569414 : ℕ) : ℝ) ≤ ((20160391244 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1765
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1766 569154787 569126810623263254 569128867909688315 20159662965 20159663013 569569414
      569541159348011759 569543217315553658 20160391195 20160391244 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1766)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 569154787 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1767 : (∀ t : ℝ, 1000000 ≤ t → t < 569984843 → RtT 2 1 1 10 t) ∧ InvT 569984843
  569953224701306549 569955283319829974 ∧
    ((20161120303 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((569984843 : ℕ) : ℝ) ∧ Real.log
      ((569984843 : ℕ) : ℝ) ≤ ((20161120352 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1766
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1767 569569414 569541159348011759 569543217315553658 20160391195 20160391244 569984843
      569953224701306549 569955283319829974 20161120303 20161120352 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1767)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 569569414 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1768 : (∀ t : ℝ, 1000000 ≤ t → t < 570400549 → RtT 2 1 1 10 t) ∧ InvT 570400549
  570369438047203945 570371497293716971 ∧
    ((20161849364 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((570400549 : ℕ) : ℝ) ∧ Real.log
      ((570400549 : ℕ) : ℝ) ≤ ((20161849413 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1767
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1768 569984843 569953224701306549 569955283319829974 20161120303 20161120352 570400549
      570369438047203945 570371497293716971 20161849364 20161849413 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1768)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 569984843 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1769 : (∀ t : ℝ, 1000000 ≤ t → t < 570814637 → RtT 2 1 1 10 t) ∧ InvT 570814637
  570783186504478148 570785246347517207 ∧
    ((20162575061 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((570814637 : ℕ) : ℝ) ∧ Real.log
      ((570814637 : ℕ) : ℝ) ≤ ((20162575111 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1768
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1769 570400549 570369438047203945 570371497293716971 20161849364 20161849413 570814637
      570783186504478148 570785246347517207 20162575061 20162575111 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1769)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 570400549 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1770 : (∀ t : ℝ, 1000000 ≤ t → t < 571221279 → RtT 2 1 1 10 t) ∧ InvT 571221279
  571189993521683111 571192053940164021 ∧
    ((20163287195 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((571221279 : ℕ) : ℝ) ∧ Real.log
      ((571221279 : ℕ) : ℝ) ≤ ((20163287244 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1769
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1770 570814637 570783186504478148 570785246347517207 20162575061 20162575111 571221279
      571189993521683111 571192053940164021 20163287195 20163287244 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1770)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 570814637 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1771 : (∀ t : ℝ, 1000000 ≤ t → t < 571630234 → RtT 2 1 1 10 t) ∧ InvT 571630234
  571598226416955667 571600287393432332 ∧
    ((20164002869 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((571630234 : ℕ) : ℝ) ∧ Real.log
      ((571630234 : ℕ) : ℝ) ≤ ((20164002922 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1770
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1771 571221279 571189993521683111 571192053940164021 20163287195 20163287244 571630234
      571598226416955667 571600287393432332 20164002869 20164002922 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1771)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 571221279 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1772 : (∀ t : ℝ, 1000000 ≤ t → t < 572044306 → RtT 2 1 1 10 t) ∧ InvT 572044306
  572011615761447768 572013677309913954 ∧
    ((20164726980 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((572044306 : ℕ) : ℝ) ∧ Real.log
      ((572044306 : ℕ) : ℝ) ≤ ((20164727029 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1771
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1772 571630234 571598226416955667 571600287393432332 20164002869 20164002922 572044306
      572011615761447768 572013677309913954 20164726980 20164727029 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1772)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 571630234 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1773 : (∀ t : ℝ, 1000000 ≤ t → t < 572455649 → RtT 2 1 1 10 t) ∧ InvT 572455649
  572425120750482108 572427182868538075 ∧
    ((20165445796 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((572455649 : ℕ) : ℝ) ∧ Real.log
      ((572455649 : ℕ) : ℝ) ≤ ((20165445845 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1772
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1773 572044306 572011615761447768 572013677309913954 20164726980 20164727029 572455649
      572425120750482108 572427182868538075 20165445796 20165445845 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1773)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 572044306 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1774 : (∀ t : ℝ, 1000000 ≤ t → t < 572856844 → RtT 2 1 1 10 t) ∧ InvT 572856844
  572826823110193166 572828885835874521 ∧
    ((20166146385 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((572856844 : ℕ) : ℝ) ∧ Real.log
      ((572856844 : ℕ) : ℝ) ≤ ((20166146432 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1773
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1774 572455649 572425120750482108 572427182868538075 20165445796 20165445845 572856844
      572826823110193166 572828885835874521 20166146385 20166146432 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1774)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 572455649 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1775 : (∀ t : ℝ, 1000000 ≤ t → t < 573263316 → RtT 2 1 1 10 t) ∧ InvT 573263316
  573233802972067110 573235866320811070 ∧
    ((20166855683 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((573263316 : ℕ) : ℝ) ∧ Real.log
      ((573263316 : ℕ) : ℝ) ≤ ((20166855732 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1774
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1775 572856844 572826823110193166 572828885835874521 20166146385 20166146432 573263316
      573233802972067110 573235866320811070 20166855683 20166855732 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1775)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 572856844 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1776 : (∀ t : ℝ, 1000000 ≤ t → t < 573673331 → RtT 2 1 1 10 t) ∧ InvT 573673331
  573644326432429556 573646390443706925 ∧
    ((20167570659 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((573673331 : ℕ) : ℝ) ∧ Real.log
      ((573673331 : ℕ) : ℝ) ≤ ((20167570706 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1775
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1776 573263316 573233802972067110 573235866320811070 20166855683 20166855732 573673331
      573644326432429556 573646390443706925 20167570659 20167570706 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1776)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 573263316 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1777 : (∀ t : ℝ, 1000000 ≤ t → t < 574087657 → RtT 2 1 1 10 t) ∧ InvT 574087657
  574057829187916582 574059893872702088 ∧
    ((20168292633 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((574087657 : ℕ) : ℝ) ∧ Real.log
      ((574087657 : ℕ) : ℝ) ≤ ((20168292681 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1776
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1777 573673331 573644326432429556 573646390443706925 20167570659 20167570706 574087657
      574057829187916582 574059893872702088 20168292633 20168292681 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1777)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 573673331 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1778 : (∀ t : ℝ, 1000000 ≤ t → t < 574495201 → RtT 2 1 1 10 t) ∧ InvT 574495201
  574464085934553426 574466151242044652 ∧
    ((20169002280 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((574495201 : ℕ) : ℝ) ∧ Real.log
      ((574495201 : ℕ) : ℝ) ≤ ((20169002327 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1777
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1778 574087657 574057829187916582 574059893872702088 20168292633 20168292681 574495201
      574464085934553426 574466151242044652 20169002280 20169002327 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1778)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 574087657 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1779 : (∀ t : ℝ, 1000000 ≤ t → t < 574907560 → RtT 2 1 1 10 t) ∧ InvT 574907560
  574877335705282572 574879401602515069 ∧
    ((20169719793 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((574907560 : ℕ) : ℝ) ∧ Real.log
      ((574907560 : ℕ) : ℝ) ≤ ((20169719846 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1778
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1779 574495201 574464085934553426 574466151242044652 20169002280 20169002327 574907560
      574877335705282572 574879401602515069 20169719793 20169719846 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1779)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 574495201 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1780 : (∀ t : ℝ, 1000000 ≤ t → t < 575319973 → RtT 2 1 1 10 t) ∧ InvT 575319973
  575289127689812392 575291194224311679 ∧
    ((20170436895 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((575319973 : ℕ) : ℝ) ∧ Real.log
      ((575319973 : ℕ) : ℝ) ≤ ((20170436943 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1779
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1780 574907560 574877335705282572 574879401602515069 20169719793 20169719846 575319973
      575289127689812392 575291194224311679 20170436895 20170436943 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1780)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 574907560 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1781 : (∀ t : ℝ, 1000000 ≤ t → t < 575724030 → RtT 2 1 1 10 t) ∧ InvT 575724030
  575693128080226907 575695195226785982 ∧
    ((20171138967 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((575724030 : ℕ) : ℝ) ∧ Real.log
      ((575724030 : ℕ) : ℝ) ≤ ((20171139014 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1780
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1781 575319973 575289127689812392 575291194224311679 20170436895 20170436943 575724030
      575693128080226907 575695195226785982 20171138967 20171139014 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1781)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 575319973 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1782 : (∀ t : ℝ, 1000000 ≤ t → t < 576128202 → RtT 2 1 1 10 t) ∧ InvT 576128202
  576096133974098217 576098201705477147 ∧
    ((20171840741 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((576128202 : ℕ) : ℝ) ∧ Real.log
      ((576128202 : ℕ) : ℝ) ≤ ((20171840790 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1781
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1782 575724030 575693128080226907 575695195226785982 20171138967 20171139014 576128202
      576096133974098217 576098201705477147 20171840741 20171840790 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1782)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 575724030 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1783 : (∀ t : ℝ, 1000000 ≤ t → t < 576532711 → RtT 2 1 1 10 t) ∧ InvT 576532711
  576501614925382339 576503683221919969 ∧
    ((20172542613 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((576532711 : ℕ) : ℝ) ∧ Real.log
      ((576532711 : ℕ) : ℝ) ≤ ((20172542659 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1782
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1783 576128202 576096133974098217 576098201705477147 20171840741 20171840790 576532711
      576501614925382339 576503683221919969 20172542613 20172542659 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1783)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 576128202 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1784 : (∀ t : ℝ, 1000000 ≤ t → t < 576941410 → RtT 2 1 1 10 t) ∧ InvT 576941410
  576911568171583015 576913637124671241 ∧
    ((20173251251 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((576941410 : ℕ) : ℝ) ∧ Real.log
      ((576941410 : ℕ) : ℝ) ≤ ((20173251300 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1783
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1784 576532711 576501614925382339 576503683221919969 20172542613 20172542659 576941410
      576911568171583015 576913637124671241 20173251251 20173251300 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1784)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 576532711 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1785 : (∀ t : ℝ, 1000000 ≤ t → t < 577348872 → RtT 2 1 1 10 t) ∧ InvT 577348872
  577318953600045956 577321023201942718 ∧
    ((20173957249 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((577348872 : ℕ) : ℝ) ∧ Real.log
      ((577348872 : ℕ) : ℝ) ≤ ((20173957296 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1784
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1785 576941410 576911568171583015 576913637124671241 20173251251 20173251300 577348872
      577318953600045956 577321023201942718 20173957249 20173957296 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1785)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 576941410 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1786 : (∀ t : ℝ, 1000000 ≤ t → t < 577753645 → RtT 2 1 1 10 t) ∧ InvT 577753645
  577724658614046537 577726728857387522 ∧
    ((20174658090 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((577753645 : ℕ) : ℝ) ∧ Real.log
      ((577753645 : ℕ) : ℝ) ≤ ((20174658137 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1785
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1786 577348872 577318953600045956 577321023201942718 20173957249 20173957296 577753645
      577724658614046537 577726728857387522 20174658090 20174658137 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1786)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 577348872 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1787 : (∀ t : ℝ, 1000000 ≤ t → t < 578156314 → RtT 2 1 1 10 t) ∧ InvT 578156314
  578124183967627356 578126254813304835 ∧
    ((20175354808 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((578156314 : ℕ) : ℝ) ∧ Real.log
      ((578156314 : ℕ) : ℝ) ≤ ((20175354854 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1786
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1787 577753645 577724658614046537 577726728857387522 20174658090 20174658137 578156314
      578124183967627356 578126254813304835 20175354808 20175354854 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1787)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 577753645 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1788 : (∀ t : ℝ, 1000000 ≤ t → t < 578562003 → RtT 2 1 1 10 t) ∧ InvT 578562003
  578532620628073025 578534692093060250 ∧
    ((20176056254 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((578562003 : ℕ) : ℝ) ∧ Real.log
      ((578562003 : ℕ) : ℝ) ≤ ((20176056301 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1787
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1788 578156314 578124183967627356 578126254813304835 20175354808 20175354854 578562003
      578532620628073025 578534692093060250 20176056254 20176056301 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1788)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 578156314 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1789 : (∀ t : ℝ, 1000000 ≤ t → t < 578969986 → RtT 2 1 1 10 t) ∧ InvT 578969986
  578938267050891135 578940339107884473 ∧
    ((20176761175 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((578969986 : ℕ) : ℝ) ∧ Real.log
      ((578969986 : ℕ) : ℝ) ≤ ((20176761224 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1788
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1789 578562003 578532620628073025 578534692093060250 20176056254 20176056301 578969986
      578938267050891135 578940339107884473 20176761175 20176761224 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1789)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 578562003 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1790 : (∀ t : ℝ, 1000000 ≤ t → t < 579378205 → RtT 2 1 1 10 t) ∧ InvT 579378205
  579350142209188363 579352214868281555 ∧
    ((20177466002 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((579378205 : ℕ) : ℝ) ∧ Real.log
      ((579378205 : ℕ) : ℝ) ≤ ((20177466052 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1789
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1790 578969986 578938267050891135 578940339107884473 20176761175 20176761224 579378205
      579350142209188363 579352214868281555 20177466002 20177466052 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1790)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 578969986 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1791 : (∀ t : ℝ, 1000000 ≤ t → t < 579788154 → RtT 2 1 1 10 t) ∧ InvT 579788154
  579758177725016474 579760251066843684 ∧
    ((20178173319 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((579788154 : ℕ) : ℝ) ∧ Real.log
      ((579788154 : ℕ) : ℝ) ≤ ((20178173366 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1790
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1791 579378205 579350142209188363 579352214868281555 20177466002 20177466052 579788154
      579758177725016474 579760251066843684 20178173319 20178173366 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1791)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 579378205 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1792 : (∀ t : ℝ, 1000000 ≤ t → t < 580189964 → RtT 2 1 1 10 t) ∧ InvT 580189964
  580159346548750621 580161420518124268 ∧
    ((20178866109 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((580189964 : ℕ) : ℝ) ∧ Real.log
      ((580189964 : ℕ) : ℝ) ≤ ((20178866155 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1791
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1792 579788154 579758177725016474 579760251066843684 20178173319 20178173366 580189964
      580159346548750621 580161420518124268 20178866109 20178866155 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1792)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 579788154 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1793 : (∀ t : ℝ, 1000000 ≤ t → t < 580596409 → RtT 2 1 1 10 t) ∧ InvT 580596409
  580566562793068812 580568637405726272 ∧
    ((20179566403 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((580596409 : ℕ) : ℝ) ∧ Real.log
      ((580596409 : ℕ) : ℝ) ≤ ((20179566449 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1792
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1793 580189964 580159346548750621 580161420518124268 20178866109 20178866155 580596409
      580566562793068812 580568637405726272 20179566403 20179566449 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1793)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 580189964 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1794 : (∀ t : ℝ, 1000000 ≤ t → t < 581000064 → RtT 2 1 1 10 t) ∧ InvT 581000064
  580970786296800112 580972861573205870 ∧
    ((20180261402 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((581000064 : ℕ) : ℝ) ∧ Real.log
      ((581000064 : ℕ) : ℝ) ≤ ((20180261449 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1793
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1794 580596409 580566562793068812 580568637405726272 20179566403 20179566449 581000064
      580970786296800112 580972861573205870 20180261402 20180261449 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1794)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 580596409 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1795 : (∀ t : ℝ, 1000000 ≤ t → t < 581413278 → RtT 2 1 1 10 t) ∧ InvT 581413278
  581382026633120731 581384102514275891 ∧
    ((20180972362 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((581413278 : ℕ) : ℝ) ∧ Real.log
      ((581413278 : ℕ) : ℝ) ≤ ((20180972406 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1794
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1795 581000064 580970786296800112 580972861573205870 20180261402 20180261449 581413278
      581382026633120731 581384102514275891 20180972362 20180972406 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1795)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 581000064 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1796 : (∀ t : ℝ, 1000000 ≤ t → t < 581822148 → RtT 2 1 1 10 t) ∧ InvT 581822148
  581793483122754709 581795559658165667 ∧
    ((20181675349 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((581822148 : ℕ) : ℝ) ∧ Real.log
      ((581822148 : ℕ) : ℝ) ≤ ((20181675394 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1795
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1796 581413278 581382026633120731 581384102514275891 20180972362 20180972406 581822148
      581793483122754709 581795559658165667 20181675349 20181675394 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1796)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 581413278 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1797 : (∀ t : ℝ, 1000000 ≤ t → t < 582226975 → RtT 2 1 1 10 t) ∧ InvT 582226975
  582195811478220699 582197888618391556 ∧
    ((20182370898 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((582226975 : ℕ) : ℝ) ∧ Real.log
      ((582226975 : ℕ) : ℝ) ≤ ((20182370944 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1796
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1797 581822148 581793483122754709 581795559658165667 20181675349 20181675394 582226975
      582195811478220699 582197888618391556 20182370898 20182370944 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1797)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 581822148 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1798 : (∀ t : ℝ, 1000000 ≤ t → t < 582637971 → RtT 2 1 1 10 t) ∧ InvT 582637971
  582609920271331023 582611998070775746 ∧
    ((20183076552 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((582637971 : ℕ) : ℝ) ∧ Real.log
      ((582637971 : ℕ) : ℝ) ≤ ((20183076601 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1797
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1798 582226975 582195811478220699 582197888618391556 20182370898 20182370944 582637971
      582609920271331023 582611998070775746 20183076552 20183076601 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1798)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 582226975 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1799 : (∀ t : ℝ, 1000000 ≤ t → t < 583058247 → RtT 2 1 1 10 t) ∧ InvT 583058247
  583031168452405540 583033246970036186 ∧
    ((20183797627 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((583058247 : ℕ) : ℝ) ∧ Real.log
      ((583058247 : ℕ) : ℝ) ≤ ((20183797673 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1798
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1799 582637971 582609920271331023 582611998070775746 20183076552 20183076601 583058247
      583031168452405540 583033246970036186 20183797627 20183797673 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1799)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 582637971 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
