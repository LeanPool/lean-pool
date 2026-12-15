/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1800
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1805
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1810
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1815
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1820
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1825
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1830
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1835
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1840
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1845
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1850
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1855
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1860
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1865
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1870
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1875
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1880
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1885
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1890
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1895
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1900
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1905
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1910
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch1915
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage14

/-! Sieve estimates for checkpoints 1800 through 1919. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg1800 : (∀ t : ℝ, 1000000 ≤ t → t < 583476640 → RtT 2 1 1 10 t) ∧ InvT 583476640
  583450534322410067 583452613586321762 ∧
    ((20184514951 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((583476640 : ℕ) : ℝ) ∧ Real.log
      ((583476640 : ℕ) : ℝ) ≤ ((20184514998 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1799
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1800 583058247 583031168452405540 583033246970036186 20183797627 20183797673 583476640
      583450534322410067 583452613586321762 20184514951 20184514998 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1800)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 583058247 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1801 : (∀ t : ℝ, 1000000 ≤ t → t < 583890305 → RtT 2 1 1 10 t) ∧ InvT 583890305
  583864444826712383 583866524898586241 ∧
    ((20185223667 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((583890305 : ℕ) : ℝ) ∧ Real.log
      ((583890305 : ℕ) : ℝ) ≤ ((20185223713 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1800
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1801 583476640 583450534322410067 583452613586321762 20184514951 20184514998 583890305
      583864444826712383 583866524898586241 20185223667 20185223713 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1801)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 583476640 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1802 : (∀ t : ℝ, 1000000 ≤ t → t < 584299684 → RtT 2 1 1 10 t) ∧ InvT 584299684
  584271345248894967 584273426065733732 ∧
    ((20185924543 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((584299684 : ℕ) : ℝ) ∧ Real.log
      ((584299684 : ℕ) : ℝ) ≤ ((20185924590 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1801
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1802 583890305 583864444826712383 583866524898586241 20185223667 20185223713 584299684
      584271345248894967 584273426065733732 20185924543 20185924590 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1802)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 583890305 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1803 : (∀ t : ℝ, 1000000 ≤ t → t < 584710673 → RtT 2 1 1 10 t) ∧ InvT 584710673
  584682256759597980 584684338258582576 ∧
    ((20186627681 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((584710673 : ℕ) : ℝ) ∧ Real.log
      ((584710673 : ℕ) : ℝ) ≤ ((20186627727 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1802
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1803 584299684 584271345248894967 584273426065733732 20185924543 20185924590 584710673
      584682256759597980 584684338258582576 20186627681 20186627727 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1803)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 584299684 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1804 : (∀ t : ℝ, 1000000 ≤ t → t < 585114468 → RtT 2 1 1 10 t) ∧ InvT 585114468
  585085450854454456 585087533011625699 ∧
    ((20187318035 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((585114468 : ℕ) : ℝ) ∧ Real.log
      ((585114468 : ℕ) : ℝ) ≤ ((20187318081 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1803
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1804 584710673 584682256759597980 584684338258582576 20186627681 20186627727 585114468
      585085450854454456 585087533011625699 20187318035 20187318081 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1804)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 584710673 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1805 : (∀ t : ℝ, 1000000 ≤ t → t < 585521730 → RtT 2 1 1 10 t) ∧ InvT 585521730
  585492494470076455 585494577265870446 ∧
    ((20188013830 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((585521730 : ℕ) : ℝ) ∧ Real.log
      ((585521730 : ℕ) : ℝ) ≤ ((20188013878 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1804
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1805 585114468 585085450854454456 585087533011625699 20187318035 20187318081 585521730
      585492494470076455 585494577265870446 20188013830 20188013878 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1805)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 585114468 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1806 : (∀ t : ℝ, 1000000 ≤ t → t < 585934699 → RtT 2 1 1 10 t) ∧ InvT 585934699
  585904679972498325 585906763455172506 ∧
    ((20188718884 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((585934699 : ℕ) : ℝ) ∧ Real.log
      ((585934699 : ℕ) : ℝ) ≤ ((20188718931 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1805
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1806 585521730 585492494470076455 585494577265870446 20188013830 20188013878 585934699
      585904679972498325 585906763455172506 20188718884 20188718931 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1806)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 585521730 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1807 : (∀ t : ℝ, 1000000 ≤ t → t < 586343140 → RtT 2 1 1 10 t) ∧ InvT 586343140
  586312902663205154 586314986734523412 ∧
    ((20189415715 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((586343140 : ℕ) : ℝ) ∧ Real.log
      ((586343140 : ℕ) : ℝ) ≤ ((20189415763 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1806
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1807 585934699 585904679972498325 585906763455172506 20188718884 20188718931 586343140
      586312902663205154 586314986734523412 20189415715 20189415763 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1807)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 585934699 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1808 : (∀ t : ℝ, 1000000 ≤ t → t < 586752847 → RtT 2 1 1 10 t) ∧ InvT 586752847
  586723299731453033 586725384421520410 ∧
    ((20190114221 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((586752847 : ℕ) : ℝ) ∧ Real.log
      ((586752847 : ℕ) : ℝ) ≤ ((20190114270 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1807
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1808 586343140 586312902663205154 586314986734523412 20189415715 20189415763 586752847
      586723299731453033 586725384421520410 20190114221 20190114270 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1808)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 586343140 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1809 : (∀ t : ℝ, 1000000 ≤ t → t < 587169796 → RtT 2 1 1 10 t) ∧ InvT 587169796
  587139344238103404 587141429565570207 ∧
    ((20190824572 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((587169796 : ℕ) : ℝ) ∧ Real.log
      ((587169796 : ℕ) : ℝ) ≤ ((20190824621 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1808
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1809 586752847 586723299731453033 586725384421520410 20190114221 20190114270 587169796
      587139344238103404 587141429565570207 20190824572 20190824621 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1809)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 586752847 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1810 : (∀ t : ℝ, 1000000 ≤ t → t < 587580076 → RtT 2 1 1 10 t) ∧ InvT 587580076
  587550193949322934 587552279896156619 ∧
    ((20191523072 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((587580076 : ℕ) : ℝ) ∧ Real.log
      ((587580076 : ℕ) : ℝ) ≤ ((20191523120 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1809
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1810 587169796 587139344238103404 587141429565570207 20190824572 20190824621 587580076
      587550193949322934 587552279896156619 20191523072 20191523120 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1810)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 587169796 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1811 : (∀ t : ℝ, 1000000 ≤ t → t < 587988574 → RtT 2 1 1 10 t) ∧ InvT 587988574
  587957443491052753 587959530048055885 ∧
    ((20192218049 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((587988574 : ℕ) : ℝ) ∧ Real.log
      ((587988574 : ℕ) : ℝ) ≤ ((20192218096 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1810
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1811 587580076 587550193949322934 587552279896156619 20191523072 20191523120 587988574
      587957443491052753 587959530048055885 20192218049 20192218096 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1811)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 587580076 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1812 : (∀ t : ℝ, 1000000 ≤ t → t < 588397247 → RtT 2 1 1 10 t) ∧ InvT 588397247
  588364666721090838 588366753818630492 ∧
    ((20192912843 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((588397247 : ℕ) : ℝ) ∧ Real.log
      ((588397247 : ℕ) : ℝ) ≤ ((20192912891 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1811
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1812 587988574 587957443491052753 587959530048055885 20192218049 20192218096 588397247
      588364666721090838 588366753818630492 20192912843 20192912891 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1812)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 587988574 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1813 : (∀ t : ℝ, 1000000 ≤ t → t < 588798826 → RtT 2 1 1 10 t) ∧ InvT 588798826
  588763584219329033 588765671801959437 ∧
    ((20193595109 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((588798826 : ℕ) : ℝ) ∧ Real.log
      ((588798826 : ℕ) : ℝ) ≤ ((20193595154 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1812
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1813 588397247 588364666721090838 588366753818630492 20192912843 20192912891 588798826
      588763584219329033 588765671801959437 20193595109 20193595154 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1813)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 588397247 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1814 : (∀ t : ℝ, 1000000 ≤ t → t < 589199045 → RtT 2 1 1 10 t) ∧ InvT 589199045
  589167240533152170 589169328621782792 ∧
    ((20194274599 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((589199045 : ℕ) : ℝ) ∧ Real.log
      ((589199045 : ℕ) : ℝ) ≤ ((20194274645 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1813
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1814 588798826 588763584219329033 588765671801959437 20193595109 20193595154 589199045
      589167240533152170 589169328621782792 20194274599 20194274645 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1814)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 588798826 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1815 : (∀ t : ℝ, 1000000 ≤ t → t < 589610910 → RtT 2 1 1 10 t) ∧ InvT 589610910
  589579553868035732 589581642551648210 ∧
    ((20194973382 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((589610910 : ℕ) : ℝ) ∧ Real.log
      ((589610910 : ℕ) : ℝ) ≤ ((20194973428 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1814
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1815 589199045 589167240533152170 589169328621782792 20194274599 20194274645 589610910
      589579553868035732 589581642551648210 20194973382 20194973428 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1815)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 589199045 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1816 : (∀ t : ℝ, 1000000 ≤ t → t < 590025617 → RtT 2 1 1 10 t) ∧ InvT 590025617
  589996465847113987 589998555164102726 ∧
    ((20195676488 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((590025617 : ℕ) : ℝ) ∧ Real.log
      ((590025617 : ℕ) : ℝ) ≤ ((20195676536 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1815
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1816 589610910 589579553868035732 589581642551648210 20194973382 20194973428 590025617
      589996465847113987 589998555164102726 20195676488 20195676536 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1816)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 589610910 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1817 : (∀ t : ℝ, 1000000 ≤ t → t < 590440662 → RtT 2 1 1 10 t) ∧ InvT 590440662
  590410988960306547 590413078965450104 ∧
    ((20196379677 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((590440662 : ℕ) : ℝ) ∧ Real.log
      ((590440662 : ℕ) : ℝ) ≤ ((20196379725 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1816
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1817 590025617 589996465847113987 589998555164102726 20195676488 20195676536 590440662
      590410988960306547 590413078965450104 20196379677 20196379725 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1817)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 590025617 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1818 : (∀ t : ℝ, 1000000 ≤ t → t < 590847682 → RtT 2 1 1 10 t) ∧ InvT 590847682
  590819426940470363 590821517643609298 ∧
    ((20197068789 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((590847682 : ℕ) : ℝ) ∧ Real.log
      ((590847682 : ℕ) : ℝ) ≤ ((20197068836 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1817
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1818 590440662 590410988960306547 590413078965450104 20196379677 20196379725 590847682
      590819426940470363 590821517643609298 20197068789 20197068836 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1818)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 590440662 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1819 : (∀ t : ℝ, 1000000 ≤ t → t < 591251686 → RtT 2 1 1 10 t) ∧ InvT 591251686
  591226283171051053 591228374640515226 ∧
    ((20197752326 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((591251686 : ℕ) : ℝ) ∧ Real.log
      ((591251686 : ℕ) : ℝ) ≤ ((20197752372 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1818
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1819 590847682 590819426940470363 590821517643609298 20197068789 20197068836 591251686
      591226283171051053 591228374640515226 20197752326 20197752372 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1819)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 590847682 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1820 : (∀ t : ℝ, 1000000 ≤ t → t < 591669984 → RtT 2 1 1 10 t) ∧ InvT 591669984
  591645130896460022 591647223181293288 ∧
    ((20198459555 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((591669984 : ℕ) : ℝ) ∧ Real.log
      ((591669984 : ℕ) : ℝ) ≤ ((20198459602 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1819
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1820 591251686 591226283171051053 591228374640515226 20197752326 20197752372 591669984
      591645130896460022 591647223181293288 20198459555 20198459602 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1820)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 591251686 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1821 : (∀ t : ℝ, 1000000 ≤ t → t < 592074172 → RtT 2 1 1 10 t) ∧ InvT 592074172
  592050035634366744 592052128725056340 ∧
    ((20199142452 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((592074172 : ℕ) : ℝ) ∧ Real.log
      ((592074172 : ℕ) : ℝ) ≤ ((20199142496 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1820
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1821 591669984 591645130896460022 591647223181293288 20198459555 20198459602 592074172
      592050035634366744 592052128725056340 20199142452 20199142496 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1821)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 591669984 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1822 : (∀ t : ℝ, 1000000 ≤ t → t < 592476276 → RtT 2 1 1 10 t) ∧ InvT 592476276
  592453035091316192 592455128979441212 ∧
    ((20199821368 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((592476276 : ℕ) : ℝ) ∧ Real.log
      ((592476276 : ℕ) : ℝ) ≤ ((20199821411 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1821
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1822 592074172 592050035634366744 592052128725056340 20199142452 20199142496 592476276
      592453035091316192 592455128979441212 20199821368 20199821411 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1822)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 592074172 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1823 : (∀ t : ℝ, 1000000 ≤ t → t < 592878909 → RtT 2 1 1 10 t) ∧ InvT 592878909
  592853260496892721 592855355177456706 ∧
    ((20200500712 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((592878909 : ℕ) : ℝ) ∧ Real.log
      ((592878909 : ℕ) : ℝ) ≤ ((20200500759 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1822
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1823 592476276 592453035091316192 592455128979441212 20199821368 20199821411 592878909
      592853260496892721 592855355177456706 20200500712 20200500759 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1823)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 592476276 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1824 : (∀ t : ℝ, 1000000 ≤ t → t < 593279991 → RtT 2 1 1 10 t) ∧ InvT 593279991
  593250731798941301 593252827221524281 ∧
    ((20201176982 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((593279991 : ℕ) : ℝ) ∧ Real.log
      ((593279991 : ℕ) : ℝ) ≤ ((20201177031 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1823
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1824 592878909 592853260496892721 592855355177456706 20200500712 20200500759 593279991
      593250731798941301 593252827221524281 20201176982 20201177031 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1824)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 592878909 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1825 : (∀ t : ℝ, 1000000 ≤ t → t < 593685148 → RtT 2 1 1 10 t) ∧ InvT 593685148
  593656862768797135 593658958878803215 ∧
    ((20201859660 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((593685148 : ℕ) : ℝ) ∧ Real.log
      ((593685148 : ℕ) : ℝ) ≤ ((20201859706 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1824
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1825 593279991 593250731798941301 593252827221524281 20201176982 20201177031 593685148
      593656862768797135 593658958878803215 20201859660 20201859706 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1825)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 593279991 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1826 : (∀ t : ℝ, 1000000 ≤ t → t < 594089854 → RtT 2 1 1 10 t) ∧ InvT 594089854
  594065249913835120 594067346752422667 ∧
    ((20202541112 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((594089854 : ℕ) : ℝ) ∧ Real.log
      ((594089854 : ℕ) : ℝ) ≤ ((20202541160 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1825
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1826 593685148 593656862768797135 593658958878803215 20201859660 20201859706 594089854
      594065249913835120 594067346752422667 20202541112 20202541160 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1826)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 593685148 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1827 : (∀ t : ℝ, 1000000 ≤ t → t < 594495705 → RtT 2 1 1 10 t) ∧ InvT 594495705
  594470640553149034 594472738198416806 ∧
    ((20203224027 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((594495705 : ℕ) : ℝ) ∧ Real.log
      ((594495705 : ℕ) : ℝ) ≤ ((20203224074 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1826
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1827 594089854 594065249913835120 594067346752422667 20202541112 20202541160 594495705
      594470640553149034 594472738198416806 20203224027 20203224074 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1827)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 594089854 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1828 : (∀ t : ℝ, 1000000 ≤ t → t < 594900014 → RtT 2 1 1 10 t) ∧ InvT 594900014
  594875216523368650 594877314970050433 ∧
    ((20203903882 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((594900014 : ℕ) : ℝ) ∧ Real.log
      ((594900014 : ℕ) : ℝ) ≤ ((20203903929 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1827
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1828 594495705 594470640553149034 594472738198416806 20203224027 20203224074 594900014
      594875216523368650 594877314970050433 20203903882 20203903929 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1828)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 594495705 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1829 : (∀ t : ℝ, 1000000 ≤ t → t < 595301872 → RtT 2 1 1 10 t) ∧ InvT 595301872
  595277745252900219 595279844491760773 ∧
    ((20204579160 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((595301872 : ℕ) : ℝ) ∧ Real.log
      ((595301872 : ℕ) : ℝ) ≤ ((20204579206 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1828
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1829 594900014 594875216523368650 594877314970050433 20203903882 20203903929 595301872
      595277745252900219 595279844491760773 20204579160 20204579206 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1829)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 594900014 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1830 : (∀ t : ℝ, 1000000 ≤ t → t < 595707388 → RtT 2 1 1 10 t) ∧ InvT 595707388
  595684530502269807 595686630548241525 ∧
    ((20205260120 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((595707388 : ℕ) : ℝ) ∧ Real.log
      ((595707388 : ℕ) : ℝ) ≤ ((20205260167 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1829
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1830 595301872 595277745252900219 595279844491760773 20204579160 20204579206 595707388
      595684530502269807 595686630548241525 20205260120 20205260167 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1830)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 595301872 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1831 : (∀ t : ℝ, 1000000 ≤ t → t < 596111440 → RtT 2 1 1 10 t) ∧ InvT 596111440
  596091814398752453 596093915165962697 ∧
    ((20205938165 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((596111440 : ℕ) : ℝ) ∧ Real.log
      ((596111440 : ℕ) : ℝ) ≤ ((20205938212 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1830
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1831 595707388 595684530502269807 595686630548241525 20205260120 20205260167 596111440
      596091814398752453 596093915165962697 20205938165 20205938212 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1831)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 595707388 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1832 : (∀ t : ℝ, 1000000 ≤ t → t < 596513310 → RtT 2 1 1 10 t) ∧ InvT 596513310
  596494949469517613 596497050877668924 ∧
    ((20206612090 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((596513310 : ℕ) : ℝ) ∧ Real.log
      ((596513310 : ℕ) : ℝ) ≤ ((20206612137 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1831
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1832 596111440 596091814398752453 596093915165962697 20205938165 20205938212 596513310
      596494949469517613 596497050877668924 20206612090 20206612137 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1832)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 596111440 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1833 : (∀ t : ℝ, 1000000 ≤ t → t < 596915200 → RtT 2 1 1 10 t) ∧ InvT 596915200
  596896804757709843 596898906804261733 ∧
    ((20207285594 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((596915200 : ℕ) : ℝ) ∧ Real.log
      ((596915200 : ℕ) : ℝ) ≤ ((20207285639 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1832
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1833 596513310 596494949469517613 596497050877668924 20206612090 20206612137 596915200
      596896804757709843 596898906804261733 20207285594 20207285639 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1833)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 596513310 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1834 : (∀ t : ℝ, 1000000 ≤ t → t < 597317812 → RtT 2 1 1 10 t) ∧ InvT 597317812
  597300653800186795 597302756460077831 ∧
    ((20207959854 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((597317812 : ℕ) : ℝ) ∧ Real.log
      ((597317812 : ℕ) : ℝ) ≤ ((20207959901 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1833
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1834 596915200 596896804757709843 596898906804261733 20207285594 20207285639 597317812
      597300653800186795 597302756460077831 20207959854 20207959901 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1834)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 596915200 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1835 : (∀ t : ℝ, 1000000 ≤ t → t < 597733398 → RtT 2 1 1 10 t) ∧ InvT 597733398
  597712539203215775 597714642541345639 ∧
    ((20208655367 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((597733398 : ℕ) : ℝ) ∧ Real.log
      ((597733398 : ℕ) : ℝ) ≤ ((20208655414 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1834
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1835 597317812 597300653800186795 597302756460077831 20207959854 20207959901 597733398
      597712539203215775 597714642541345639 20208655367 20208655414 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1835)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 597317812 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1836 : (∀ t : ℝ, 1000000 ≤ t → t < 598137580 → RtT 2 1 1 10 t) ∧ InvT 598137580
  598115829507603546 598117933556291820 ∧
    ((20209331329 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((598137580 : ℕ) : ℝ) ∧ Real.log
      ((598137580 : ℕ) : ℝ) ≤ ((20209331375 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1835
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1836 597733398 597712539203215775 597714642541345639 20208655367 20208655414 598137580
      598115829507603546 598117933556291820 20209331329 20209331375 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1836)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 597733398 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1837 : (∀ t : ℝ, 1000000 ≤ t → t < 598550356 → RtT 2 1 1 10 t) ∧ InvT 598550356
  598526752462224301 598528857290947565 ∧
    ((20210021194 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((598550356 : ℕ) : ℝ) ∧ Real.log
      ((598550356 : ℕ) : ℝ) ≤ ((20210021241 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1836
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1837 598137580 598115829507603546 598117933556291820 20209331329 20209331375 598550356
      598526752462224301 598528857290947565 20210021194 20210021241 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1837)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 598137580 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1838 : (∀ t : ℝ, 1000000 ≤ t → t < 598950640 → RtT 2 1 1 10 t) ∧ InvT 598950640
  598928857301617201 598930962869995805 ∧
    ((20210689727 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((598950640 : ℕ) : ℝ) ∧ Real.log
      ((598950640 : ℕ) : ℝ) ≤ ((20210689773 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1837
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1838 598550356 598526752462224301 598528857290947565 20210021194 20210021241 598950640
      598928857301617201 598930962869995805 20210689727 20210689773 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1838)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 598550356 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1839 : (∀ t : ℝ, 1000000 ≤ t → t < 599363892 → RtT 2 1 1 10 t) ∧ InvT 599363892
  599341485411657868 599343591763735950 ∧
    ((20211379446 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((599363892 : ℕ) : ℝ) ∧ Real.log
      ((599363892 : ℕ) : ℝ) ≤ ((20211379495 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1838
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1839 598950640 598928857301617201 598930962869995805 20210689727 20210689773 599363892
      599341485411657868 599343591763735950 20211379446 20211379495 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1839)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 598950640 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1840 : (∀ t : ℝ, 1000000 ≤ t → t < 599772506 → RtT 2 1 1 10 t) ∧ InvT 599772506
  599748124621055281 599750231780657983 ∧
    ((20212060962 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((599772506 : ℕ) : ℝ) ∧ Real.log
      ((599772506 : ℕ) : ℝ) ≤ ((20212061008 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1839
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1840 599363892 599341485411657868 599343591763735950 20211379446 20211379495 599772506
      599748124621055281 599750231780657983 20212060962 20212061008 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1840)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 599363892 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1841 : (∀ t : ℝ, 1000000 ≤ t → t < 600179856 → RtT 2 1 1 10 t) ∧ InvT 600179856
  600156879630891619 600158987598759582 ∧
    ((20212739904 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((600179856 : ℕ) : ℝ) ∧ Real.log
      ((600179856 : ℕ) : ℝ) ≤ ((20212739952 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1840
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1841 599772506 599748124621055281 599750231780657983 20212060962 20212061008 600179856
      600156879630891619 600158987598759582 20212739904 20212739952 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1841)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 599772506 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1842 : (∀ t : ℝ, 1000000 ≤ t → t < 600591546 → RtT 2 1 1 10 t) ∧ InvT 600591546
  600568882500464789 600570991245442611 ∧
    ((20213425612 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((600591546 : ℕ) : ℝ) ∧ Real.log
      ((600591546 : ℕ) : ℝ) ≤ ((20213425662 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1841
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1842 600179856 600156879630891619 600158987598759582 20212739904 20212739952 600591546
      600568882500464789 600570991245442611 20213425612 20213425662 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1842)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 600179856 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1843 : (∀ t : ℝ, 1000000 ≤ t → t < 600999828 → RtT 2 1 1 10 t) ∧ InvT 600999828
  600978130020298613 600980239530355548 ∧
    ((20214105184 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((600999828 : ℕ) : ℝ) ∧ Real.log
      ((600999828 : ℕ) : ℝ) ≤ ((20214105230 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1842
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1843 600591546 600568882500464789 600570991245442611 20213425612 20213425662 600999828
      600978130020298613 600980239530355548 20214105184 20214105230 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1843)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 600591546 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1844 : (∀ t : ℝ, 1000000 ≤ t → t < 601414156 → RtT 2 1 1 10 t) ∧ InvT 601414156
  601391292781703313 601393403075219304 ∧
    ((20214794344 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((601414156 : ℕ) : ℝ) ∧ Real.log
      ((601414156 : ℕ) : ℝ) ≤ ((20214794392 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1843
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1844 600999828 600978130020298613 600980239530355548 20214105184 20214105230 601414156
      601391292781703313 601393403075219304 20214794344 20214794392 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1844)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 600999828 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1845 : (∀ t : ℝ, 1000000 ≤ t → t < 601825320 → RtT 2 1 1 10 t) ∧ InvT 601825320
  601804307840754906 601806418870347893 ∧
    ((20215477773 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((601825320 : ℕ) : ℝ) ∧ Real.log
      ((601825320 : ℕ) : ℝ) ≤ ((20215477818 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1844
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1845 601414156 601391292781703313 601393403075219304 20214794344 20214794392 601825320
      601804307840754906 601806418870347893 20215477773 20215477818 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1845)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 601414156 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1846 : (∀ t : ℝ, 1000000 ≤ t → t < 602225640 → RtT 2 1 1 10 t) ∧ InvT 602225640
  602203549524349793 602205661284213480 ∧
    ((20216142727 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((602225640 : ℕ) : ℝ) ∧ Real.log
      ((602225640 : ℕ) : ℝ) ≤ ((20216142773 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1845
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1846 601825320 601804307840754906 601806418870347893 20215477773 20215477818 602225640
      602203549524349793 602205661284213480 20216142727 20216142773 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1846)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 601825320 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1847 : (∀ t : ℝ, 1000000 ≤ t → t < 602638612 → RtT 2 1 1 10 t) ∧ InvT 602638612
  602617764726058815 602619877226434474 ∧
    ((20216828236 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((602638612 : ℕ) : ℝ) ∧ Real.log
      ((602638612 : ℕ) : ℝ) ≤ ((20216828281 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1846
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1847 602225640 602203549524349793 602205661284213480 20216142727 20216142773 602638612
      602617764726058815 602619877226434474 20216828236 20216828281 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1847)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 602225640 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1848 : (∀ t : ℝ, 1000000 ≤ t → t < 603046258 → RtT 2 1 1 10 t) ∧ InvT 603046258
  603025645712302210 603027758931400735 ∧
    ((20217504440 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((603046258 : ℕ) : ℝ) ∧ Real.log
      ((603046258 : ℕ) : ℝ) ≤ ((20217504486 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1847
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1848 602638612 602617764726058815 602619877226434474 20216828236 20216828281 603046258
      603025645712302210 603027758931400735 20217504440 20217504486 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1848)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 602638612 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1849 : (∀ t : ℝ, 1000000 ≤ t → t < 603448356 → RtT 2 1 1 10 t) ∧ InvT 603448356
  603429921273294154 603432035159646991 ∧
    ((20218170999 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((603448356 : ℕ) : ℝ) ∧ Real.log
      ((603448356 : ℕ) : ℝ) ≤ ((20218171044 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1848
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1849 603046258 603025645712302210 603027758931400735 20217504440 20217504486 603448356
      603429921273294154 603432035159646991 20218170999 20218171044 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1849)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 603046258 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1850 : (∀ t : ℝ, 1000000 ≤ t → t < 603864682 → RtT 2 1 1 10 t) ∧ InvT 603864682
  603847150265730004 603849264800733483 ∧
    ((20218860672 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((603864682 : ℕ) : ℝ) ∧ Real.log
      ((603864682 : ℕ) : ℝ) ≤ ((20218860720 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1849
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1850 603448356 603429921273294154 603432035159646991 20218170999 20218171044 603864682
      603847150265730004 603849264800733483 20218860672 20218860720 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1850)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 603448356 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1851 : (∀ t : ℝ, 1000000 ≤ t → t < 604279098 → RtT 2 1 1 10 t) ∧ InvT 604279098
  604264171052491518 604266286134649163 ∧
    ((20219546708 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((604279098 : ℕ) : ℝ) ∧ Real.log
      ((604279098 : ℕ) : ℝ) ≤ ((20219546755 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1850
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1851 603864682 603847150265730004 603849264800733483 20218860672 20218860720 604279098
      604264171052491518 604266286134649163 20219546708 20219546755 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1851)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 603864682 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1852 : (∀ t : ℝ, 1000000 ≤ t → t < 604686192 → RtT 2 1 1 10 t) ∧ InvT 604686192
  604671945179971921 604674060731691153 ∧
    ((20220220166 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((604686192 : ℕ) : ℝ) ∧ Real.log
      ((604686192 : ℕ) : ℝ) ≤ ((20220220214 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1851
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1852 604279098 604264171052491518 604266286134649163 20219546708 20219546755 604686192
      604671945179971921 604674060731691153 20220220166 20220220214 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1852)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 604279098 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1853 : (∀ t : ℝ, 1000000 ≤ t → t < 605098470 → RtT 2 1 1 10 t) ∧ InvT 605098470
  605082118991516528 605084235058051021 ∧
    ((20220901738 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((605098470 : ℕ) : ℝ) ∧ Real.log
      ((605098470 : ℕ) : ℝ) ≤ ((20220901786 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1852
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1853 604686192 604671945179971921 604674060731691153 20220220166 20220220214 605098470
      605082118991516528 605084235058051021 20220901738 20220901786 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1853)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 604686192 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1854 : (∀ t : ℝ, 1000000 ≤ t → t < 605505498 → RtT 2 1 1 10 t) ∧ InvT 605505498
  605488747587325108 605490864218234215 ∧
    ((20221574175 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((605505498 : ℕ) : ℝ) ∧ Real.log
      ((605505498 : ℕ) : ℝ) ≤ ((20221574222 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1853
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1854 605098470 605082118991516528 605084235058051021 20220901738 20220901786 605505498
      605488747587325108 605490864218234215 20221574175 20221574222 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1854)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 605098470 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1855 : (∀ t : ℝ, 1000000 ≤ t → t < 605905798 → RtT 2 1 1 10 t) ∧ InvT 605905798
  605885642608666223 605887759859574032 ∧
    ((20222235061 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((605905798 : ℕ) : ℝ) ∧ Real.log
      ((605905798 : ℕ) : ℝ) ≤ ((20222235105 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1854
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1855 605505498 605488747587325108 605490864218234215 20221574175 20221574222 605905798
      605885642608666223 605887759859574032 20222235061 20222235105 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1855)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 605505498 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1856 : (∀ t : ℝ, 1000000 ≤ t → t < 606317428 → RtT 2 1 1 10 t) ∧ InvT 606317428
  606297353649400347 606299471560024833 ∧
    ((20222914196 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((606317428 : ℕ) : ℝ) ∧ Real.log
      ((606317428 : ℕ) : ℝ) ≤ ((20222914241 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1855
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1856 605905798 605885642608666223 605887759859574032 20222235061 20222235105 606317428
      606297353649400347 606299471560024833 20222914196 20222914241 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1856)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 605905798 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1857 : (∀ t : ℝ, 1000000 ≤ t → t < 606734188 → RtT 2 1 1 10 t) ∧ InvT 606734188
  606716055656184556 606718174245474189 ∧
    ((20223601320 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((606734188 : ℕ) : ℝ) ∧ Real.log
      ((606734188 : ℕ) : ℝ) ≤ ((20223601367 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1856
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1857 606317428 606297353649400347 606299471560024833 20222914196 20222914241 606734188
      606716055656184556 606718174245474189 20223601320 20223601367 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1857)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 606317428 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1858 : (∀ t : ℝ, 1000000 ≤ t → t < 607135536 → RtT 2 1 1 10 t) ∧ InvT 607135536
  607116104942630049 607118224155524119 ∧
    ((20224262591 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((607135536 : ℕ) : ℝ) ∧ Real.log
      ((607135536 : ℕ) : ℝ) ≤ ((20224262637 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1857
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1858 606734188 606716055656184556 606718174245474189 20223601320 20223601367 607135536
      607116104942630049 607118224155524119 20224262591 20224262637 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1858)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 606734188 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1859 : (∀ t : ℝ, 1000000 ≤ t → t < 607543162 → RtT 2 1 1 10 t) ∧ InvT 607543162
  607523670711162027 607525790568738689 ∧
    ((20224933757 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((607543162 : ℕ) : ℝ) ∧ Real.log
      ((607543162 : ℕ) : ℝ) ≤ ((20224933802 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1858
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1859 607135536 607116104942630049 607118224155524119 20224262591 20224262637 607543162
      607523670711162027 607525790568738689 20224933757 20224933802 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1859)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 607135536 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1860 : (∀ t : ℝ, 1000000 ≤ t → t < 607956900 → RtT 2 1 1 10 t) ∧ InvT 607956900
  607937621065859034 607939741587528698 ∧
    ((20225614526 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((607956900 : ℕ) : ℝ) ∧ Real.log
      ((607956900 : ℕ) : ℝ) ≤ ((20225614571 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1859
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1860 607543162 607523670711162027 607525790568738689 20224933757 20224933802 607956900
      607937621065859034 607939741587528698 20225614526 20225614571 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1860)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 607543162 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1861 : (∀ t : ℝ, 1000000 ≤ t → t < 608366682 → RtT 2 1 1 10 t) ∧ InvT 608366682
  608348935697660246 608351056842984463 ∧
    ((20226288329 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((608366682 : ℕ) : ℝ) ∧ Real.log
      ((608366682 : ℕ) : ℝ) ≤ ((20226288376 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1860
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1861 607956900 607937621065859034 607939741587528698 20225614526 20225614571 608366682
      608348935697660246 608351056842984463 20226288329 20226288376 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1861)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 607956900 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1862 : (∀ t : ℝ, 1000000 ≤ t → t < 608771296 → RtT 2 1 1 10 t) ∧ InvT 608771296
  608752658742549081 608754780492243480 ∧
    ((20226953191 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((608771296 : ℕ) : ℝ) ∧ Real.log
      ((608771296 : ℕ) : ℝ) ≤ ((20226953236 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1861
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1862 608366682 608348935697660246 608351056842984463 20226288329 20226288376 608771296
      608752658742549081 608754780492243480 20226953191 20226953236 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1862)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 608366682 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1863 : (∀ t : ℝ, 1000000 ≤ t → t < 609176746 → RtT 2 1 1 10 t) ∧ InvT 609176746
  609155484812498024 609157607226749312 ∧
    ((20227618984 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((609176746 : ℕ) : ℝ) ∧ Real.log
      ((609176746 : ℕ) : ℝ) ≤ ((20227619029 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1862
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1863 608771296 608752658742549081 608754780492243480 20226953191 20226953236 609176746
      609155484812498024 609157607226749312 20227618984 20227619029 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1863)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 608771296 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1864 : (∀ t : ℝ, 1000000 ≤ t → t < 609584158 → RtT 2 1 1 10 t) ∧ InvT 609584158
  609563826162160420 609565949287411236 ∧
    ((20228287553 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((609584158 : ℕ) : ℝ) ∧ Real.log
      ((609584158 : ℕ) : ℝ) ≤ ((20228287597 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1863
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1864 609176746 609155484812498024 609157607226749312 20227618984 20227619029 609584158
      609563826162160420 609565949287411236 20228287553 20228287597 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1864)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 609176746 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1865 : (∀ t : ℝ, 1000000 ≤ t → t < 609987856 → RtT 2 1 1 10 t) ∧ InvT 609987856
  609966901277904916 609969025098099253 ∧
    ((20228949586 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((609987856 : ℕ) : ℝ) ∧ Real.log
      ((609987856 : ℕ) : ℝ) ≤ ((20228949628 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1864
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1865 609584158 609563826162160420 609565949287411236 20228287553 20228287597 609987856
      609966901277904916 609969025098099253 20228949586 20228949628 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1865)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 609584158 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1866 : (∀ t : ℝ, 1000000 ≤ t → t < 610405708 → RtT 2 1 1 10 t) ∧ InvT 610405708
  610386254160045430 610388378690830808 ∧
    ((20229634366 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((610405708 : ℕ) : ℝ) ∧ Real.log
      ((610405708 : ℕ) : ℝ) ≤ ((20229634410 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1865
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1866 609987856 609966901277904916 609969025098099253 20228949586 20228949628 610405708
      610386254160045430 610388378690830808 20229634366 20229634410 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1866)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 609987856 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1867 : (∀ t : ℝ, 1000000 ≤ t → t < 610815748 → RtT 2 1 1 10 t) ∧ InvT 610815748
  610796032099028988 610798157278579149 ∧
    ((20230305890 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((610815748 : ℕ) : ℝ) ∧ Real.log
      ((610815748 : ℕ) : ℝ) ≤ ((20230305936 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1866
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1867 610405708 610386254160045430 610388378690830808 20229634366 20229634410 610815748
      610796032099028988 610798157278579149 20230305890 20230305936 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1867)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 610405708 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1868 : (∀ t : ℝ, 1000000 ≤ t → t < 611237622 → RtT 2 1 1 10 t) ∧ InvT 611237622
  611215372668892119 611217498564762330 ∧
    ((20230996326 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((611237622 : ℕ) : ℝ) ∧ Real.log
      ((611237622 : ℕ) : ℝ) ≤ ((20230996373 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1867
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1868 610815748 610796032099028988 610798157278579149 20230305890 20230305936 611237622
      611215372668892119 611217498564762330 20230996326 20230996373 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1868)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 610815748 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1869 : (∀ t : ℝ, 1000000 ≤ t → t < 611642038 → RtT 2 1 1 10 t) ∧ InvT 611642038
  611620302318002623 611622428950459400 ∧
    ((20231657740 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((611642038 : ℕ) : ℝ) ∧ Real.log
      ((611642038 : ℕ) : ℝ) ≤ ((20231657786 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1868
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1869 611237622 611215372668892119 611217498564762330 20230996326 20230996373 611642038
      611620302318002623 611622428950459400 20231657740 20231657786 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1869)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 611237622 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1870 : (∀ t : ℝ, 1000000 ≤ t → t < 612056446 → RtT 2 1 1 10 t) ∧ InvT 612056446
  612033560704581453 612035688106212882 ∧
    ((20232335047 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((612056446 : ℕ) : ℝ) ∧ Real.log
      ((612056446 : ℕ) : ℝ) ≤ ((20232335090 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1869
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1870 611642038 611620302318002623 611622428950459400 20231657740 20231657786 612056446
      612033560704581453 612035688106212882 20232335047 20232335090 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1870)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 611642038 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1871 : (∀ t : ℝ, 1000000 ≤ t → t < 612471142 → RtT 2 1 1 10 t) ∧ InvT 612471142
  612451344825861370 612453472966689160 ∧
    ((20233012362 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((612471142 : ℕ) : ℝ) ∧ Real.log
      ((612471142 : ℕ) : ℝ) ≤ ((20233012406 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1870
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1871 612056446 612033560704581453 612035688106212882 20232335047 20232335090 612471142
      612451344825861370 612453472966689160 20233012362 20233012406 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1871)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 612056446 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1872 : (∀ t : ℝ, 1000000 ≤ t → t < 612877596 → RtT 2 1 1 10 t) ∧ InvT 612877596
  612856861166672404 612858989973583208 ∧
    ((20233675772 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((612877596 : ℕ) : ℝ) ∧ Real.log
      ((612877596 : ℕ) : ℝ) ≤ ((20233675815 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1871
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1872 612471142 612451344825861370 612453472966689160 20233012362 20233012406 612877596
      612856861166672404 612858989973583208 20233675772 20233675815 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1872)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 612471142 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1873 : (∀ t : ℝ, 1000000 ≤ t → t < 613289458 → RtT 2 1 1 10 t) ∧ InvT 613289458
  613271900879782386 613274030315453747 ∧
    ((20234347559 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((613289458 : ℕ) : ℝ) ∧ Real.log
      ((613289458 : ℕ) : ℝ) ≤ ((20234347604 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1872
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1873 612877596 612856861166672404 612858989973583208 20233675772 20233675815 613289458
      613271900879782386 613274030315453747 20234347559 20234347604 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1873)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 612877596 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1874 : (∀ t : ℝ, 1000000 ≤ t → t < 613703412 → RtT 2 1 1 10 t) ∧ InvT 613703412
  613684870253116975 613687000288881255 ∧
    ((20235022305 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((613703412 : ℕ) : ℝ) ∧ Real.log
      ((613703412 : ℕ) : ℝ) ≤ ((20235022348 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1873
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1874 613289458 613271900879782386 613274030315453747 20234347559 20234347604 613703412
      613684870253116975 613687000288881255 20235022305 20235022348 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1874)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 613289458 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1875 : (∀ t : ℝ, 1000000 ≤ t → t < 614111632 → RtT 2 1 1 10 t) ∧ InvT 614111632
  614091479146003094 614093609819191519 ∧
    ((20235687259 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((614111632 : ℕ) : ℝ) ∧ Real.log
      ((614111632 : ℕ) : ℝ) ≤ ((20235687305 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1874
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1875 613703412 613684870253116975 613687000288881255 20235022305 20235022348 614111632
      614091479146003094 614093609819191519 20235687259 20235687305 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1875)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 613703412 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1876 : (∀ t : ℝ, 1000000 ≤ t → t < 614515806 → RtT 2 1 1 10 t) ∧ InvT 614515806
  614495146852813634 614497278183011679 ∧
    ((20236345185 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((614515806 : ℕ) : ℝ) ∧ Real.log
      ((614515806 : ℕ) : ℝ) ≤ ((20236345231 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1875
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1876 614111632 614091479146003094 614093609819191519 20235687259 20235687305 614515806
      614495146852813634 614497278183011679 20236345185 20236345231 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1876)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 614111632 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1877 : (∀ t : ℝ, 1000000 ≤ t → t < 614933062 → RtT 2 1 1 10 t) ∧ InvT 614933062
  614913843528356508 614915975563119120 ∧
    ((20237023952 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((614933062 : ℕ) : ℝ) ∧ Real.log
      ((614933062 : ℕ) : ℝ) ≤ ((20237023999 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1876
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1877 614515806 614495146852813634 614497278183011679 20236345185 20236345231 614933062
      614913843528356508 614915975563119120 20237023952 20237023999 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1877)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 614515806 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1878 : (∀ t : ℝ, 1000000 ≤ t → t < 615333402 → RtT 2 1 1 10 t) ∧ InvT 615333402
  615314218913802227 615316351535215255 ∧
    ((20237674775 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((615333402 : ℕ) : ℝ) ∧ Real.log
      ((615333402 : ℕ) : ℝ) ≤ ((20237674819 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1877
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1878 614933062 614913843528356508 614915975563119120 20237023952 20237023999 615333402
      615314218913802227 615316351535215255 20237674775 20237674819 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1878)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 614933062 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1879 : (∀ t : ℝ, 1000000 ≤ t → t < 615737490 → RtT 2 1 1 10 t) ∧ InvT 615737490
  615719504847506056 615721638067684189 ∧
    ((20238331256 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((615737490 : ℕ) : ℝ) ∧ Real.log
      ((615737490 : ℕ) : ℝ) ≤ ((20238331302 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1878
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1879 615333402 615314218913802227 615316351535215255 20237674775 20237674819 615737490
      615719504847506056 615721638067684189 20238331256 20238331302 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1879)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 615333402 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1880 : (∀ t : ℝ, 1000000 ≤ t → t < 616151338 → RtT 2 1 1 10 t) ∧ InvT 616151338
  616130450642527010 616132584484584659 ∧
    ((20239003147 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((616151338 : ℕ) : ℝ) ∧ Real.log
      ((616151338 : ℕ) : ℝ) ≤ ((20239003193 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1879
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1880 615737490 615719504847506056 615721638067684189 20238331256 20238331302 616151338
      616130450642527010 616132584484584659 20239003147 20239003193 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1880)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 615737490 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1881 : (∀ t : ℝ, 1000000 ≤ t → t < 616553886 → RtT 2 1 1 10 t) ∧ InvT 616553886
  616534467806474404 616536602301094846 ∧
    ((20239656260 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((616553886 : ℕ) : ℝ) ∧ Real.log
      ((616553886 : ℕ) : ℝ) ≤ ((20239656305 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1880
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1881 616151338 616130450642527010 616132584484584659 20239003147 20239003193 616553886
      616534467806474404 616536602301094846 20239656260 20239656305 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1881)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 616151338 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1882 : (∀ t : ℝ, 1000000 ≤ t → t < 616971810 → RtT 2 1 1 10 t) ∧ InvT 616971810
  616950824391959555 616952959551619563 ∧
    ((20240333871 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((616971810 : ℕ) : ℝ) ∧ Real.log
      ((616971810 : ℕ) : ℝ) ≤ ((20240333916 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1881
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1882 616553886 616534467806474404 616536602301094846 20239656260 20239656305 616971810
      616950824391959555 616952959551619563 20240333871 20240333916 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1882)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 616553886 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1883 : (∀ t : ℝ, 1000000 ≤ t → t < 617374990 → RtT 2 1 1 10 t) ∧ InvT 617374990
  617352418986160959 617354554867545487 ∧
    ((20240987139 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((617374990 : ℕ) : ℝ) ∧ Real.log
      ((617374990 : ℕ) : ℝ) ≤ ((20240987183 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1882
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1883 616971810 616950824391959555 616952959551619563 20240333871 20240333916 617374990
      617352418986160959 617354554867545487 20240987139 20240987183 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1883)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 616971810 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1884 : (∀ t : ℝ, 1000000 ≤ t → t < 617789364 → RtT 2 1 1 10 t) ∧ InvT 617789364
  617761374330809413 617763510967036819 ∧
    ((20241658099 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((617789364 : ℕ) : ℝ) ∧ Real.log
      ((617789364 : ℕ) : ℝ) ≤ ((20241658145 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1883
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1884 617374990 617352418986160959 617354554867545487 20240987139 20240987183 617789364
      617761374330809413 617763510967036819 20241658099 20241658145 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1884)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 617374990 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1885 : (∀ t : ℝ, 1000000 ≤ t → t < 618191608 → RtT 2 1 1 10 t) ∧ InvT 618191608
  618164229917348312 618166367273945624 ∧
    ((20242308991 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((618191608 : ℕ) : ℝ) ∧ Real.log
      ((618191608 : ℕ) : ℝ) ≤ ((20242309033 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1884
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1885 617789364 617761374330809413 617763510967036819 20241658099 20241658145 618191608
      618164229917348312 618166367273945624 20242308991 20242309033 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1885)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 617789364 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1886 : (∀ t : ℝ, 1000000 ≤ t → t < 618613136 → RtT 2 1 1 10 t) ∧ InvT 618613136
  618588515467813140 618590653619881406 ∧
    ((20242990629 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((618613136 : ℕ) : ℝ) ∧ Real.log
      ((618613136 : ℕ) : ℝ) ≤ ((20242990677 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1885
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1886 618191608 618164229917348312 618166367273945624 20242308991 20242309033 618613136
      618588515467813140 618590653619881406 20242990629 20242990677 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1886)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 618191608 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1887 : (∀ t : ℝ, 1000000 ≤ t → t < 619023018 → RtT 2 1 1 10 t) ∧ InvT 619023018
  618996094108613390 618998233046299624 ∧
    ((20243652992 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((619023018 : ℕ) : ℝ) ∧ Real.log
      ((619023018 : ℕ) : ℝ) ≤ ((20243653037 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1886
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1887 618613136 618588515467813140 618590653619881406 20242990629 20242990677 619023018
      618996094108613390 618998233046299624 20243652992 20243653037 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1887)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 618613136 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1888 : (∀ t : ℝ, 1000000 ≤ t → t < 619429796 → RtT 2 1 1 10 t) ∧ InvT 619429796
  619404435122560563 619406574797286977 ∧
    ((20244309906 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((619429796 : ℕ) : ℝ) ∧ Real.log
      ((619429796 : ℕ) : ℝ) ≤ ((20244309950 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1887
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1888 619023018 618996094108613390 618998233046299624 20243652992 20243653037 619429796
      619404435122560563 619406574797286977 20244309906 20244309950 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1888)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 619023018 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1889 : (∀ t : ℝ, 1000000 ≤ t → t < 619842568 → RtT 2 1 1 10 t) ∧ InvT 619842568
  619819530900595633 619821671379439475 ∧
    ((20244976059 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((619842568 : ℕ) : ℝ) ∧ Real.log
      ((619842568 : ℕ) : ℝ) ≤ ((20244976106 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1888
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1889 619429796 619404435122560563 619406574797286977 20244309906 20244309950 619842568
      619819530900595633 619821671379439475 20244976059 20244976106 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1889)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 619429796 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1890 : (∀ t : ℝ, 1000000 ≤ t → t < 620257057 → RtT 2 1 1 10 t) ∧ InvT 620257057
  620230894967468850 620233036246304271 ∧
    ((20245644536 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((620257057 : ℕ) : ℝ) ∧ Real.log
      ((620257057 : ℕ) : ℝ) ≤ ((20245644581 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1889
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1890 619842568 619819530900595633 619821671379439475 20244976059 20244976106 620257057
      620230894967468850 620233036246304271 20245644536 20245644581 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1890)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 619842568 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1891 : (∀ t : ℝ, 1000000 ≤ t → t < 620669665 → RtT 2 1 1 10 t) ∧ InvT 620669665
  620644175673787074 620646317751721431 ∧
    ((20246309535 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((620669665 : ℕ) : ℝ) ∧ Real.log
      ((620669665 : ℕ) : ℝ) ≤ ((20246309579 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1890
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1891 620257057 620230894967468850 620233036246304271 20245644536 20245644581 620669665
      620644175673787074 620646317751721431 20246309535 20246309579 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1891)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 620257057 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1892 : (∀ t : ℝ, 1000000 ≤ t → t < 621082698 → RtT 2 1 1 10 t) ∧ InvT 621082698
  621058684756218034 621060827636129112 ∧
    ((20246974777 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((621082698 : ℕ) : ℝ) ∧ Real.log
      ((621082698 : ℕ) : ℝ) ≤ ((20246974824 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1891
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1892 620669665 620644175673787074 620646317751721431 20246309535 20246309579 621082698
      621058684756218034 621060827636129112 20246974777 20246974824 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1892)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 620669665 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1893 : (∀ t : ℝ, 1000000 ≤ t → t < 621501725 → RtT 2 1 1 10 t) ∧ InvT 621501725
  621476487649910456 621478631349129745 ∧
    ((20247649220 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((621501725 : ℕ) : ℝ) ∧ Real.log
      ((621501725 : ℕ) : ℝ) ≤ ((20247649269 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1892
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1893 621082698 621058684756218034 621060827636129112 20246974777 20246974824 621501725
      621476487649910456 621478631349129745 20247649220 20247649269 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1893)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 621082698 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1894 : (∀ t : ℝ, 1000000 ≤ t → t < 621922959 → RtT 2 1 1 10 t) ∧ InvT 621922959
  621897240406885205 621899384934759705 ∧
    ((20248326761 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((621922959 : ℕ) : ℝ) ∧ Real.log
      ((621922959 : ℕ) : ℝ) ≤ ((20248326806 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1893
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1894 621501725 621476487649910456 621478631349129745 20247649220 20247649269 621922959
      621897240406885205 621899384934759705 20248326761 20248326806 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1894)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 621501725 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1895 : (∀ t : ℝ, 1000000 ≤ t → t < 622336250 → RtT 2 1 1 10 t) ∧ InvT 622336250
  622310434133406014 622312579459542413 ∧
    ((20248991077 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((622336250 : ℕ) : ℝ) ∧ Real.log
      ((622336250 : ℕ) : ℝ) ≤ ((20248991123 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1894
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1895 621922959 621897240406885205 621899384934759705 20248326761 20248326806 622336250
      622310434133406014 622312579459542413 20248991077 20248991123 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1895)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 621922959 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1896 : (∀ t : ℝ, 1000000 ≤ t → t < 622741413 → RtT 2 1 1 10 t) ∧ InvT 622741413
  622714974595045160 622717120686637419 ∧
    ((20249641902 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((622741413 : ℕ) : ℝ) ∧ Real.log
      ((622741413 : ℕ) : ℝ) ≤ ((20249641944 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1895
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1896 622336250 622310434133406014 622312579459542413 20248991077 20248991123 622741413
      622714974595045160 622717120686637419 20249641902 20249641944 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1896)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 622336250 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1897 : (∀ t : ℝ, 1000000 ≤ t → t < 623151146 → RtT 2 1 1 10 t) ∧ InvT 623151146
  623124307152441635 623126453983387954 ∧
    ((20250299635 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((623151146 : ℕ) : ℝ) ∧ Real.log
      ((623151146 : ℕ) : ℝ) ≤ ((20250299680 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1896
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1897 622741413 622714974595045160 622717120686637419 20249641902 20249641944 623151146
      623124307152441635 623126453983387954 20250299635 20250299680 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1897)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 622741413 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1898 : (∀ t : ℝ, 1000000 ≤ t → t < 623570755 → RtT 2 1 1 10 t) ∧ InvT 623570755
  623545256752252403 623547404361752631 ∧
    ((20250972774 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((623570755 : ℕ) : ℝ) ∧ Real.log
      ((623570755 : ℕ) : ℝ) ≤ ((20250972819 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1897
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1898 623151146 623124307152441635 623126453983387954 20250299635 20250299680 623570755
      623545256752252403 623547404361752631 20250972774 20250972819 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1898)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 623151146 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1899 : (∀ t : ℝ, 1000000 ≤ t → t < 623984626 → RtT 2 1 1 10 t) ∧ InvT 623984626
  623957431199399013 623959579560289757 ∧
    ((20251636266 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((623984626 : ℕ) : ℝ) ∧ Real.log
      ((623984626 : ℕ) : ℝ) ≤ ((20251636312 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1898
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1899 623570755 623545256752252403 623547404361752631 20250972774 20250972819 623984626
      623957431199399013 623959579560289757 20251636266 20251636312 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1899)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 623570755 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1900 : (∀ t : ℝ, 1000000 ≤ t → t < 624394764 → RtT 2 1 1 10 t) ∧ InvT 624394764
  624369558276371251 624371707424795322 ∧
    ((20252293338 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((624394764 : ℕ) : ℝ) ∧ Real.log
      ((624394764 : ℕ) : ℝ) ≤ ((20252293384 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1899
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1900 623984626 623957431199399013 623959579560289757 20251636266 20251636312 624394764
      624369558276371251 624371707424795322 20252293338 20252293384 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1900)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 623984626 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1901 : (∀ t : ℝ, 1000000 ≤ t → t < 624816132 → RtT 2 1 1 10 t) ∧ InvT 624816132
  624791784718243243 624793934694564487 ∧
    ((20252967953 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((624816132 : ℕ) : ℝ) ∧ Real.log
      ((624816132 : ℕ) : ℝ) ≤ ((20252967998 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1900
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1901 624394764 624369558276371251 624371707424795322 20252293338 20252293384 624816132
      624791784718243243 624793934694564487 20252967953 20252967998 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1901)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 624394764 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1902 : (∀ t : ℝ, 1000000 ≤ t → t < 625234078 → RtT 2 1 1 10 t) ∧ InvT 625234078
  625208536501327100 625210687287613729 ∧
    ((20253636642 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((625234078 : ℕ) : ℝ) ∧ Real.log
      ((625234078 : ℕ) : ℝ) ≤ ((20253636686 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1901
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1902 624816132 624791784718243243 624793934694564487 20252967953 20252967998 625234078
      625208536501327100 625210687287613729 20253636642 20253636686 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1902)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 624816132 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1903 : (∀ t : ℝ, 1000000 ≤ t → t < 625638382 → RtT 2 1 1 10 t) ∧ InvT 625638382
  625612724165609724 625614875711476945 ∧
    ((20254283075 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((625638382 : ℕ) : ℝ) ∧ Real.log
      ((625638382 : ℕ) : ℝ) ≤ ((20254283120 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1902
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1903 625234078 625208536501327100 625210687287613729 20253636642 20253636686 625638382
      625612724165609724 625614875711476945 20254283075 20254283120 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1903)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 625234078 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1904 : (∀ t : ℝ, 1000000 ≤ t → t < 626045090 → RtT 2 1 1 10 t) ∧ InvT 626045090
  626017957717146546 626020110029260466 ∧
    ((20254932934 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((626045090 : ℕ) : ℝ) ∧ Real.log
      ((626045090 : ℕ) : ℝ) ≤ ((20254932977 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1903
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1904 625638382 625612724165609724 625614875711476945 20254283075 20254283120 626045090
      626017957717146546 626020110029260466 20254932934 20254932977 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1904)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 625638382 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1905 : (∀ t : ℝ, 1000000 ≤ t → t < 626449137 → RtT 2 1 1 10 t) ∧ InvT 626449137
  626421138224069748 626423291250328523 ∧
    ((20255578122 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((626449137 : ℕ) : ℝ) ∧ Real.log
      ((626449137 : ℕ) : ℝ) ≤ ((20255578164 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1904
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1905 626045090 626017957717146546 626020110029260466 20254932934 20254932977 626449137
      626421138224069748 626423291250328523 20255578122 20255578164 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1905)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 626045090 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1906 : (∀ t : ℝ, 1000000 ≤ t → t < 626856093 → RtT 2 1 1 10 t) ∧ InvT 626856093
  626831016015288884 626833169815590004 ∧
    ((20256227533 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((626856093 : ℕ) : ℝ) ∧ Real.log
      ((626856093 : ℕ) : ℝ) ≤ ((20256227579 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1905
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1906 626449137 626421138224069748 626423291250328523 20255578122 20255578164 626856093
      626831016015288884 626833169815590004 20256227533 20256227579 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1906)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 626449137 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1907 : (∀ t : ℝ, 1000000 ≤ t → t < 627266972 → RtT 2 1 1 10 t) ∧ InvT 627266972
  627241980644378691 627244135227196416 ∧
    ((20256882779 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((627266972 : ℕ) : ℝ) ∧ Real.log
      ((627266972 : ℕ) : ℝ) ≤ ((20256882821 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1906
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1907 626856093 626831016015288884 626833169815590004 20256227533 20256227579 627266972
      627241980644378691 627244135227196416 20256882779 20256882821 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1907)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 626856093 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1908 : (∀ t : ℝ, 1000000 ≤ t → t < 627676660 → RtT 2 1 1 10 t) ∧ InvT 627676660
  627654741169091887 627656896535719101 ∧
    ((20257535697 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((627676660 : ℕ) : ℝ) ∧ Real.log
      ((627676660 : ℕ) : ℝ) ≤ ((20257535742 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1907
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1908 627266972 627241980644378691 627244135227196416 20256882779 20256882821 627676660
      627654741169091887 627656896535719101 20257535697 20257535742 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1908)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 627266972 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1909 : (∀ t : ℝ, 1000000 ≤ t → t < 628091068 → RtT 2 1 1 10 t) ∧ InvT 628091068
  628070472741943855 628072628822431231 ∧
    ((20258195705 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((628091068 : ℕ) : ℝ) ∧ Real.log
      ((628091068 : ℕ) : ℝ) ≤ ((20258195748 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1908
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1909 627676660 627654741169091887 627656896535719101 20257535697 20257535742 628091068
      628070472741943855 628072628822431231 20258195705 20258195748 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1909)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 627676660 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1910 : (∀ t : ℝ, 1000000 ≤ t → t < 628508952 → RtT 2 1 1 10 t) ∧ InvT 628508952
  628486623075766926 628488779876178585 ∧
    ((20258860805 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((628508952 : ℕ) : ℝ) ∧ Real.log
      ((628508952 : ℕ) : ℝ) ≤ ((20258860853 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1909
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1910 628091068 628070472741943855 628072628822431231 20258195705 20258195748 628508952
      628486623075766926 628488779876178585 20258860805 20258860853 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1910)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 628091068 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1911 : (∀ t : ℝ, 1000000 ≤ t → t < 628924458 → RtT 2 1 1 10 t) ∧ InvT 628924458
  628902483118863618 628904640634523705 ∧
    ((20259521686 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((628924458 : ℕ) : ℝ) ∧ Real.log
      ((628924458 : ℕ) : ℝ) ≤ ((20259521730 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1910
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1911 628508952 628486623075766926 628488779876178585 20258860805 20258860853 628924458
      628902483118863618 628904640634523705 20259521686 20259521730 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1911)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 628508952 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1912 : (∀ t : ℝ, 1000000 ≤ t → t < 629336760 → RtT 2 1 1 10 t) ∧ InvT 629336760
  629315641870917626 629317800090708854 ∧
    ((20260177036 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((629336760 : ℕ) : ℝ) ∧ Real.log
      ((629336760 : ℕ) : ℝ) ≤ ((20260177083 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1911
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1912 628924458 628902483118863618 628904640634523705 20259521686 20259521730 629336760
      629315641870917626 629317800090708854 20260177036 20260177083 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1912)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 628924458 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1913 : (∀ t : ℝ, 1000000 ≤ t → t < 629748400 → RtT 2 1 1 10 t) ∧ InvT 629748400
  629725126540337536 629727285456714402 ∧
    ((20260830910 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((629748400 : ℕ) : ℝ) ∧ Real.log
      ((629748400 : ℕ) : ℝ) ≤ ((20260830952 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1912
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1913 629336760 629315641870917626 629317800090708854 20260177036 20260177083 629748400
      629725126540337536 629727285456714402 20260830910 20260830952 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1913)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 629336760 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1914 : (∀ t : ℝ, 1000000 ≤ t → t < 630162852 → RtT 2 1 1 10 t) ∧ InvT 630162852
  630140540724704440 630142700391142256 ∧
    ((20261488816 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((630162852 : ℕ) : ℝ) ∧ Real.log
      ((630162852 : ℕ) : ℝ) ≤ ((20261488863 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1913
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1914 629748400 629725126540337536 629727285456714402 20260830910 20260830952 630162852
      630140540724704440 630142700391142256 20261488816 20261488863 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1914)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 629748400 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1915 : (∀ t : ℝ, 1000000 ≤ t → t < 630571830 → RtT 2 1 1 10 t) ∧ InvT 630571830
  630550376054805535 630552536413015085 ∧
    ((20262137609 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((630571830 : ℕ) : ℝ) ∧ Real.log
      ((630571830 : ℕ) : ℝ) ≤ ((20262137653 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1914
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1915 630162852 630140540724704440 630142700391142256 20261488816 20261488863 630571830
      630550376054805535 630552536413015085 20262137609 20262137653 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1915)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 630162852 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1916 : (∀ t : ℝ, 1000000 ≤ t → t < 630989632 → RtT 2 1 1 10 t) ∧ InvT 630989632
  630966526279971261 630968687395064709 ∧
    ((20262799967 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((630989632 : ℕ) : ℝ) ∧ Real.log
      ((630989632 : ℕ) : ℝ) ≤ ((20262800010 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1915
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1916 630571830 630550376054805535 630552536413015085 20262137609 20262137653 630989632
      630966526279971261 630968687395064709 20262799967 20262800010 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1916)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 630571830 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1917 : (∀ t : ℝ, 1000000 ≤ t → t < 631401460 → RtT 2 1 1 10 t) ∧ InvT 631401460
  631378475284925307 631380637181112352 ∧
    ((20263452423 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((631401460 : ℕ) : ℝ) ∧ Real.log
      ((631401460 : ℕ) : ℝ) ≤ ((20263452469 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1916
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1917 630989632 630966526279971261 630968687395064709 20262799967 20262800010 631401460
      631378475284925307 631380637181112352 20263452423 20263452469 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1917)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 630989632 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1918 : (∀ t : ℝ, 1000000 ≤ t → t < 631806978 → RtT 2 1 1 10 t) ∧ InvT 631806978
  631784297499473595 631786460110734986 ∧
    ((20264094470 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((631806978 : ℕ) : ℝ) ∧ Real.log
      ((631806978 : ℕ) : ℝ) ≤ ((20264094513 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1917
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1918 631401460 631378475284925307 631380637181112352 20263452423 20263452469 631806978
      631784297499473595 631786460110734986 20264094470 20264094513 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1918)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 631401460 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg1919 : (∀ t : ℝ, 1000000 ≤ t → t < 632216698 → RtT 2 1 1 10 t) ∧ InvT 632216698
  632194266584875959 632196429925347802 ∧
    ((20264742749 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((632216698 : ℕ) : ℝ) ∧ Real.log
      ((632216698 : ℕ) : ℝ) ≤ ((20264742791 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg1918
  obtain ⟨R, I, L, H⟩ := outerT3_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs1919 631806978 631784297499473595 631786460110734986 20264094470 20264094513 632216698
      632194266584875959 632196429925347802 20264742749 20264742791 (by norm_num) I0 L0 H0
      (resEqT_spec chunk1919)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 631806978 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
