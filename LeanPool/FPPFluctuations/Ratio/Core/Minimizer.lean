/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Ratio.List
import Mathlib.Order.PiLex

/-! Compact attainment and measurable lexicographic choice of a minimizing cell list. -/

@[expose] public section

noncomputable section

open Set MeasureTheory FPPFluctuations.Arr

namespace FPPFluctuations.Ratio

private theorem isClosed_ratioLoops (n : ℕ) : IsClosed (ratioLoops n) :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply (Fin.last n)) continuous_const)

/-- Crossing positions in a prescribed closed-cell list, with endpoints fixed at zero. -/
def ratioListSet {n : ℕ} (w : ℝ) (j : Fin (n + 1) → ℤ) : Set (RatioCrossings n) :=
  (Set.univ.pi fun a => ratioCell w (j a)) ∩ ratioLoops n

private theorem isCompact_ratioListSet {n : ℕ} (w : ℝ) (j : Fin (n + 1) → ℤ) :
    IsCompact (ratioListSet w j) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).inter_right (isClosed_ratioLoops n)

/-- Minimum cost among crossings in a fixed cell list. -/
def ratioListMin {n : ℕ} (w : ℝ) (j : Fin (n + 1) → ℤ) (f : RatioSteps n) : ℝ :=
  sInf (ratioCost f '' ratioListSet w j)

theorem measurable_ratioListMin {n : ℕ} (w : ℝ) (j : Fin (n + 1) → ℤ) :
    Measurable (ratioListMin w j) :=
  ((isCompact_ratioListSet w j).continuous_sInf continuous_ratioCost).measurable

private theorem exists_ratioListMin {n : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (j : Fin (n + 1) → ℤ) (hj₀ : j 0 = 0) (hj₁ : j (Fin.last n) = 0) (f : RatioSteps n) :
    ∃ z ∈ ratioListSet w j, ratioCost f z = ratioListMin w j f := by
  have hn : (ratioListSet w j).Nonempty := by
    refine ⟨fun a => (j a : ℝ) * w, ?_⟩
    exact ⟨fun a _ => ratioCell_left_mem hw _, by simp [ratioLoops, hj₀, hj₁]⟩
  have hc : Continuous (ratioCost f) :=
    continuous_ratioCost.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z, hz, he, _⟩ := (isCompact_ratioListSet w j).exists_sInf_image_eq_and_le hn
    hc.continuousOn
  exact ⟨z, hz, he.symm⟩

theorem ratioCost_zero_le {n : ℕ} {B : ℝ} (hB : 0 < B) (f : RatioSteps n) :
    ratioCost f 0 / B ≤ ∑ i, ratioError B f i 0 0 := by
  rw [ratioCost, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  unfold ratioError
  apply div_le_div_of_nonneg_right _ hB.le
  have hz : (0 : ℝ) ∈ ratioCell (Real.sqrt (B / n)) 0 := by
    simpa only [Int.cast_zero, zero_mul] using ratioCell_left_mem (Real.sqrt_nonneg (B / n)) 0
  have h := abs_sub_kin_le_ratioCellSup (f i) (1 / (n : ℝ)) hz hz
  simp only [kin, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] at h
  exact (le_abs_self _).trans h

theorem ratioCost_lower_of_chain {n : ℕ} (hn : 0 < n) {B A : ℝ} (hB : 0 < B)
    (f : RatioSteps n) (j : Fin (n + 1) → ℤ) (z : RatioCrossings n)
    (hz : ∀ a, z a ∈ ratioCell (Real.sqrt (B / n)) (j a))
    (hchain : (∑ i, ratioError B f i (j i.castSucc) (j i.succ)) - ratioEnergy j / 8 ≤ A) :
    ratioEnergy j / 8 - n / 2 - A ≤ ratioCost f z / B := by
  linarith only [ratioCost_lower hn hB f j z hz, hchain]

/-- Every loop below the zero-row cost has bounded jump-square energy. -/
theorem ratioEnergy_le_of_cost_le_zero {n : ℕ} (hn : 0 < n) {B A : ℝ} (hB : 0 < B)
    (f : RatioSteps n) (j : Fin (n + 1) → ℤ) (z : RatioCrossings n)
    (hz : ∀ a, z a ∈ ratioCell (Real.sqrt (B / n)) (j a))
    (hle : ratioCost f z ≤ ratioCost f 0)
    (hchain : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
      (∑ i, ratioError B f i (j i.castSucc) (j i.succ)) - ratioEnergy j / 8 ≤ A)
    (hj : j 0 = 0) : ratioEnergy j ≤ 8 * (n / 2 + 2 * A) := by
  have hrow := hchain 0 rfl
  simp only [Pi.zero_apply, ratioEnergy, sub_self, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_div, sub_zero] at hrow
  linarith only [ratioCost_lower_of_chain hn hB f j z hz (hchain j hj),
    div_le_div_of_nonneg_right hle hB.le, ratioCost_zero_le hB f, hrow]

private theorem ratioLoop_exists_min {n : ℕ} (hn : 0 < n) {B A : ℝ} (hB : 0 < B)
    (f : RatioSteps n) (hchain : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
      (∑ i, ratioError B f i (j i.castSucc) (j i.succ)) - ratioEnergy j / 8 ≤ A) :
    ∃ z ∈ ratioLoops n, ∀ u ∈ ratioLoops n, ratioCost f z ≤ ratioCost f u := by
  let w := Real.sqrt (B / n)
  have hw : 0 < w := Real.sqrt_pos.2 (div_pos hB (by exact_mod_cast hn))
  have hc : Continuous (ratioCost f) :=
    continuous_ratioCost.comp (continuous_const.prodMk continuous_id)
  let S := ratioLoops n ∩ {z | ratioCost f z ≤ ratioCost f 0}
  have hS : IsClosed S := (isClosed_ratioLoops n).inter (isClosed_le hc continuous_const)
  let K : ℝ := ((n : ℝ) * (8 * (n / 2 + 2 * A)) + 1) * w
  have hbox : S ⊆ Set.univ.pi (fun _ => Icc (-K) K) := by
    intro z hz a _
    let j : Fin (n + 1) → ℤ := fun a => ⌊z a / w⌋
    have hj : j 0 = 0 := by
      have hzero : z 0 = 0 := hz.1.1
      simp [j, hzero]
    have hmem (a) : z a ∈ ratioCell w (j a) := mem_ratioCell_floor hw _
    have hP := ratioEnergy_le_of_cost_le_zero hn hB f j z hmem hz.2 hchain hj
    have hna : (a.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
    have hlabel := (abs_label_le_ratioEnergy j hj a).trans
      ((mul_le_mul_of_nonneg_right hna (ratioEnergy_nonneg j)).trans
        (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg n)))
    have hh := abs_le.mp hlabel
    have hh₁ := mul_le_mul_of_nonneg_right hh.1 hw.le
    have hh₂ := mul_le_mul_of_nonneg_right hh.2 hw.le
    have ha := hmem a
    change (j a : ℝ) * w ≤ z a ∧ z a ≤ ((j a : ℝ) + 1) * w at ha
    exact ⟨by dsimp [K]; nlinarith only [hh₁, ha.1, hw],
      by dsimp [K]; nlinarith only [hh₂, ha.2]⟩
  have hcomp := (isCompact_univ_pi fun _ => isCompact_Icc (a := -K) (b := K)).of_isClosed_subset hS
    hbox
  have hzero : (0 : RatioCrossings n) ∈ S := ⟨⟨rfl, rfl⟩, show ratioCost f 0 ≤ ratioCost f 0 from
    le_rfl⟩
  obtain ⟨z, hz, hmin⟩ := hcomp.exists_isMinOn ⟨0, hzero⟩ hc.continuousOn
  refine ⟨z, hz.1, fun u hu => ?_⟩
  by_cases h : ratioCost f u ≤ ratioCost f 0
  · exact hmin ⟨hu, h⟩
  · exact (hmin hzero).trans (le_of_not_ge h)

/-- Cell lists with zero endpoint labels that attain the crossing infimum. -/
def ratioBestLists {n : ℕ} (w : ℝ) (f : RatioSteps n) : Set (Lex (Fin (n + 1) → ℤ)) :=
  {j | (ofLex j) 0 = 0 ∧ (ofLex j) (Fin.last n) = 0 ∧
    ratioListMin w (ofLex j) f = ratioValue f}

private theorem measurableSet_mem_ratioBestLists {n : ℕ} (w : ℝ) (j : Lex (Fin (n + 1) → ℤ)) :
    MeasurableSet {f : RatioSteps n | j ∈ ratioBestLists w f} := by
  by_cases hj : (ofLex j) 0 = 0 ∧ (ofLex j) (Fin.last n) = 0
  · simpa only [ratioBestLists, mem_ofPred_eq, hj.1, hj.2, true_and] using
      measurableSet_eq_fun (measurable_ratioListMin w (ofLex j)) measurable_ratioValue
  · have he : {f : RatioSteps n | j ∈ ratioBestLists w f} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ h => hj ⟨h.1, h.2.1⟩
    rw [he]
    exact MeasurableSet.empty

private theorem measurableSet_isLeast_ratioBestLists {n : ℕ} (w : ℝ) (j : Lex (Fin (n + 1) → ℤ)) :
    MeasurableSet {f : RatioSteps n | IsLeast (ratioBestLists w f) j} := by
  have : Countable (Lex (Fin (n + 1) → ℤ)) :=
    Function.Injective.countable (f := ofLex) ofLex.injective
  change MeasurableSet ({f : RatioSteps n | j ∈ ratioBestLists w f} ∩
    {f | ∀ k : Lex (Fin (n + 1) → ℤ), k ∈ ratioBestLists w f → j ≤ k})
  rw [show {f : RatioSteps n | ∀ k ∈ ratioBestLists w f, j ≤ k} =
    ⋂ k : Lex (Fin (n + 1) → ℤ), {f | k ∈ ratioBestLists w f → j ≤ k} by ext f; simp]
  refine (measurableSet_mem_ratioBestLists w j).inter (MeasurableSet.iInter ?_)
  intro k
  by_cases h : j ≤ k
  · simp [h]
  · simpa only [h, imp_false, compl_ofPred] using (measurableSet_mem_ratioBestLists w k).compl

/-- The lexicographically first minimizing cell list on the event where such a list exists. -/
def ratioBestList {n : ℕ} (w : ℝ) (f : RatioSteps n) : Fin (n + 1) → ℤ := by
  classical
  exact if h : ∃! j, IsLeast (ratioBestLists w f) j then ofLex (Classical.choose h) else 0

private theorem ratioBestList_eq_iff {n : ℕ} (w : ℝ) (f : RatioSteps n)
    (j : Fin (n + 1) → ℤ) :
    ratioBestList w f = j ↔ IsLeast (ratioBestLists w f) (toLex j) ∨
      (¬ (∃ k, IsLeast (ratioBestLists w f) k)) ∧ j = 0 := by
  classical
  by_cases h : ∃ k, IsLeast (ratioBestLists w f) k
  · obtain ⟨k, hk⟩ := h
    have hu : ∃! k, IsLeast (ratioBestLists w f) k := ⟨k, hk, fun _ hj => hj.unique hk⟩
    have hs := (Classical.choose_spec hu).1
    rw [ratioBestList, dite_eq_left hu]
    constructor
    · intro he
      left
      simpa only [← he, toLex_ofLex] using hs
    · rintro (hj | ⟨hn, _⟩)
      · exact congrArg ofLex (hs.unique hj)
      · exact (hn ⟨k, hk⟩).elim
  · have hu : ¬ ∃! k, IsLeast (ratioBestLists w f) k := fun h' => h h'.exists
    rw [ratioBestList, dite_eq_right hu]
    simp only [h, not_false_eq_true, true_and]
    exact ⟨fun he => Or.inr he.symm, fun hj => hj.elim (fun hj => (h ⟨toLex j, hj⟩).elim) Eq.symm⟩

theorem measurable_ratioBestList {n : ℕ} (w : ℝ) :
    Measurable (ratioBestList (n := n) w) := by
  have : Countable (Lex (Fin (n + 1) → ℤ)) :=
    Function.Injective.countable (f := ofLex) ofLex.injective
  refine measurable_to_countable' (f := ratioBestList (n := n) w) ?_
  intro j
  have hN : MeasurableSet {f : RatioSteps n | ¬ ∃ k, IsLeast (ratioBestLists w f) k} := by
    simpa only [← ofPred_exists, compl_ofPred] using
      (MeasurableSet.iUnion (measurableSet_isLeast_ratioBestLists w)).compl
  have he : (ratioBestList w) ⁻¹' {j} =
      {f | IsLeast (ratioBestLists w f) (toLex j)} ∪
        ({f | ¬ ∃ k, IsLeast (ratioBestLists w f) k} ∩ {f | j = 0}) := by
    ext f
    exact ratioBestList_eq_iff w f j
  rw [he]
  exact (measurableSet_isLeast_ratioBestLists w _).union (hN.inter (by
    by_cases hj : j = 0 <;> simp [hj]))

/-- Under a finite jump penalty, the chosen labels have an attaining loop. -/
theorem ratioBestList_spec {n : ℕ} (hn : 0 < n) {B A : ℝ} (hB : 0 < B)
    (f : RatioSteps n) (hchain : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
      (∑ i, ratioError B f i (j i.castSucc) (j i.succ)) - ratioEnergy j / 8 ≤ A) :
    let w := Real.sqrt (B / n)
    let j := ratioBestList w f
    j 0 = 0 ∧ (∃ z ∈ ratioListSet w j, ratioCost f z = ratioValue f) ∧
      ∀ u ∈ ratioLoops n, ratioValue f ≤ ratioCost f u := by
  let w := Real.sqrt (B / n)
  have hw : 0 < w := Real.sqrt_pos.2 (div_pos hB (by exact_mod_cast hn))
  obtain ⟨z, hz, hmin⟩ := ratioLoop_exists_min hn hB f hchain
  have hv := ratioValue_eq_of_min hmin ⟨z, hz, rfl⟩
  let j₀ : Fin (n + 1) → ℤ := fun a => ⌊z a / w⌋
  have hj₀ : j₀ 0 = 0 := by simp [j₀, hz.1]
  have hj₁ : j₀ (Fin.last n) = 0 := by simp [j₀, hz.2]
  have hne : (ratioBestLists w f).Nonempty := by
    refine ⟨toLex j₀, hj₀, hj₁, ?_⟩
    obtain ⟨u, hu, he⟩ := exists_ratioListMin hw.le j₀ hj₀ hj₁ f
    refine le_antisymm ?_ (hv.trans_le ((hmin u hu.2).trans_eq he))
    exact csInf_le ((isCompact_ratioListSet w j₀).image
      (continuous_ratioCost.comp (continuous_const.prodMk continuous_id))).bddBelow
      ⟨z, ⟨fun a _ => mem_ratioCell_floor hw (z a), hz⟩, hv.symm⟩
  obtain ⟨K, hK⟩ := exists_int_gt ((n : ℝ) * (8 * (n / 2 + 2 * A)))
  have hfin : (ratioBestLists w f).Finite := by
    refine ((Set.Finite.pi' (fun _ : Fin (n + 1) => Set.finite_Icc (-K) K)).image toLex).subset ?_
    intro j hj
    refine ⟨ofLex j, fun a => ?_, toLex_ofLex j⟩
    obtain ⟨u, hu, he⟩ := exists_ratioListMin hw.le (ofLex j) hj.1 hj.2.1 f
    have hle : ratioCost f u ≤ ratioCost f 0 :=
      (he.trans (hj.2.2.trans hv)).trans_le (hmin 0 ⟨rfl, rfl⟩)
    have hP := ratioEnergy_le_of_cost_le_zero hn hB f (ofLex j) u
      (fun a => hu.1 a (mem_univ a)) hle hchain hj.1
    have ha : (a.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
    have ht := (abs_label_le_ratioEnergy (ofLex j) hj.1 a).trans
      ((mul_le_mul_of_nonneg_right ha (ratioEnergy_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg n)).trans hK.le))
    obtain ⟨hl, hr⟩ := abs_le.mp ht
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  let S := hfin.toFinset
  have hs : S.Nonempty := by simpa [S, Set.Finite.toFinset_nonempty] using hne
  let j := S.min' hs
  have hl : IsLeast (ratioBestLists w f) j :=
    ⟨hfin.mem_toFinset.mp (S.min'_mem hs), fun k hk => S.min'_le k (hfin.mem_toFinset.mpr hk)⟩
  have hc := (ratioBestList_eq_iff w f (ofLex j)).mpr (Or.inl (by simpa only [toLex_ofLex] using
    hl))
  change (ratioBestList w f) 0 = 0 ∧ _ ∧ _
  rw [hc]
  obtain ⟨u, hu, he⟩ := exists_ratioListMin hw.le _ hl.1.1 hl.1.2.1 f
  exact ⟨hl.1.1, ⟨u, hu, he.trans hl.1.2.2⟩, fun u hu => hv.trans_le (hmin u hu)⟩

end FPPFluctuations.Ratio
