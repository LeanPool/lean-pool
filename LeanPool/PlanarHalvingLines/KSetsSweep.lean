/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Exponent

/-! # Crossings and order changes in the sweep of a point set -/

@[expose] public section

namespace Halving

namespace KSets

open Finset

variable {ι : Type*}

/-- The sl given by `(C.y j - C.y i) / (C.x j - C.x i)`. -/
noncomputable def sl (C : Sweep ι) (i j : ι) : ℝ :=
  (C.y j - C.y i) / (C.x j - C.x i)

theorem val_sub (C : Sweep ι) {i j : ι} (hij : i ≠ j) (s : ℝ) :
    C.val j s - C.val i s = (s - sl C i j) * (C.x j - C.x i) := by
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  have h1 : sl C i j * (C.x j - C.x i) = C.y j - C.y i := div_mul_cancel₀ _ hd
  simp only [Sweep.val]
  linear_combination h1

theorem val_sl (C : Sweep ι) {i j : ι} (hij : i ≠ j) :
    C.val j (sl C i j) = C.val i (sl C i j) := by
  have := val_sub C hij (sl C i j)
  rw [sub_self, zero_mul, sub_eq_zero] at this
  exact this

theorem sl_eq_of_val_eq (C : Sweep ι) {i j : ι} (hij : i ≠ j) {s : ℝ}
    (h : C.val i s = C.val j s) : sl C i j = s := by
  have e := val_sub C hij s
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  rw [h, sub_self] at e
  have := (mul_eq_zero.mp e.symm).resolve_right hd
  linarith

theorem generic_of_forall_ne (C : Sweep ι) {s : ℝ} (hs : ∀ i j, i ≠ j → sl C i j ≠ s) :
    C.Generic s := by
  intro i j hij
  by_contra hne
  exact hs i j hne (sl_eq_of_val_eq C hne hij)

theorem sl_ne_of_generic (C : Sweep ι) {s : ℝ} (hs : C.Generic s) {i j : ι} (hij : i ≠ j) :
    sl C i j ≠ s := by
  intro e
  apply hij
  apply hs
  have := val_sl C hij
  rw [e] at this
  exact this.symm

theorem order_keep (C : Sweep ι) {i r : ι} (hir : i ≠ r) {σ s : ℝ}
    (h : 0 < (s - sl C i r) * (σ - sl C i r)) :
    (C.val i s < C.val r s ↔ C.val i σ < C.val r σ) := by
  have e1 := val_sub C hir s
  have e2 := val_sub C hir σ
  have hd : C.x r - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hir))
  have hsq : 0 < (C.x r - C.x i) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
  have hprod : 0 < (C.val r s - C.val i s) * (C.val r σ - C.val i σ) := by
    rw [e1, e2]
    have : (s - sl C i r) * (C.x r - C.x i) * ((σ - sl C i r) * (C.x r - C.x i)) =
        (C.x r - C.x i) ^ 2 * ((s - sl C i r) * (σ - sl C i r)) := by ring
    rw [this]
    exact mul_pos hsq h
  constructor
  · intro hh
    by_contra h'
    rw [not_lt] at h'
    nlinarith
  · intro hh
    by_contra h'
    rw [not_lt] at h'
    nlinarith

theorem mul_pos_of_abs_lt {s σ z ε : ℝ} (hs : |s - σ| < ε) (hz : ε ≤ |z - σ|) :
    0 < (s - z) * (σ - z) := by
  rcases abs_lt.mp hs with ⟨h1, h2⟩
  rcases le_or_gt 0 (z - σ) with h | h
  · rw [abs_of_nonneg h] at hz
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [abs_of_neg h] at hz
    exact mul_pos (by linarith) (by linarith)

theorem exists_sep (F : Finset ℝ) :
    ∃ ε > 0, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ε ≤ |a - b| := by
  classical
  let D : Finset ℝ :=
    ((F ×ˢ F).filter (fun p : ℝ × ℝ => p.1 ≠ p.2)).image (fun p => |p.1 - p.2|)
  by_cases hne : D.Nonempty
  · refine ⟨D.min' hne, ?_, ?_⟩
    · obtain ⟨p, hp, hpe⟩ := mem_image.mp (D.min'_mem hne)
      rw [← hpe]
      exact abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp hp).2)
    · intro a ha b hb hab
      exact D.min'_le _ (mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩)
  · refine ⟨1, one_pos, ?_⟩
    intro a ha b hb hab
    exact absurd ⟨_, mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩⟩ hne

theorem exists_pos_le [Finite ι] (f : ι → ℝ) (hf : ∀ r, 0 < f r) : ∃ ε > 0, ∀ r, ε ≤ f r := by
  classical
  let := Fintype.ofFinite ι
  by_cases h : (univ : Finset ι).Nonempty
  · refine ⟨(univ.image f).min' (h.image f), ?_,
      fun r => min'_le _ _ (mem_image_of_mem f (mem_univ r))⟩
    obtain ⟨r, -, hr⟩ := mem_image.mp ((univ.image f).min'_mem (h.image f))
    rw [← hr]
    exact hf r
  · exact ⟨1, one_pos, fun r => absurd ⟨r, mem_univ r⟩ h⟩

open Classical in
/-- The tie slopes given by `(univ : Finset (ι × ι)).image fun ij => sl C ij.1 ij.2`. -/
noncomputable def tieSlopes [Fintype ι] (C : Sweep ι) : Finset ℝ :=
  (univ : Finset (ι × ι)).image fun ij => sl C ij.1 ij.2
theorem sl_mem_tieSlopes [Fintype ι] (C : Sweep ι) (i j : ι) : sl C i j ∈ tieSlopes C := by
  classical
  unfold tieSlopes
  exact mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩

/-- The transposition data in the ksets construction. -/
def Transposition [Fintype ι] (C : Sweep ι) (a : ℕ) (i j : ι) : Prop :=
  i ≠ j ∧ (∀ r, r ≠ i → r ≠ j → C.val r (sl C i j) ≠ C.val i (sl C i j)) ∧
    (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)).card = a
theorem Transposition.marked_iff [Fintype ι] {C : Sweep ι} {a : ℕ} {i j : ι}
    (h : Transposition C a i j) {ε : ℝ}
    (hsep : ∀ r, sl C i r ≠ sl C i j → ε ≤ |sl C i r - sl C i j|)
    {s : ℝ} (hs : |s - sl C i j| < ε) :
    i ∈ C.marked (a + 1) s ↔ ¬ C.val i s < C.val j s := by
  classical
  obtain ⟨hij, hno, hU⟩ := h
  have hj0 : ¬ C.val i (sl C i j) < C.val j (sl C i j) := by
    rw [val_sl C hij]; exact lt_irrefl _
  have keep : ∀ r, r ≠ j →
      (C.val i s < C.val r s ↔ C.val i (sl C i j) < C.val r (sl C i j)) := by
    intro r hrj
    by_cases hri : r = i
    · rw [hri]
      simp
    have hne : sl C i r ≠ sl C i j := by
      intro e
      apply hno r hri hrj
      have := val_sl C (Ne.symm hri)
      rw [e] at this
      exact this
    exact order_keep C (Ne.symm hri) (mul_pos_of_abs_lt hs (hsep r hne))
  have hcard : (univ.filter fun r => C.val i s < C.val r s).card =
      if C.val i s < C.val j s then a + 1 else a := by
    split_ifs with hj
    · have e : (univ.filter fun r => C.val i s < C.val r s) =
          insert j (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hrj : r = j
        · rw [hrj]; simp [hj]
        · rw [keep r hrj]; simp [hrj]
      rw [e, card_insert_of_notMem, hU]
      simp [hj0]
    · have e : (univ.filter fun r => C.val i s < C.val r s) =
          (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and]
        by_cases hrj : r = j
        · rw [hrj]; simp [hj, hj0]
        · exact keep r hrj
      rw [e, hU]
  rw [C.mem_marked, hcard]
  by_cases hj : C.val i s < C.val j s
  · simp only [hj, ↓reduceIte, not_true_eq_false, iff_false]; omega
  · simp only [hj, ↓reduceIte, not_false_eq_true, iff_true]; omega

theorem Transposition.flip [Fintype ι] {C : Sweep ι} {a : ℕ} {i j : ι}
    (h : Transposition C a i j) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r, sl C i r ≠ sl C i j → 2 * δ ≤ |sl C i r - sl C i j|) :
    ¬ (i ∈ C.marked (a + 1) (sl C i j - δ) ↔ i ∈ C.marked (a + 1) (sl C i j + δ)) := by
  have hlo : |sl C i j - δ - sl C i j| < 2 * δ := by
    rw [show sl C i j - δ - sl C i j = -δ by ring, abs_neg, abs_of_pos hδ]
    linarith
  have hhi : |sl C i j + δ - sl C i j| < 2 * δ := by
    rw [show sl C i j + δ - sl C i j = δ by ring, abs_of_pos hδ]
    linarith
  rw [h.marked_iff hsep hlo, h.marked_iff hsep hhi]
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm h.1))
  have v1 := val_sub C h.1 (sl C i j - δ)
  have v2 := val_sub C h.1 (sl C i j + δ)
  rw [show sl C i j - δ - sl C i j = -δ by ring] at v1
  rw [show sl C i j + δ - sl C i j = δ by ring] at v2
  intro hiff
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have p1 := mul_neg_of_pos_of_neg hδ hneg
    have h1 := hiff.mpr (fun hlt => by linarith)
    exact h1 (by linarith)
  · have p1 := mul_pos hδ hpos
    have h1 := hiff.mp (fun hlt => by linarith)
    exact h1 (by linarith)

open Classical in
/--
The filtered set `((univ : Finset (ι × ι)).filter fun ij => Transposition C a ij.1
ij.2).image fun ij => sl C ij.1 ij.2` used by `KSets`.
-/
noncomputable def transpositionSlopes [Fintype ι] (C : Sweep ι) (a : ℕ) : Finset ℝ :=
  ((univ : Finset (ι × ι)).filter fun ij => Transposition C a ij.1 ij.2).image
    fun ij => sl C ij.1 ij.2

theorem mem_transpositionSlopes [Fintype ι] {C : Sweep ι} {a : ℕ} {σ : ℝ} :
    σ ∈ transpositionSlopes C a ↔ ∃ i j, Transposition C a i j ∧ sl C i j = σ := by
  classical
  unfold transpositionSlopes
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]

/--
The uniform condition `∀ s : ℝ, ∀ i j r : ι, i ≠ j → i ≠ r → j ≠ r → C.val i s = C.val j s →
C.val i s ≠ C.val r s`.
-/
def NoTriple (C : Sweep ι) : Prop :=
  ∀ s : ℝ, ∀ i j r : ι, i ≠ j → i ≠ r → j ≠ r → C.val i s = C.val j s → C.val i s ≠ C.val r s

theorem marked_step [Fintype ι] {C : Sweep ι} (hC : NoTriple C) {k : ℕ} {s t σ : ℝ}
    (hs : C.Generic s) (ht : C.Generic t) (hst : s < t)
    (hone : ∀ i r, i ≠ r → s < sl C i r → sl C i r < t → sl C i r = σ)
    (hne : C.marked k s ≠ C.marked k t) :
    σ ∈ transpositionSlopes C (k - 1) ∧ s < σ ∧ σ < t := by
  classical
  have hcard : (C.marked k s).card = (C.marked k t).card := by
    rw [C.card_marked hs, C.card_marked ht]
  obtain ⟨i, his, hit⟩ : ∃ i, i ∈ C.marked k s ∧ i ∉ C.marked k t := by
    by_contra hc
    push Not at hc
    exact hne (eq_of_subset_of_card_le (fun r hr => hc r hr) hcard.ge)
  rw [C.mem_marked] at his hit
  have hout : ∀ r, r ≠ i → sl C i r ≠ σ → ∀ u, s ≤ u → u ≤ t →
      (C.val i u < C.val r u ↔ C.val i s < C.val r s) := by
    intro r hri hrσ u hsu hut
    have hir : i ≠ r := Ne.symm hri
    have h1 : sl C i r ≠ s := sl_ne_of_generic C hs hir
    have h2 : sl C i r ≠ t := sl_ne_of_generic C ht hir
    have h3 : sl C i r < s ∨ t < sl C i r := by
      by_contra hc
      push Not at hc
      exact hrσ (hone i r hir (lt_of_le_of_ne hc.1 (Ne.symm h1)) (lt_of_le_of_ne hc.2 h2))
    apply order_keep C hir
    rcases h3 with h3 | h3
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  obtain ⟨j, hjt, hjs⟩ : ∃ j, C.val i t < C.val j t ∧ ¬ C.val i s < C.val j s := by
    by_contra hc
    push Not at hc
    apply hit
    refine lt_of_le_of_lt (card_le_card ?_) his
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact hc r hr
  have hij : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hjt
  have hjσ : sl C i j = σ := by
    by_contra hc
    exact hjs ((hout j (Ne.symm hij) hc t hst.le le_rfl).mp hjt)
  subst hjσ
  have hσs : s < sl C i j ∧ sl C i j < t := by
    have h1 : sl C i j ≠ s := sl_ne_of_generic C hs hij
    have h2 : sl C i j ≠ t := sl_ne_of_generic C ht hij
    by_contra hc
    have h3 : sl C i j < s ∨ t < sl C i j := by
      by_contra hc'
      push Not at hc'
      exact hc ⟨lt_of_le_of_ne hc'.1 (Ne.symm h1), lt_of_le_of_ne hc'.2 h2⟩
    have hp : 0 < (t - sl C i j) * (s - sl C i j) := by
      rcases h3 with h3 | h3
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact hjs ((order_keep C hij hp).mp hjt)
  have hno : ∀ r, r ≠ i → r ≠ j → C.val r (sl C i j) ≠ C.val i (sl C i j) := by
    intro r hri hrj e
    exact hC (sl C i j) i j r hij (Ne.symm hri) (fun h => hrj h.symm) (val_sl C hij).symm e.symm
  have hrσ : ∀ r, r ≠ i → r ≠ j → sl C i r ≠ sl C i j := by
    intro r hri hrj e
    apply hno r hri hrj
    have := val_sl C (Ne.symm hri)
    rw [e] at this
    exact this
  have hAs : (univ.filter fun r => C.val i s < C.val r s) =
      univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j) := by
    ext r
    simp only [mem_filter, mem_univ, true_and]
    by_cases hri : r = i
    · rw [hri]; simp
    by_cases hrj : r = j
    · rw [hrj, val_sl C hij]
      simp only [lt_self_iff_false, iff_false]
      exact hjs
    · exact (hout r hri (hrσ r hri hrj) _ hσs.1.le hσs.2.le).symm
  have hAt : (univ.filter fun r => C.val i t < C.val r t) =
      insert j (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hrj : r = j
    · rw [hrj]; simp [hjt]
    by_cases hri : r = i
    · rw [hri]; simp [hij]
    · rw [hout r hri (hrσ r hri hrj) t hst.le le_rfl,
        ← hout r hri (hrσ r hri hrj) _ hσs.1.le hσs.2.le]
      simp [hrj]
  have hjA : j ∉ univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j) := by
    simp [val_sl C hij]
  rw [hAs] at his
  rw [hAt, card_insert_of_notMem hjA] at hit
  refine ⟨mem_transpositionSlopes.mpr ⟨i, j, ⟨hij, hno, ?_⟩, rfl⟩, hσs⟩
  omega

theorem marked_eq [Fintype ι] {C : Sweep ι} (hC : NoTriple C) (k : ℕ) {t : ℝ}
    (ht : C.Generic t) :
    ∀ n : ℕ, ∀ s : ℝ, ((tieSlopes C).filter fun z => s < z ∧ z < t).card = n →
      C.Generic s → s < t → (∀ σ ∈ transpositionSlopes C (k - 1), ¬ (s < σ ∧ σ < t)) →
      C.marked k s = C.marked k t := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn hs hst hno
  by_cases hTe : ((tieSlopes C).filter fun z => s < z ∧ z < t).Nonempty
  · set T := (tieSlopes C).filter fun z => s < z ∧ z < t with hT
    set σ₀ := T.min' hTe with hσ₀
    have hσ₀T : σ₀ ∈ T := T.min'_mem hTe
    have hσ₀' : s < σ₀ ∧ σ₀ < t := (mem_filter.mp hσ₀T).2
    set U := insert t (T.erase σ₀) with hU
    have hUne : U.Nonempty := insert_nonempty _ _
    set t' := U.min' hUne with ht'
    have ht't : t' ≤ t := U.min'_le t (mem_insert_self _ _)
    have hσt' : σ₀ < t' := by
      have h := U.min'_mem hUne
      rcases mem_insert.mp h with h | h
      · rw [ht', h]; exact hσ₀'.2
      · exact lt_of_le_of_ne (T.min'_le _ (mem_of_mem_erase h)) (Ne.symm (ne_of_mem_erase h))
    have hgap : ∀ z ∈ tieSlopes C, s < z → z < t' → z = σ₀ := by
      intro z hz hsz hzt
      by_contra hne
      have hzT : z ∈ T := mem_filter.mpr ⟨hz, hsz, lt_of_lt_of_le hzt ht't⟩
      have : t' ≤ z := U.min'_le z (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzT⟩))
      linarith
    obtain ⟨u, hu⟩ : ∃ u, u = (σ₀ + t') / 2 := ⟨_, rfl⟩
    have hσu : σ₀ < u := by rw [hu]; linarith
    have hut' : u < t' := by rw [hu]; linarith
    have hsu : s < u := by linarith [hσ₀'.1]
    have hut : u < t := lt_of_lt_of_le hut' ht't
    have hgu : C.Generic u := by
      apply generic_of_forall_ne
      intro i j _ e
      have := hgap _ (sl_mem_tieSlopes C i j) (by rw [e]; exact hsu) (by rw [e]; exact hut')
      rw [e] at this
      linarith
    have h1 : C.marked k s = C.marked k u := by
      by_contra hne
      obtain ⟨hmem, -, -⟩ := marked_step hC hs hgu hsu (σ := σ₀)
        (fun i r _ h1 h2 => hgap _ (sl_mem_tieSlopes C i r) h1 (lt_trans h2 hut')) hne
      exact hno σ₀ hmem hσ₀'
    have h2 : C.marked k u = C.marked k t := by
      refine ih _ ?_ u rfl hgu hut (fun σ hσ hc => hno σ hσ ⟨lt_trans hsu hc.1, hc.2⟩)
      rw [← hn]
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · refine ⟨σ₀, hσ₀T, fun h => ?_⟩
        have := (mem_filter.mp h).2.1
        linarith
      · intro z hz
        have hz' := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz'.1, lt_trans hsu hz'.2.1, hz'.2.2⟩
    exact h1.trans h2
  · by_contra hne
    obtain ⟨-, hσ1, -⟩ := marked_step hC hs ht hst (σ := s)
      (fun i r _ h1 h2 =>
        (hTe ⟨sl C i r, mem_filter.mpr ⟨sl_mem_tieSlopes C i r, h1, h2⟩⟩).elim) hne
    exact lt_irrefl _ hσ1

theorem exists_markedSets [Fintype ι] {C : Sweep ι} (hC : NoTriple C) (k : ℕ) :
    ∃ M : Finset (Finset ι), M.card ≤ (transpositionSlopes C (k - 1)).card + 1 ∧
      ∀ s, C.Generic s → C.marked k s ∈ M := by
  classical
  set H := transpositionSlopes C (k - 1) with hH
  have same : ∀ a b, C.Generic a → C.Generic b → a < b →
      (H.filter fun σ => σ < a).card = (H.filter fun σ => σ < b).card →
      C.marked k a = C.marked k b := by
    intro a b ha hb hab hg
    refine marked_eq hC k hb _ a rfl ha hab ?_
    intro σ hσ hc
    have : (H.filter fun σ => σ < a).card < (H.filter fun σ => σ < b).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨σ, mem_filter.mpr ⟨hσ, hc.2⟩,
          fun h => absurd (mem_filter.mp h).2 (not_lt.mpr hc.1.le)⟩
      · intro z hz
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hab⟩
    omega
  let pick : ℕ → Finset ι := fun c =>
    if h : ∃ s, C.Generic s ∧ (H.filter fun σ => σ < s).card = c then C.marked k h.choose
    else ∅
  refine ⟨(range (H.card + 1)).image pick, card_image_le.trans (card_range _).le, ?_⟩
  intro s hs
  have hex : ∃ s', C.Generic s' ∧
      (H.filter fun σ => σ < s').card = (H.filter fun σ => σ < s).card := ⟨s, hs, rfl⟩
  refine mem_image.mpr ⟨(H.filter fun σ => σ < s).card,
    mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)), ?_⟩
  change (if h : ∃ s', C.Generic s' ∧ (H.filter fun σ => σ < s').card =
      (H.filter fun σ => σ < s).card then C.marked k h.choose else ∅) = C.marked k s
  rw [dite_eq_left hex]
  obtain ⟨hg', hgs⟩ := hex.choose_spec
  rcases lt_trichotomy hex.choose s with h | h | h
  · exact same _ _ hg' hs h hgs
  · rw [h]
  · exact (same _ _ hs hg' h hgs.symm).symm

end KSets

end Halving
