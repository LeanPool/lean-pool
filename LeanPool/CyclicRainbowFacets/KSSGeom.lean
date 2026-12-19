/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.CyclicRainbowFacets.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # The supporting-hyperplane condition implies Gale evenness -/

@[expose] public section

namespace KSS2301

open Polynomial

/-- Sign lemma: a finite product of factors which are negative on `B` and positive off `B`
is positive only if `B` has even size. -/
theorem even_of_prod_pos {ι : Type*} (F B : Finset ι) (f : ι → ℝ)
    (hB : B ⊆ F) (hneg : ∀ i ∈ B, f i < 0) (hpos : ∀ i ∈ F, i ∉ B → 0 < f i)
    (h : 0 < ∏ i ∈ F, f i) : Even B.card := by
  classical
  rcases Nat.even_or_odd B.card with he | ho
  · exact he
  exfalso
  have hsplit : ∏ i ∈ F, f i = (∏ i ∈ B, f i) * ∏ i ∈ F \ B, f i := by
    rw [mul_comm, Finset.prod_sdiff hB]
  have h2 : 0 < ∏ i ∈ F \ B, f i := by
    apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_sdiff] at hi
    exact hpos i hi.1 hi.2
  have h3 : ∏ i ∈ B, f i = (-1) ^ B.card * ∏ i ∈ B, (-f i) := by
    have := Finset.prod_neg (s := B) (fun i => -f i)
    simp only [neg_neg] at this
    exact this
  have h4 : 0 < ∏ i ∈ B, (-f i) := by
    apply Finset.prod_pos
    intro i hi
    have := hneg i hi
    linarith
  rw [h3, ho.neg_one_pow] at hsplit
  rw [hsplit] at h
  have : (-1 * ∏ i ∈ B, -f i) * ∏ i ∈ F \ B, f i < 0 := by
    have := mul_pos h4 h2
    nlinarith
  linarith

/-- Geometric facets of the moment-curve cyclic polytope satisfy Gale's evenness condition. -/
theorem gale_of_cyclic {n : ℕ} (D : ℕ) (hn : D < n) (t : Fin n → ℝ) (ht : StrictMono t)
    (F : Finset (Fin n)) (hF : IsCyclicFacet D t F) : IsGaleFacet D F := by
  obtain ⟨hcard, a₀, a, hzero, hposv⟩ := hF
  refine ⟨hcard, ?_⟩
  classical
  set p : ℝ[X] := C a₀ + ∑ k : Fin D, C (a k) * X ^ (k.val + 1) with hp
  have heval : ∀ x : ℝ, p.eval x = a₀ + ∑ k : Fin D, a k * momentCurve D x k := by
    intro x
    simp [hp, eval_finsetSum, momentCurve]
  have hdeg : p.natDegree ≤ D := by
    rw [hp]
    apply natDegree_add_le_of_degree_le
    · simp
    · apply natDegree_sum_le_of_forall_le
      intro k _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  -- there is a vertex outside `F`
  have hex : ∃ j : Fin n, j ∉ F := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin n)) ⊆ F := fun j _ => hcon j
    have := Finset.card_le_card this
    simp at this
    omega
  obtain ⟨j0, hj0⟩ := hex
  have hp0 : p ≠ 0 := by
    intro h0
    have := hposv j0 hj0
    rw [← heval, h0] at this
    simp at this
  set R : Finset ℝ := F.image t with hR
  have hRcard : R.card = D := by
    rw [hR, Finset.card_image_of_injective _ ht.injective, hcard]
  have hRle : R.val ≤ p.roots := by
    rw [Multiset.le_iff_subset R.nodup]
    intro x hx
    rw [Finset.mem_val, hR, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [mem_roots hp0, IsRoot.def, heval]
    exact hzero i hi
  have hcardroots : Multiset.card p.roots = p.natDegree := by
    have h1 := Multiset.card_le_card hRle
    have h2 := card_roots' p
    simp only [Finset.card_val] at h1
    omega
  have hRroots : R.val = p.roots := by
    apply Multiset.eq_of_le_of_card_le hRle
    have h2 := card_roots' p
    simp only [Finset.card_val]
    omega
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcardroots
  have hevalprod : ∀ x : ℝ, p.eval x = p.leadingCoeff * ∏ i ∈ F, (x - t i) := by
    intro x
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, ← hRroots, eval_multiset_prod]
    congr 1
    rw [Multiset.map_map]
    have : (Multiset.map (eval x ∘ fun a => X - C a) R.val) = R.val.map (fun a => x - a) := by
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [this]
    rw [hR]
    change (∏ y ∈ F.image t, (x - y)) = _
    rw [Finset.prod_image (fun i _ j _ h => ht.injective h)]
  intro x y hx hy hxy
  have hpx : 0 < p.leadingCoeff * ∏ i ∈ F, (t x - t i) := by
    rw [← hevalprod, heval]; exact hposv x hx
  have hpy : 0 < p.leadingCoeff * ∏ i ∈ F, (t y - t i) := by
    rw [← hevalprod, heval]; exact hposv y hy
  have hprod : 0 < ∏ i ∈ F, ((t x - t i) * (t y - t i)) := by
    rw [Finset.prod_mul_distrib]
    have := mul_pos hpx hpy
    have hsq : 0 ≤ p.leadingCoeff ^ 2 := sq_nonneg _
    have : p.leadingCoeff * (∏ i ∈ F, (t x - t i)) * (p.leadingCoeff * ∏ i ∈ F, (t y - t i))
        = p.leadingCoeff ^ 2 * ((∏ i ∈ F, (t x - t i)) * ∏ i ∈ F, (t y - t i)) := by ring
    rw [this] at *
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos hsq hle
    linarith
  refine even_of_prod_pos F (F.filter (fun z => x < z ∧ z < y)) _
    (Finset.filter_subset _ _) ?_ ?_ hprod
  · intro i hi
    rw [Finset.mem_filter] at hi
    have h1 := ht hi.2.1
    have h2 := ht hi.2.2
    nlinarith
  · intro i hi hni
    rw [Finset.mem_filter] at hni
    push Not at hni
    have hix : i ≠ x := fun h => hx (h ▸ hi)
    have hiy : i ≠ y := fun h => hy (h ▸ hi)
    rcases lt_or_gt_of_ne hix with h1 | h1
    · have h2 : i < y := lt_trans h1 hxy
      have := ht h1
      have := ht h2
      nlinarith
    · have h2 : y < i := by
        rcases lt_or_gt_of_ne hiy with h3 | h3
        · exact absurd (hni hi h1) (not_le.mpr h3)
        · exact h3
      have := ht h1
      have := ht h2
      nlinarith

end KSS2301

end
