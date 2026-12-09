/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.AnchorsAux2

/-!
Lemma 3.2 (Sparse anchors), part 3: parallel chords of a set in strictly convex position.

In strictly convex position a vector `v ≠ 0` equals `b - a` for at most two pairs
`(a, b)` of points (`card_pairs_le_two`).
-/

@[expose] public section

open Finset

namespace RareDistances.AnchorsAux

open scoped Real

/-! ### Convex combinations with weights that do not sum to one -/

open scoped Classical in
/-- A point `p` with `W p = α x + β y + γ z`, where `α, β, γ ≥ 0` and `W = α + β + γ > 0`,
lies in any convex set containing `x`, `y`, `z`. -/
theorem mem_of_weighted {K : Set ℂ} (hK : Convex ℝ K) {p x y z : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hW : 0 < α + β + γ)
    (h : ((α + β + γ : ℝ) : ℂ) * p = (α : ℂ) * x + (β : ℂ) * y + (γ : ℂ) * z) : p ∈ K := by
  obtain ⟨W, hWdef⟩ : ∃ W, W = α + β + γ := ⟨_, rfl⟩
  rw [← hWdef] at h hW
  have hW0 : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hsum := hK.sum_mem (t := Finset.univ) (w := ![α / W, β / W, γ / W]) (z := ![x, y, z])
    (by
      intro i _
      fin_cases i
      · exact div_nonneg hα hW.le
      · exact div_nonneg hβ hW.le
      · exact div_nonneg hγ hW.le)
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      rw [← add_div, ← add_div, ← hWdef, div_self hW.ne'])
    (by
      intro i _
      fin_cases i
      · exact hx
      · exact hy
      · exact hz)
  rw [Fin.sum_univ_three] at hsum
  simp only [Matrix.cons_val, Complex.real_smul] at hsum
  have e : p = ((α / W : ℝ) : ℂ) * x + ((β / W : ℝ) : ℂ) * y + ((γ / W : ℝ) : ℂ) * z := by
    push_cast
    field_simp
    linear_combination h
  rw [e]
  exact hsum

open scoped Classical in
/-- In strictly convex position, no point is a weighted combination of three other points. -/
theorem not_weighted {S : Set ℂ} (hS : StrictConvexPosition S) {p x y z : ℂ} (hp : p ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hW : 0 < α + β + γ)
    (h : ((α + β + γ : ℝ) : ℂ) * p = (α : ℂ) * x + (β : ℂ) * y + (γ : ℂ) * z) : False :=
  hS p hp (mem_of_weighted (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ ⟨hx, fun e => hpx (Set.mem_singleton_iff.1 e).symm⟩)
    (subset_convexHull ℝ _ ⟨hy, fun e => hpy (Set.mem_singleton_iff.1 e).symm⟩)
    (subset_convexHull ℝ _ ⟨hz, fun e => hpz (Set.mem_singleton_iff.1 e).symm⟩) hα hβ hγ hW h)

/-! ### Parallel chords -/

open scoped Classical in
theorem cross_sub_right (v a b : ℂ) : cross v (a - b) = cross v a - cross v b := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

open scoped Classical in
/-- A vector `w` with `cross v w = 0` is a real multiple of `v ≠ 0`. -/
theorem exists_real_mul_of_cross_eq_zero {v w : ℂ} (hv : v ≠ 0) (h : cross v w = 0) :
    ∃ t : ℝ, w = (t : ℂ) * v := by
  have hn : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    intro h0
    have h1 : v.re = 0 := by nlinarith [sq_nonneg v.re, sq_nonneg v.im]
    have h2 : v.im = 0 := by nlinarith [sq_nonneg v.re, sq_nonneg v.im]
    exact hv (Complex.ext h1 h2)
  unfold cross at h
  refine ⟨(v.re * w.re + v.im * w.im) / (v.re ^ 2 + v.im ^ 2), ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
    linear_combination (-v.im) * h
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp
    linear_combination v.re * h

open scoped Classical in
/-- In strictly convex position, two distinct chords with the same vector `v ≠ 0` do not lie
on a common line. -/
theorem no_two_on_line {S : Set ℂ} (hS : StrictConvexPosition S) {v a1 a2 : ℂ} (hv : v ≠ 0)
    (h1 : a1 ∈ S) (h1' : a1 + v ∈ S) (h2 : a2 ∈ S) (h2' : a2 + v ∈ S) (hne : a1 ≠ a2)
    {t : ℝ} (ht : a2 = a1 + (t : ℂ) * v) : False := by
  have hv1 : ∀ a : ℂ, a ≠ a + v := fun a e => hv (by simpa using e.symm)
  rcases lt_trichotomy t 0 with h | h | h
  · refine not_weighted hS h1 h2 h1' h2 hne (hv1 a1) hne (α := 1) (β := -t) (γ := 0)
      zero_le_one (by linarith) le_rfl (by linarith) ?_
    rw [ht]
    push_cast
    ring
  · apply hne
    rw [ht, h]
    simp
  · refine not_weighted hS h2 h1 h2' h1 hne.symm (hv1 a2) hne.symm (α := 1) (β := t) (γ := 0)
      zero_le_one h.le le_rfl (by linarith) ?_
    rw [ht]
    push_cast
    ring

open scoped Classical in
/-- In strictly convex position there are no three chords `a i, a i + v` with the same vector
`v ≠ 0`: here with `a 2` between `a 1` and `a 3` in the direction across `v`. -/
theorem no_three_sorted {S : Set ℂ} (hS : StrictConvexPosition S) {v a1 a2 a3 : ℂ} (hv : v ≠ 0)
    (h1 : a1 ∈ S) (h1' : a1 + v ∈ S) (h2 : a2 ∈ S) (h2' : a2 + v ∈ S) (h3 : a3 ∈ S)
    (h3' : a3 + v ∈ S) (n12 : a1 ≠ a2) (_n13 : a1 ≠ a3) (n23 : a2 ≠ a3)
    (hle1 : cross v a1 ≤ cross v a2) (hle2 : cross v a2 ≤ cross v a3) : False := by
  have hv1 : ∀ a : ℂ, a + v ≠ a := fun a e => hv (by simpa using e)
  rcases eq_or_lt_of_le (hle1.trans hle2) with heq | hlt
  · have h0 : cross v (a2 - a1) = 0 := by
      rw [cross_sub_right]
      linarith
    obtain ⟨t, ht⟩ := exists_real_mul_of_cross_eq_zero hv h0
    exact no_two_on_line hS hv h1 h1' h2 h2' n12 (t := t) (by rw [← ht]; ring)
  · obtain ⟨α, hα⟩ : ∃ α, α = cross v a3 - cross v a2 := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = cross v a2 - cross v a1 := ⟨_, rfl⟩
    have hα0 : 0 ≤ α := by rw [hα]; linarith
    have hβ0 : 0 ≤ β := by rw [hβ]; linarith
    have hαβ : 0 < α + β := by rw [hα, hβ]; linarith
    have h0 : cross v ((α : ℂ) * a1 + (β : ℂ) * a3 - ((α + β : ℝ) : ℂ) * a2) = 0 := by
      have e : cross v ((α : ℂ) * a1 + (β : ℂ) * a3 - ((α + β : ℝ) : ℂ) * a2) =
          α * cross v a1 + β * cross v a3 - (α + β) * cross v a2 := by
        simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero]
        ring
      rw [e, hα, hβ]
      ring
    obtain ⟨Λ, hΛ⟩ := exists_real_mul_of_cross_eq_zero hv h0
    rcases le_or_gt Λ 0 with hneg | hpos
    · refine not_weighted hS h2 h1 h3 h2' n12.symm n23 (hv1 a2).symm (α := α) (β := β)
        (γ := -Λ) hα0 hβ0 (by linarith) (by linarith) ?_
      push_cast
      push_cast at hΛ
      linear_combination (-1 : ℂ) * hΛ
    · refine not_weighted hS h2' h1' h3' h2 (fun e => n12 (add_right_cancel e).symm)
        (fun e => n23 (add_right_cancel e)) (hv1 a2) (α := α) (β := β) (γ := Λ) hα0 hβ0
        hpos.le (by linarith) ?_
      push_cast
      push_cast at hΛ
      linear_combination (-1 : ℂ) * hΛ

open scoped Classical in
/-- In strictly convex position there are no three chords with the same vector `v ≠ 0`. -/
theorem no_three {S : Set ℂ} (hS : StrictConvexPosition S) {v a1 a2 a3 : ℂ} (hv : v ≠ 0)
    (h1 : a1 ∈ S) (h1' : a1 + v ∈ S) (h2 : a2 ∈ S) (h2' : a2 + v ∈ S) (h3 : a3 ∈ S)
    (h3' : a3 + v ∈ S) (n12 : a1 ≠ a2) (n13 : a1 ≠ a3) (n23 : a2 ≠ a3) : False := by
  rcases le_total (cross v a1) (cross v a2) with h12 | h12 <;>
    rcases le_total (cross v a2) (cross v a3) with h23 | h23 <;>
    rcases le_total (cross v a1) (cross v a3) with h13 | h13
  · exact no_three_sorted hS hv h1 h1' h2 h2' h3 h3' n12 n13 n23 h12 h23
  · exact no_three_sorted hS hv h1 h1' h2 h2' h3 h3' n12 n13 n23 h12 h23
  · exact no_three_sorted hS hv h1 h1' h3 h3' h2 h2' n13 n12 n23.symm h13 h23
  · exact no_three_sorted hS hv h3 h3' h1 h1' h2 h2' n13.symm n23.symm n12 h13 h12
  · exact no_three_sorted hS hv h2 h2' h1 h1' h3 h3' n12.symm n23 n13 h12 h13
  · exact no_three_sorted hS hv h2 h2' h3 h3' h1 h1' n23 n12.symm n13.symm h23 h13
  · exact no_three_sorted hS hv h3 h3' h2 h2' h1 h1' n23.symm n13.symm n12.symm h23 h12
  · exact no_three_sorted hS hv h3 h3' h2 h2' h1 h1' n23.symm n13.symm n12.symm h23 h12

open scoped Classical in
/-- In strictly convex position a vector `v ≠ 0` equals `b - a` for at most two pairs
`(a, b)` of points. -/
theorem card_pairs_le_two {C : Finset ℂ} (hC : StrictConvexPosition (C : Set ℂ)) {v : ℂ}
    (hv : v ≠ 0) : #((C ×ˢ C).filter fun q => q.2 - q.1 = v) ≤ 2 := by
  by_contra hcon
  obtain ⟨q1, hq1, q2, hq2, q3, hq3, n12, n13, n23⟩ := two_lt_card.1 (not_le.1 hcon)
  simp only [mem_filter, mem_product] at hq1 hq2 hq3
  have e1 : q1.2 = q1.1 + v := by rw [← hq1.2]; ring
  have e2 : q2.2 = q2.1 + v := by rw [← hq2.2]; ring
  have e3 : q3.2 = q3.1 + v := by rw [← hq3.2]; ring
  refine no_three hC hv (mem_coe.2 hq1.1.1) (e1 ▸ mem_coe.2 hq1.1.2) (mem_coe.2 hq2.1.1)
    (e2 ▸ mem_coe.2 hq2.1.2) (mem_coe.2 hq3.1.1) (e3 ▸ mem_coe.2 hq3.1.2) ?_ ?_ ?_
  · exact fun h => n12 (Prod.ext h (by rw [e1, e2, h]))
  · exact fun h => n13 (Prod.ext h (by rw [e1, e3, h]))
  · exact fun h => n23 (Prod.ext h (by rw [e2, e3, h]))

end RareDistances.AnchorsAux
