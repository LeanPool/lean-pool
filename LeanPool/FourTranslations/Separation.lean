/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Span

/-! # When can the two rational spans meet?

A common nonzero vector would put the quotient of any two sides in
the field of their turns. Its squared modulus remains nonnegative
under every conjugation. For the exceptional orders 4 and 12 we
only need to exclude this if the polygons have parallel sides.
-/
@[expose] public section

namespace FourTranslations
open Conjugates UnitSigns
open scoped Real
noncomputable section

private def Over (A : Subfield ℝ) (z : ℂ) := z.re ∈ A ∧ z.im ∈ A

namespace Over
variable {A : Subfield ℝ} {z w : ℂ}

private theorem one : Over A 1 := by simp [Over, A.zero_mem, A.one_mem]
private theorem add (a : Over A z) (b : Over A w) : Over A (z + w) :=
  ⟨A.add_mem a.1 b.1, A.add_mem a.2 b.2⟩
private theorem sub (a : Over A z) (b : Over A w) : Over A (z - w) :=
  ⟨A.sub_mem a.1 b.1, A.sub_mem a.2 b.2⟩
private theorem mul (a : Over A z) (b : Over A w) : Over A (z * w) := by
  constructor
  · rw [Complex.mul_re]
    exact A.sub_mem (A.mul_mem a.1 b.1) (A.mul_mem a.2 b.2)
  · rw [Complex.mul_im]
    exact A.add_mem (A.mul_mem a.1 b.2) (A.mul_mem a.2 b.1)
private theorem div (a : Over A z) (b : Over A w) : Over A (z / w) := by
  have e : Complex.normSq w ∈ A := by
    rw [Complex.normSq_apply]
    exact A.add_mem (A.mul_mem b.1 b.1) (A.mul_mem b.2 b.2)
  rw [div_eq_mul_inv]
  exact a.mul ⟨by rw [Complex.inv_re]; exact A.div_mem b.1 e,
    by rw [Complex.inv_im]; simp only [neg_div]; exact A.neg_mem (A.div_mem b.2 e)⟩

private theorem pow (a : Over A z) (i : ℕ) : Over A (z ^ i) := by
  induction i with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul a

private theorem normal {n : ℕ} {r : ℂ} (hr : r ≠ 0)
    (h : 2 / (n : ℝ) ∈ allowed A) (hx : z ∈ radii n r) (i : ℕ) :
    Over A (z / side n r i) := by
  have t : Over A (step n) := h
  have g : Over A (z / r) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      change Over A (r * step n ^ (j : ℕ) / r)
      rw [mul_div_cancel_left₀ _ hr]; exact t.pow _
    | zero => simp [Over, A.zero_mem]
    | add x y _ _ a b => rw [add_div]; exact a.add b
    | smul a x _ b =>
      rw [Rat.smul_def, mul_div_assoc]
      exact mul ⟨by exact SubfieldClass.ratCast_mem A a, by simp [A.zero_mem]⟩ b
  rw [side_eq, mul_assoc, div_mul_eq_div_div]
  exact g.div ((t.sub one).mul (t.pow _))

private theorem quotient {m n : ℕ} {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hm : 2 / (m : ℝ) ∈ allowed A) (hn : 2 / (n : ℝ) ∈ allowed A)
    (hz : z ≠ 0) (p : z ∈ radii m r) (q : z ∈ radii n s) (i j : ℕ) :
    Over A (side n s j / side m r i) := by
  have h := (normal hr hm p i).div (normal hs hn q j)
  rwa [div_div_div_cancel_left₀ _ _ hz] at h

private theorem sq_image {E : Type} [Field E] {i j : E →+* ℂ}
    (a : Over (realImage i j) z) : ∃ t : ℝ, Links i j (↑(‖z‖^2 : ℝ)) (↑(t ^ 2 : ℝ)) := by
  obtain ⟨x, hx⟩ := mem_real.mp a.1
  obtain ⟨y, hy⟩ := mem_real.mp a.2
  refine ⟨‖(⟨x, y⟩ : ℂ)‖, ?_⟩
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.ofReal_add, Complex.ofReal_mul]
  exact (hx.mul hx).add (hy.mul hy)
end Over

variable {m n : ℕ} {r s : ℂ}

/-- Sides need only be parallel in the exceptional case. -/
theorem disjoint_radii (hm : 4 ≤ m) (lt : m < n) (hr : r ≠ 0) (hs : s ≠ 0)
    (same : area m r = area n s)
    (exc : m = 4 → n = 12 → ∃ i j, cross (side m r i) (side n s j) = 0) :
    radii m r ⊓ radii n s = ⊥ := by
  have m3 : 3 ≤ m := by omega
  have n3 : 3 ≤ n := by omega
  have area' := normalize (norm_pos_iff.mpr (side_ne m3 hr 0))
    ((side_area m3 r).trans ((congrArg (4 * ·) same).trans (side_area n3 s).symm))
  apply eq_bot_iff.mpr
  intro z hz
  change z = 0
  by_contra nz
  rcases classification m3 lt with h|⟨em, en⟩|⟨u, co, diff⟩
  · omega
  · obtain ⟨i, j, ij⟩ := exc em en
    subst m n
    obtain ⟨A, turn, root, bad⟩ := special
    have h := Over.quotient hr hs (turn 4 (by decide)) (turn 12 (by decide))
      nz hz.1 hz.2 i j
    obtain ⟨t, e⟩ := scaled_of_cross_zero (side_ne m3 hr i) ij
    rw [e, mul_div_cancel_right₀ _ (side_ne m3 hr _)] at h
    have ratio : ‖side 12 s 0‖ / ‖side 4 r 0‖ ∈ A := by
      rw [← side_norm 12 s j, ← side_norm 4 r i, e, norm_mul,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (side_ne m3 hr _)),
        Complex.norm_real, Real.norm_eq_abs]
      rcases abs_choice t with e | e <;> rw [e]
      · exact h.1
      exact A.neg_mem h.1
    have three : (3 : ℝ) ∈ A := by simp
    exact no_root_two bad (A.mul_mem (A.add_mem three root) ratio)
      (four_twelve (by simpa using area'))
  have h : 0 < 4 * (m * n) := by positivity
  obtain ⟨E, inst, i, j, zeta⟩ := pair h co
  have dm : m ∣ 4 * (m * n) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have dn : n ∣ 4 * (m * n) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have a := zeta.reduce h dm
  have b := zeta.reduce h dn
  have k := zeta.reduce h (dvd_mul_right 4 (m * n))
  rw [step_four] at k
  obtain ⟨ε, sign, hI⟩ := k.fourth
  have q := Over.quotient hr hs (Links.real_turn sign hI a (unit_power _ _))
    (Links.real_turn sign hI b (unit_power _ _)) nz hz.1 hz.2 0 0
  obtain ⟨t, ht⟩ := q.sq_image
  rw [norm_div] at ht
  exact opposite m3 n3 (co.of_dvd_right dm) (co.of_dvd_right dn) diff t
    (area_conjugate_sq sign hI a b ht area')

end
end FourTranslations
