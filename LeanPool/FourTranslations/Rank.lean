/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Collapse
public import LeanPool.FourTranslations.Separation

/-! # The rank obstruction for all pairs of regular polygons -/
@[expose] public section

namespace FourTranslations
open Module Conjugates
noncomputable section

variable {m n : ℕ} {r s : ℂ} {V : Space}

/-- The hexagon cannot contain both perpendicular directions of the square.
After cancelling the initial hexagon edge, the two parallel unit vectors
would have sixth powers - 1 and 1. -/
private theorem square_miss (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ i < 2, ∀ j < 6, cross (side 4 r i) (side 6 s j) ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨i, _, hi⟩ := h 0 (by decide)
  obtain ⟨j, _, hj⟩ := h 1 (by decide)
  obtain ⟨a, ha⟩ := scaled_of_cross_zero (side_ne (by decide : 3 ≤ 4) hr 0) hi
  have sq : side 4 r 0 * Complex.I = side 4 r 1 := by
    rw [side_eq, side_eq 4 r 1, pow_zero, mul_one, pow_one, step_four]
  have perp : cross (side 6 s i * Complex.I) (side 6 s j) = 0 := by
    rw [ha, mul_assoc, sq,← Complex.real_smul, cross_comm, cross_smul, cross_comm, hj]
    ring
  rw [side_eq, mul_assoc, side_eq 6 s j, cross_mul] at perp
  have nz := side_ne (by decide : 3 ≤ 6) hs 0
  rw [side_eq, pow_zero, mul_one] at nz
  have per := (mul_eq_zero.mp perp).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))
  have six (k : ℕ) : (step 6 ^ k) ^ 6 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, (step_primitive (by decide : 0 < 6)).pow_eq_one, one_pow]
  have turn : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]; norm_num
  have ne : (step 6 ^ i * Complex.I) ^ 6 = -1 := by rw [mul_pow, six, turn, one_mul]
  have e := cross_zero_unit (by rw [norm_mul, unit_power, Complex.norm_I, mul_one])
    (unit_power _ _) per
  have u := six j
  rcases e with e | e
  · rw [e, ne] at u
    norm_num at u
  rw [e, Even.neg_pow (by decide : Even 6), ne] at u
  norm_num at u

/-- A single missing square direction forces all its quadratic tests to
vanish. The two contributions in the half turn are opposite. -/
theorem Balanced.square_hexagon (b : Balanced V 4 r 6 s) (hr : r ≠ 0) (hs : s ≠ 0) :
    Vanishes V 4 r ∧ radii 6 s ≤ V := by
  classical
  obtain ⟨i, hi, miss⟩ := square_miss hr hs
  have zero : Vanishes V 4 r := by
    intro F G f g d
    have e := b F G f g (side 4 r i)
    rw [moment_at (by decide : 3 ≤ 4) (by decide) hr hi,
      moment, trace_empty miss] at e
    have half : radial 4 r 2 = -r := by
      simpa only [radial_zero] using radial_half (by decide : 0 < 2) r 0
    have neg : test F G (-r) = test F G r := by simp [test]
    have a : test F G (radial 4 r 1) = test F G r := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [radial_zero] at e
        linarith
      change 2 * (test F G (radial 4 r 1) - test F G (radial 4 r 2)) = 0 at e
      rw [half, neg] at e
      linarith
    rw [moment, quadratic_even (by decide : 0 < 2), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [radial_zero, show 0 + 1 = (1 : ℕ) by decide, show 1 + 1 = (2 : ℕ) by decide,
      a, half, neg, sub_self, mul_zero, ite_self, zero_add]
  exact ⟨zero, (b.transfer zero).sixfold hs (by decide : 0 < 1) rfl⟩

/-- The remaining dimension can be represented by an actual side. -/
theorem Vanishes.square_side (h : Vanishes V 4 r) (hr : r ≠ 0) :
    side 4 r 0 ∈ V ∨ side 4 r 1 ∈ V := by
  classical
  have half : radial 4 r 2 = -r := by
    simpa only [radial_zero] using radial_half (by decide : 0 < 2) r 0
  rcases h.signed (by decide) (by decide) hr 1 (by decide) with a | a
  · left
    rwa [side, radial_zero]
  right
  rw [side, half, show - r - radial 4 r 1 = -(radial 4 r 1 + r) by abel]
  exact V.neg_mem a

private theorem excess {A B : Space} [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    [FiniteDimensional ℚ V] (h : A ⊓ B = ⊥) (l : A ≤ V ⊔ B) :
    finrank ℚ A + finrank ℚ ↥(V ⊓ B : Space) ≤ finrank ℚ V := by
  classical
  have t := Submodule.finrank_mono (sup_le l (le_sup_right : B ≤ V ⊔ B))
  have e := Submodule.finrank_sup_add_finrank_inf_eq A B
  have d := Submodule.finrank_sup_add_finrank_inf_eq V B
  rw [h] at e
  simp only [finrank_bot] at e
  omega

private theorem loss {A B : Space} [FiniteDimensional ℚ B]
    (r : ℂ) (hr : r ≠ 0) (l : A ≤ B ⊔ Submodule.span ℚ {r}) :
    finrank ℚ A ≤ finrank ℚ B + 1 := by
  classical
  have t := Submodule.finrank_mono l
  have e := Submodule.finrank_sup_add_finrank_inf_eq B (Submodule.span ℚ {r})
  rw [finrank_span_singleton hr] at e
  omega

private theorem both_loss [FiniteDimensional ℚ V] (hr : r ≠ 0) (hs : s ≠ 0)
    (a : radii m r ≤ V ⊔ Submodule.span ℚ {r})
    (b : radii n s ≤ V ⊔ Submodule.span ℚ {s}) (t : radii m r ⊓ radii n s = ⊥) :
    finrank ℚ (radii m r) + finrank ℚ (radii n s) ≤ finrank ℚ V + 2 := by
  classical
  have l := loss s hs (sup_le (a.trans le_sup_left) (b.trans (sup_le_sup_right le_sup_left _)) :
    radii m r ⊔ radii n s ≤ (V ⊔ Submodule.span ℚ {r}) ⊔ Submodule.span ℚ {s})
  have k := loss r hr (le_refl (V ⊔ Submodule.span ℚ {r}))
  have e := Submodule.finrank_sup_add_finrank_inf_eq (radii m r) (radii n s)
  rw [t, finrank_bot] at e
  omega

private theorem special_rank [FiniteDimensional ℚ V]
    (hr : r ≠ 0) (hs : s ≠ 0) (b : Balanced V 4 r 6 s)
    (t : radii 4 r ⊓ radii 6 s = ⊥) : 3 ≤ finrank ℚ V := by
  classical
  have a : 2 ≤ finrank ℚ (radii 4 r) :=
    (degree_two (by decide : 3 ≤ 4)).trans (degree_bound (by decide) hr)
  obtain ⟨h, q⟩ := b.square_hexagon hr hs
  have z := h.small (by decide) (by decide) hr
  have k := loss r hr (sup_le z (q.trans le_sup_left))
  have e := Submodule.finrank_sup_add_finrank_inf_eq (radii 4 r) (radii 6 s)
  rw [t, finrank_bot] at e
  have a' : 2 ≤ finrank ℚ (radii 6 s) :=
    (degree_two (by decide : 3 ≤ 6)).trans (degree_bound (by decide) hs)
  omega

theorem rank_obstruction [FiniteDimensional ℚ V] (hm : 3 ≤ m) (lt : m < n)
    (hr : r ≠ 0) (hs : s ≠ 0) (same : area m r = area n s)
    (lin : ∀ d, LinearTest m r d = LinearTest n s d) (b : Balanced V m r n s)
    (bound : finrank ℚ V ≤ 3) : m = 4 ∧ n = 6 ∧ 3 ≤ finrank ℚ V := by
  classical
  obtain ⟨em, en⟩ := parity hm lt hr hs lin
  have hm4 : 4 ≤ m := by obtain ⟨_, _⟩ := em; omega
  have hn : 3 ≤ n := by omega
  have dis : radii m r ⊓ radii n s = ⊥ := by
    apply disjoint_radii hm4 lt hr hs same
    intro e g
    by_contra! miss
    have zero : Vanishes V n s := by
      intro F G f u d
      by_cases nz : d = 0
      · subst d
        unfold moment trace
        simp only [zero_cross, ite_true, zero_add]
        rw [Finset.sum_range_sub' (fun i => test F G (radial n s i)), radial_zero, radial_end hn,
          sub_self]
      by_cases any : ∃ i < n, cross d (side n s i) = 0
      · obtain ⟨i, _, a⟩ := any
        rw [← b F G f u]
        apply trace_empty
        intro j hj h
        rw [cross_comm, neg_eq_zero] at a h
        exact miss j i (common_parallel nz h a)
      push Not at any
      exact trace_empty any
    have q := zero.sixfold hs (by decide : 0 < 2) g
    have deg := degree_bound hn hs
    have lo := degree_four (by omega) en
    have mono := Submodule.finrank_mono q
    omega
  by_cases big : 8 ≤ n
  · exfalso
    have lo := (degree_four big en).trans (degree_bound hn hs)
    rcases b.dichotomy hm hn en hs with l | h
    · have k := excess ((inf_comm _ _).trans dis) l
      omega
    have q := b.symm.transfer h
    have e := both_loss hr hs (q.small hm em hr) (h.small hn en hs) dis
    have lo' := (degree_two hm).trans (degree_bound hm hr)
    omega
  have mc : m = 4 := by obtain ⟨_, _⟩ := em; obtain ⟨_, _⟩ := en; omega
  have nc : n = 6 := by obtain ⟨_, _⟩ := en; omega
  subst m n
  exact ⟨rfl, rfl, special_rank hr hs b dis⟩

end
end FourTranslations
