/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Sharp

/-! # Characterization of the exceptional lines -/

@[expose] public section

namespace Sept
noncomputable section

theorem model_upper (e : Bool) : (solutions (-slope e / 2) (slope e)).encard ≤ 7 := by
  classical
  let p := slope e
  have hp : p ^ 2 = p + 1 := by
    have H : phi ^ 2 = phi + 1 := by
      unfold phi; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    unfold p slope
    cases e <;> simp [phi_inv] <;> nlinarith
  have hp' : p ≠ 0 := by intro hh; simp [hh] at hp
  have hab : (-p / 2) * p ≠ 0 := mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hp') (by norm_num)) hp'
  let s := solutions (-p / 2) p
  have h0 : 0 ∈ s := by
    have hZ : (0 : ℝ) ∈ C := by
      have hh := c_flip 15
      norm_num at hh
      rw [show (0 : ℝ) = c 15 by linarith]
      exact c_mem _
    have hM : p / 2 ∈ C := by
      unfold p
      cases e
      · rw [show slope false = 2 * c 6 from c6.symm, mul_div_cancel_left₀ _ (by norm_num)]
        exact c_mem _
      · rw [show slope true = 2 * c 18 from c18.symm, mul_div_cancel_left₀ _ (by norm_num)]
        exact c_mem _
    exact ⟨hZ, by simpa [neg_div] using neg_mem hM⟩
  have h1 : (1 / 2 : ℝ) ∈ s := by
    refine ⟨by rw [← c10]; exact c_mem _, ?_⟩
    rw [show -p / 2 + p * (1 / 2) = 0 by ring]
    exact h0.1
  have fs : s.Finite := Set.finite_of_encard_le_coe (k := 9) (realNine hab)
  let : Fintype s := fs.fintype
  have H : Nontrivial s := ⟨⟨⟨_, h0⟩, ⟨_, h1⟩, by simp⟩⟩
  obtain ⟨w, z, A, B, n, hA, hB, L, hn, hw, hz, hx⟩ := pack hab (s := s) (Set.Subset.refl _)
  have he : A = -B := by
    apply Subtype.ext
    rw [hA, IntermediateField.coe_neg, hB]
    push_cast; ring
  subst A
  have hq : B ^ 2 = B + 1 := by
    apply Subtype.ext
    simp [hB, ← Complex.ofReal_pow, hp]
  have hi : ∃ i, (tr ∘ w) i = 0 := by
    refine ⟨⟨0, h0⟩, Subtype.ext ?_⟩
    simp [hx]
  have hj : ∃ i, (tr ∘ w) i = 1 := by
    refine ⟨⟨1 / 2, h1⟩, Subtype.ext ?_⟩
    norm_num [hx]
  have : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ
  have h7 := gold_bound B hq L hi hj w z n hn hw hz (fun _ ↦ rfl) (fun _ ↦ rfl)
  change s.encard ≤ 7
  rw [Set.encard, ENat.card_eq_coe_fintype_card]
  exact_mod_cast h7

/-- The set of rational-angle cosine points satisfying the normalized intercept equation. -/
def grid (p q : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ C ∧ z.2 ∈ C ∧ q * z.1 + p * z.2 = p * q / 2}
/-- The condition that the normalized grid of cosine points has cardinality at most seven. -/
def Bounded (p q : ℝ) := (grid p q).encard ≤ 7
variable {p q p' q' : ℝ}
theorem Bounded.swap (h : Bounded p q) : Bounded q p := by
  apply le_trans _ h
  apply Set.encard_le_encard_of_injOn (f := Prod.swap) _ Prod.swap_injective.injOn
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  refine ⟨hy, hx, ?_⟩
  change p * x + q * y = q * p / 2 at hxy
  change q * y + p * x = p * q / 2
  rw [add_comm, hxy, mul_comm]

theorem Bounded.neg (h : Bounded p q) : Bounded (-p) q := by
  apply le_trans _ h
  apply Set.encard_le_encard_of_injOn (f := fun z : ℝ × ℝ ↦ (-z.1, z.2))
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    refine ⟨neg_mem hx, hy, ?_⟩
    change q * x + (-p) * y = (-p) * q / 2 at hxy
    change q * (-x) + p * y = p * q / 2
    linear_combination -hxy
  · rintro ⟨x, y⟩ _ ⟨u, v⟩ _; simp

theorem Bounded.congr (h : Bounded p q) (hp : |p'| = |p|) (hq : |q'| = |q|) :
    Bounded p' q' := by
  rcases abs_eq_abs.mp hp with rfl | rfl <;> rcases abs_eq_abs.mp hq with rfl | rfl
  · exact h
  · exact h.swap.neg.swap
  · exact h.neg
  · exact h.neg.swap.neg.swap

theorem modelBounded (e : Bool) : Bounded 1 (-slope e) := by
  apply le_trans _ (model_upper e)
  apply Set.encard_le_encard_of_injOn (f := Prod.fst)
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    change -slope e * x + 1 * y = 1 * (-slope e) / 2 at hxy
    change x ∈ C ∧ -slope e / 2 + slope e * x ∈ C
    rw [show -slope e / 2 + slope e * x = y by linear_combination -hxy]
    exact ⟨hx, hy⟩
  · rintro ⟨x, y⟩ ⟨_, _, h⟩ ⟨x', y'⟩ ⟨_, _, h'⟩ he
    simp only at he h h'
    subst x'
    congr 1
    linear_combination h - h'

theorem specialBounded {a b : ℝ} (h : Special a b) : Bounded (-2 * (a / b)) (2 * a) := by
  have P (e : Bool) (hh : ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, |(-slope e)|}) :
      Bounded (-2 * (a / b)) (2 * a) := by
    have H := Set.ext_iff.mp hh
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at H
    have h1 := (H 1).mpr (Or.inl rfl)
    have h2 := (H |(-slope e)|).mpr (Or.inr rfl)
    have h3 := (H (2 *|a|)).mp (Or.inl rfl)
    have h4 := (H (2 *|a / b|)).mp (Or.inr rfl)
    have h5 : (2 *|a / b| = 1 ∧ 2 *|a| = |(-slope e)|) ∨
        (2 *|a| = 1 ∧ 2 *|a / b| = |(-slope e)|) := by grind
    rcases h5 with h5|h5
    · apply (modelBounded e).congr <;> simp only [abs_mul, abs_neg, abs_one,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at * <;> first | exact h5.1 | exact h5.2
    · apply (modelBounded e).swap.congr <;> simp only [abs_mul, abs_neg, abs_one,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at * <;> first | exact h5.1 | exact h5.2
  have hp := lt_trans (show (0 : ℝ) < 1 by norm_num) phi_gt
  rcases h with h | h
  · apply P false
    simpa [slope, abs_of_pos hp] using h
  · apply P true
    simpa [slope, abs_of_pos hp] using h

theorem special_exact {a b : ℝ} (hab : a * b ≠ 0) (h : Special a b) :
    (solutions a b).encard = 7 := by
  apply le_antisymm _ (special_lower hab h)
  apply le_trans _ (specialBounded h)
  apply Set.encard_le_encard_of_injOn (f := fun x ↦ (x, a + b * x))
  · intro x hx
    refine ⟨hx.1, hx.2, ?_⟩
    change 2 * a * x + (-2 * (a / b)) * (a + b * x) = (-2 * (a / b)) * (2 * a) / 2
    have hb := right_ne_zero_of_mul hab
    field_simp
    ring
  · exact fun _ _ _ _ h ↦ (Prod.mk.inj h).1

end
end Sept
