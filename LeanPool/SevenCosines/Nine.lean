/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Real
public import LeanPool.SevenCosines.Viete

/-! # Constraints from small root-of-unity configurations -/

@[expose] public section

namespace Sept
noncomputable section

theorem pack {a b : ℝ} (hab : a * b ≠ 0) {s : Set ℝ} [Finite s] [Nontrivial s]
    (hs : s ⊆ solutions a b) :
    ∃ (w z : s → Qbar) (A B : Qbar) (n : ℕ),
      (A : ℂ) = 2 * (a : ℂ) ∧ (B : ℂ) = b ∧
      Line (tr ∘ w) (tr ∘ z) A B ∧ 0 < n ∧
      (∀ i, w i ^ (4 * n) = 1) ∧ (∀ i, z i ^ (4 * n) = 1) ∧
      ∀ i, ((tr (w i) : Qbar) : ℂ) = 2 * ((i.val : ℝ) : ℂ) := by
  obtain ⟨w, n, hn, hw, hx⟩ := common (fun i : s ↦ i.val) (fun i ↦ (hs i.prop).1)
  obtain ⟨z, m, hm, hz, hy⟩ := common (fun i : s ↦ a + b * i.val) (fun i ↦ (hs i.prop).2)
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hinj : Function.Injective (tr ∘ w) := by
    intro i j h
    apply Subtype.ext
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [← hx i, ← hx j]
    exact congrArg (fun t : Qbar ↦ (t : ℂ)) h
  obtain ⟨A, B, hA, hB, L⟩ := lift_line (a := 2 * (a : ℂ)) (b := (b : ℂ))
    (y := tr ∘ z) hinj (by simp [ha]) (by simp [hb]) (by
      intro i
      simp only [Function.comp_apply, hx, hy, Complex.ofReal_add, Complex.ofReal_mul]
      ring)
  refine ⟨w, z, A, B, n * m, hA, hB, L, Nat.mul_pos hn hm, fun i ↦ ?_, fun i ↦ ?_, hx⟩
  · rw [show 4 * (n * m) = n * (4 * m) by ring, pow_mul, hw, one_pow]
  · rw [show 4 * (n * m) = m * (4 * n) by ring, pow_mul, hz, one_pow]

theorem realNine {a b : ℝ} (hab : a * b ≠ 0) : (solutions a b).encard ≤ 9 := by
  classical
  by_contra! h
  have h10 : (↑(10 : ℕ) : ℕ∞) ≤ (solutions a b).encard := by
    generalize (solutions a b).encard = k at *
    cases k with
    | top => exact le_top
    | coe k =>
      have : 9 < k := by exact_mod_cast h
      exact_mod_cast this
  obtain ⟨s, hs, hc⟩ := Set.exists_subset_encard_eq h10
  have := (Set.finite_of_encard_eq_coe hc).fintype
  rw [Set.encard, ENat.card_eq_coe_fintype_card] at hc
  have hs10 : Fintype.card s = 10 := by exact_mod_cast hc
  have : Nontrivial s := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, z, A, B, n, -, -, L, hn, hw, hz, -⟩ := pack hab hs
  have : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ
  have hb := boundNine L w z n hn hw hz (fun _ ↦ rfl) (fun _ ↦ rfl)
  omega

end
end Sept
