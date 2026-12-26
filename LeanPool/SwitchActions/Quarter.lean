/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.Correlation

/-!
# Support of the sign derivative

A nonzero sum forces each translation multiplier to be one. At equality the support of the
ordinary difference is exactly a coset.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Points at which translating the argument changes the value. -/
def changes (g : G → ℤ) (u : G) : Finset G :=
  Finset.univ.filter fun x => g (x + u) ≠ g x

omit [Fintype G] in
lemma sign_eq (g : G → ℤ) (sgn : ∀ x, g x = 1 ∨ g x = -1) (u x : G) :
    g (x + u) ≠ g x ↔ g x * g (x + u) = -1 := by
  rcases sgn x with h | h <;> rcases sgn (x + u) with k | k <;> simp [k, h]

lemma count_change (g : G → ℤ) (sgn : ∀ x, g x = 1 ∨ g x = -1) (u : G) :
    2 * ((changes g u).card : ℤ) + corr g u = (Fintype.card G : ℤ) := by
  have one (x : G) : (2 : ℤ) * (if g (x + u) ≠ g x then 1 else 0) + g x * g (x + u) = 1 := by
    rcases sgn x with h | h <;> rcases sgn (x + u) with k | k <;> simp [k, h]
  have all := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => one x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at all
  simpa [changes, Finset.card_filter, corr] using all

lemma nonzero_period {q : G → ℤ} (nz : (∑ x, q x) ≠ 0)
    (v : G) (scale : ∃ k : ℤ, ∀ x, q (x + v) = q x * k) :
    ∀ x, q (x + v) = q x := by
  obtain ⟨k, h⟩ := scale
  have e : (∑ x, q x) * k = (∑ x, q x) * 1 := by
    rw [Finset.sum_mul, mul_one]
    exact (Finset.sum_congr rfl (fun x _ => (h x).symm)).trans (Equiv.sum_comp (Equiv.addRight v) q)
  have hk : k = 1 := mul_left_cancel₀ nz e
  simpa only [hk, mul_one] using h

variable (two : ∀ x : G, x + x = 0)

open scoped Classical in
include two in
theorem tight_changes (g : G → ℤ) (sgn : ∀ x, g x = 1 ∨ g x = -1)
    {u : G} (nz : u ≠ 0) (H : AddSubgroup G)
    (mult : ∀ v ∈ H, ∃ k : ℤ, ∀ x, g (x + v) * g (x + v + u) = (g x * g (x + u)) * k)
    (cnz : corr g u ≠ 0) (size : (changes g u).card = Fintype.card H) :
    u ∈ H ∧ ∀ x y, g (x + u) ≠ g x → g (y + u) ≠ g y → x + y ∈ H := by
  have cover (a : G) (ha : g (a + u) ≠ g a) :
      moved (flip u (onBlock H a)) = changes g u := by
    apply Finset.eq_of_subset_of_card_le _ (size.trans (block_card two H nz a).symm).le
    intro z hz
    have mem : z + a ∈ H := by simpa [onBlock] using (move_flip nz _).mp hz
    have per := nonzero_period (q := fun x => g x * g (x + u)) cnz (z + a) (mult _ mem) a
    change g (a + (z + a)) * g (a + (z + a) + u) = _ at per
    rw [← add_assoc, add_right_comm a z a, two, zero_add] at per
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sign_eq g sgn u z).mpr
      (per.trans ((sign_eq g sgn u a).mp ha))⟩
  have diff (x y : G) (hx : g (x + u) ≠ g x) (hy : g (y + u) ≠ g y) : x + y ∈ H := by
    have h : x ∈ moved (flip u (onBlock H y)) := by rw [cover y hy]; simp [changes, hx]
    simpa [onBlock] using (move_flip nz _).mp h
  obtain ⟨z, hz⟩ :=
    Finset.card_pos.mp (size.symm ▸ Fintype.card_pos (α := H) : 0 < (changes g u).card)
  have hz' := (Finset.mem_filter.mp hz).2
  have ok := diff z (z + u) hz' (by rw [shift_twice two]; exact Ne.symm hz')
  rw [← add_assoc, two, zero_add] at ok
  exact ⟨ok, diff⟩

end
end DiscreteTheory.Motion
