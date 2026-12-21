/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.DMasking

/-! The stencil's parity bits are exactly jointly uniform on every revealed
A-word fiber. No condition is imposed on the spacing or number of B rows. -/

@[expose] public section
namespace A62U12
/-- Product of signs of the marked stencil coordinates that hit row `r`. -/
def rowSign {k : ℕ} (D : Finset (ℤ × Fin k)) (z : D → Bool) (r : ℤ) : ℤ :=
  ∏ q : D, if leftSite r q.val.2 = q.val.1 ∨ rightSite r q.val.2 = q.val.1
    then bitSign (z q) else 1

theorem row_product_character {k : ℕ} (R : Finset ℤ) (D : Finset (ℤ × Fin k)) (z : D → Bool) :
    (∏ r ∈ R, rowSign D z r) =
    character (fun q : D => (hitRows R q.val.2 q.val.1).card) z := by
  unfold rowSign character; rw [Finset.prod_comm]
  apply Finset.prod_congr rfl; intro q _
  rw [← Finset.prod_filter]; simp [hitRows]

theorem rowSign_sq {k : ℕ} (D : Finset (ℤ × Fin k)) (z : D → Bool) (r : ℤ) :
    rowSign D z r ^ 2 = 1 := by
  unfold rowSign; rw [← Finset.prod_pow]
  apply Finset.prod_eq_one; intro q _
  split <;> simp [bitSign]

theorem observation_fiber_uniform {k : ℕ} (S A : Finset ℤ) (hA : A.card < 2 * k)
    (D : Finset (ℤ × Fin k))
    (hd : ∀ r ∈ S, ∀ j : Fin k, (leftSite r j,j) ∈ D ∧ (rightSite r j,j) ∈ D)
    (w : (D → Bool) → ℤ)
    (hw : ∀ z z', (∀ q : D, q.val.1 ∈ A → z q = z' q) → w z = w z')
    (b : ℤ → Bool) :
    (2:ℤ)^S.card * (∑ z, if ∀ r ∈ S, rowSign D z r = bitSign (b r) then w z else 0)
    = ∑ z, w z := by
  classical
  have calcProd (z : D → Bool) :
      (∏ r ∈ S, (1+bitSign (b r)*rowSign D z r)) =
      if ∀ r ∈ S, rowSign D z r = bitSign (b r) then (2:ℤ)^S.card else 0 := by
    have bs (r : ℤ) : bitSign (b r)^2 = 1 := by cases h : b r <;> decide
    split_ifs with h
    · calc
        _ = ∏ _ ∈ S, (2:ℤ) := by
          apply Finset.prod_congr rfl; intro r hr
          rw [h r hr,← sq,bs]; norm_num
        _ = _ := by simp
    · push Not at h; obtain ⟨r,hr,hn⟩ := h
      apply Finset.prod_eq_zero hr
      have hsq := rowSign_sq D z r
      have h1 : bitSign (b r) = 1 ∨ bitSign (b r) = -1 := by cases h : b r <;> decide
      have h2 : rowSign D z r = 1 ∨ rowSign D z r = -1 := by
        have : (rowSign D z r-1)*(rowSign D z r+1)=0 := by linarith only [hsq]
        rcases mul_eq_zero.mp this with hh|hh <;> omega
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp_all
  calc
    _ = ∑ z, w z * (∏ r ∈ S, (1+bitSign (b r)*rowSign D z r)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
      rw [calcProd]; split_ifs <;> ring
    _ = ∑ R ∈ S.powerset, (∏ r ∈ R, bitSign (b r)) *
        ∑ z, w z * (∏ r ∈ R, rowSign D z r) := by
      simp only [Finset.prod_one_add, Finset.mul_sum, Finset.prod_mul_distrib]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro R _
      apply Finset.sum_congr rfl; intro z _; ring
    _ = _ := by
      rw [Finset.sum_eq_single (∅ : Finset ℤ)]
      · simp
      · intro R hR hn
        have can := stencil_fiber_cancellation R A (Finset.ne_empty_iff_nonempty.mpr hn) hA D
          (fun a j he => by
            obtain ⟨r,hr⟩ := he; obtain ⟨hr,hh⟩ := Finset.mem_filter.mp hr
            have h := hd r ((Finset.mem_powerset.mp hR) hr) j
            rcases hh with hLeft | hRight
            · subst a
              exact h.1
            · subst a
              exact h.2) w hw
        simp only [row_product_character,can,mul_zero]
      · simp
end A62U12
