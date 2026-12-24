/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ExactCommand

/-! # Exact optimal uncoded fair payload recovery, including ties and randomized rules -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 Finset
open scoped ENNReal
/-- Success on a uniform uncoded command g and independent sole thermal write
noise z when the decoder is given the *entire exact* held group element g+z. -/
def uncodedFair {d : ℕ} (w : ℤ → ℝ≥0∞) (D : G d → G d → ℝ≥0∞) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ d)⁻¹ * ∑ g, ∑ z, integerCharge w d z * D (g + z) g

/-- Reindexing the actual fair-input experiment exposes the translated posterior. -/
theorem uncoded_joint {d : ℕ} (w : ℤ → ℝ≥0∞) (D : G d → G d → ℝ≥0∞) :
    uncodedFair w D = ((2 : ℝ≥0∞) ^ d)⁻¹ * ∑ y, ∑ g, integerCharge w d (y - g) * D y g :=
  by
  unfold uncodedFair; congr 1
  rw [sum_comm (f := fun y g : G d => integerCharge w d (y - g) * D y g)]
  apply sum_congr rfl; intro g _
  let F := fun y : G d => integerCharge w d (y - g) * D y g
  simpa [F] using Equiv.sum_comp (Equiv.addLeft g) F

/-- Revealing the entire held charge cannot make the optimal uncoded success
exceed the largest atom of the original noise. -/
theorem uncoded_upper {d : ℕ} (w : ℤ → ℝ≥0∞) (D : G d → G d → ℝ≥0∞)
    (norm : ∀ y, ∑ g, D y g ≤ 1) (bound : ℝ≥0∞) (hb : ∀ z, integerCharge w d z ≤ bound) :
    uncodedFair w D ≤ bound := by
  classical
  rw [uncoded_joint]
  calc
    _ ≤ ((2 : ℝ≥0∞) ^ d)⁻¹ * ∑ _ : G d, bound :=
      by
      apply mul_le_mul_right; apply sum_le_sum; intro y _
      calc
        _ ≤ ∑ g, bound * D y g := sum_le_sum fun g _ => mul_le_mul_left (hb _) _
        _ = bound * (∑ g, D y g) := (mul_sum ..).symm
        _ ≤ bound := by simpa only [mul_one] using mul_le_mul_right (norm y) bound
    _ = bound := by
      simp [G, ZMod.card, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by positivity : (2 : ℝ≥0∞) ^ d ≠ 0)
            (by finiteness : (2 : ℝ≥0∞) ^ d ≠ ⊤)]

/-- Every guessed noise atom is attained exactly by subtracting it from the
held charge. Choosing a maximal atom therefore achieves the upper bound. -/
def guessShift {d : ℕ} (z : G d) (y g : G d) : ℝ≥0∞ :=
  if y - z = g then 1 else 0

theorem guessShift_success {d : ℕ} (w : ℤ → ℝ≥0∞) (z : G d) :
    (∀ y, ∑ g, guessShift z y g = 1) ∧ uncodedFair w (guessShift z) = integerCharge w d z :=
  by
  constructor
  · intro y; simp [guessShift]
  · rw [uncoded_joint]
    simp [guessShift, mul_ite, G, ZMod.card, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity : (2 : ℝ≥0∞) ^ d ≠ 0)
          (by finiteness : (2 : ℝ≥0∞) ^ d ≠ ⊤)]

/-- For the exact whole-charge experiment, the optimum is attained and equals
the greatest native point mass, and hence obeys the manuscript's parity bound. -/
theorem optimal_fair_command {d : ℕ} (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) :
    ∃ z : G d,
      (∀ y, ∑ g, guessShift z y g = 1) ∧
        uncodedFair w (guessShift z) = integerCharge w d z ∧
          integerCharge w d z ≤ parityPeak w ^ d ∧
            ∀ D : G d → G d → ℝ≥0∞,
              (∀ y, ∑ g, D y g ≤ 1) → uncodedFair w D ≤ integerCharge w d z :=
  by
  obtain ⟨z, _, h⟩ :=
    Finset.exists_max_image (univ : Finset (G d)) (integerCharge w d) univ_nonempty
  exact
    ⟨z, (guessShift_success w z).1, (guessShift_success w z).2, charge_atom_parity w hw d z,
      fun D n => uncoded_upper w D n _ (fun g => h g (mem_univ _))⟩
end C200.Physical.Patch.Array
