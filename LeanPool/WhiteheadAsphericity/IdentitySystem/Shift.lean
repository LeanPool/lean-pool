/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.AlgebraImports

/-! A finite weighted permutation over a possibly noncommutative semiring.
Only the mixer entries have to commute with the corresponding weights. -/
@[expose] public section

namespace IdentitySystem.Diagrams

variable {D A : Type*} [DecidableEq D] [Semiring A] (σ : Equiv.Perm D) (U : D → A)

/-- The column at x has its weight in row σ x. -/
def shift : Matrix D D A := fun i j => if i = σ j then U j else 0

variable [Fintype D] (M : Matrix D D A)

theorem shift_mul_apply (x y : D) : (shift σ U * M) (σ x) y = U x * M x y := by
  simp [Matrix.mul_apply, shift]

theorem mul_shift_apply (x y : D) : (M * shift σ U) x y = M x (σ y) * U y := by
  simp [Matrix.mul_apply, shift]

/-- Reversing the direction of a step across the mixer preserves its entry
and inverts the coefficient, so both shifts cancel. -/
theorem shift_mul_shift
    (hentry : ∀ x y, M (σ x) y = M x (σ y))
    (hcorner : ∀ x y, M (σ x) y ≠ 0 → U x * U y = 1)
    (hcomm : ∀ x y, Commute (U x) (M (σ x) y)) :
    shift σ U * M * shift σ U = M := by
  ext i y
  obtain ⟨x, rfl⟩ := σ.surjective i
  rw [mul_shift_apply, shift_mul_apply, ← hentry]
  by_cases h : M (σ x) y = 0
  · simp [h]
  · rw [(hcomm x y).eq, mul_assoc, hcorner x y h, mul_one]

theorem shift_mul_sq
    (hentry : ∀ x y, M (σ x) y = M x (σ y))
    (hcorner : ∀ x y, M (σ x) y ≠ 0 → U x * U y = 1)
    (hcomm : ∀ x y, Commute (U x) (M (σ x) y))
    (hM : M * M = 1) :
    (shift σ U * M) ^ 2 = 1 := by
  rw [pow_two, ← mul_assoc, shift_mul_shift σ U M hentry hcorner hcomm, hM]

theorem shift_mul_diag (hdiag : ∀ x, M x (σ x) = 0) (i : D) :
    (shift σ U * M) i i = 0 := by
  obtain ⟨x, rfl⟩ := σ.surjective i
  rw [shift_mul_apply, hdiag, mul_zero]

theorem trace_shift_mul (hdiag : ∀ x, M x (σ x) = 0) :
    Matrix.trace (shift σ U * M) = 0 :=
  Finset.sum_eq_zero fun i _ => shift_mul_diag σ U M hdiag i

/-- Apply the entry conditions over the scalar ring before embedding it.
For the complex group algebra take ρ to be the canonical monoid map. -/
theorem scalar_shift_identities {R G : Type*} [CommSemiring R] [Algebra R A] [Group G]
    (ρ : G →* A) (c : D → G) (J : Matrix D D R)
    (hentry : ∀ x y, J (σ x) y = J x (σ y))
    (hcorner : ∀ x y, J (σ x) y ≠ 0 → c x = (c y)⁻¹)
    (hJ : J * J = 1) (hdiag : ∀ x, J x (σ x) = 0) :
    let S := shift σ (fun x => ρ (c x)⁻¹)
    let M := (algebraMap R A).mapMatrix J
    (S * M) ^ 2 = 1 ∧ Matrix.trace (S * M) = 0 := by
  intro S M
  constructor
  · apply shift_mul_sq
    · exact fun x y => congrArg (algebraMap R A) (hentry x y)
    · intro x y h
      have hxy : J (σ x) y ≠ 0 := fun he =>
        h ((congrArg (algebraMap R A) he).trans (map_zero _))
      rw [← map_mul, hcorner x y hxy, inv_inv, mul_inv_cancel, map_one]
    · exact fun x y => (Algebra.commutes (J (σ x) y) (ρ (c x)⁻¹)).symm
    · dsimp only [M]
      rw [← map_mul, hJ, map_one]
  · exact trace_shift_mul σ _ M fun x =>
      (congrArg (algebraMap R A) (hdiag x)).trans (map_zero _)

end IdentitySystem.Diagrams
