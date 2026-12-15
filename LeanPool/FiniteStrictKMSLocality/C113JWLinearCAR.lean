/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JWLinear

/-! Norm and anticommutator of a linear Majorana combination. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

noncomputable section

namespace C113
namespace JW

variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [Ring B] [Algebra ℂ B]

omit [DecidableEq ι] in
/-- CAR give the anticommutator of arbitrary linear Majoranas by the bilinear dot product. -/
theorem MajoranaCAR.combination_anticommutator {c : ι → B} (hc : MajoranaCAR c)
    (u v : ι → ℂ) :
    majoranaCombination c u * majoranaCombination c v +
      majoranaCombination c v * majoranaCombination c u =
        ((2 : ℂ) * ∑ i, u i * v i) • (1 : B) := by
  classical
  unfold majoranaCombination
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
    smul_smul,
    Finset.sum_smul]
  rw [Finset.sum_comm (f := fun i j => (v i * u j) • (c j * c i)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [← Finset.sum_add_distrib, mul_comm (v _) (u i), ← smul_add, hc.anticommutator]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, smul_smul, mul_comm (u i * v i)]
  · intro j hj hji
    rw [ite_eq_right (Ne.symm hji), smul_zero]
  · simp

/-- Physical linear jumps with a unit squared coefficient norm have the source anticommutator. -/
theorem physicalMajoranaCombination_normalized_car (n : ℕ) (v : Fin (2 * n + 1 + 1) → ℂ)
    (hv : (∑ i, v i * star (v i)) = 1) :
    let L := majoranaCombination (physicalMajorana n) v
    L * Lᴴ + Lᴴ * L = (2 : ℂ) • (1 : SpinMatrix (n + 1)) := by
  dsimp only
  rw [physicalMajoranaCombination_adjoint, (physicalMajorana_car n).combination_anticommutator,
    hv, mul_one]

end JW
end C113
