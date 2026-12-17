/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200NativeClock

/-! # Kernel Patch -/

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Jump

/-- Equal proposal weights among all genuine column labels, including those
whose values happen to agree. -/
def equalColumns (I : Type*) [Fintype I] [Nonempty I] : PMF I :=
  PMF.ofFintype (fun _ => (Fintype.card I : ℝ≥0∞)⁻¹)
    (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))

/-- The exact squared step energy per tick on the unclipped integer register. -/
def jumpEnergy {X : Type*} (μ : X → ℝ≥0∞) (K : X → PMF X) (f : X → ℝ) :=
  ∑' x, ∑' y, (μ x * K x y) * Patch.grad f x y

/-- The true Gaussian Metropolis jump energy per tick is exactly the v9
manuscript patch form divided by twice the actual number of columns. -/
theorem patch_energy (n : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) (f : (Fin (n + 3) → ℤ) → ℝ) :
    jumpEnergy (gibbsProduct u T)
        (nativeK u T (equalColumns (Patch.Column n)) (Patch.matrix n)) f =
      ((Fintype.card (Patch.Column n) : ℝ≥0∞)⁻¹ * 2⁻¹) *
        (∑' x, Patch.sparseDensity n (gibbsProduct u T) f x) :=
  by
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro x
  unfold nativeK
  rw [show (∑' y, _) = _ from
      row_energy (gibbsProduct u T) (equalColumns (Patch.Column n)) (Patch.matrix n) f x
        (gibbs_valid u hT x).1 (gibbs_valid u hT x).2]
  simp only [equalColumns, PMF.ofFintype_apply, tsum_fintype, Patch.sparseDensity,
    Finset.mul_sum, mul_assoc]

/-- Native, kernel-level Poincaré inequality for a genuine three-contact patch.
There is no abstract Dirichlet form on the right. -/
theorem kernel_patch_poincare (n : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T)
    (f : (Fin (n + 3) → ℤ) → ℝ) :
    let c := ((Fintype.card (Patch.Column n) : ℝ≥0∞)⁻¹ * 2⁻¹)
    c * (ee (-(225 * (n + 3 : ℕ)) / (2 * T)) * Patch.spread (gibbsProduct u T) f) ≤
      ((4 * ENNReal.ofReal (Patch.hardyFactor (Patch.tailR T))) * (n + 3 : ℕ) *
          Patch.overload n) *
        jumpEnergy (gibbsProduct u T)
          (nativeK u T (equalColumns (Patch.Column n)) (Patch.matrix n)) f :=
  by
  rw [patch_energy n u hT f, mul_left_comm]
  exact mul_le_mul_right (Patch.native_sparse_poincare n u hT f) _
end C200.Physical.Jump
