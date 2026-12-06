/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The faithful free-fermion target

The occupation configurations are indexed in momentum order. The product
weights are the diagonal entries of (9) on the full Fock space.
-/

open Matrix
open scoped BigOperators ComplexOrder

@[expose] public section

noncomputable section

namespace C174Density

variable {N : ℕ}

/-- The weight of one momentum occupation bit. -/
def bitWeight (f : Fin N → ℝ) (m : Fin N) (b : Bool) : ℝ :=
  if b then f m else 1 - f m

/-- Probability of a complete configuration in the faithful product target. -/
def weight (f : Fin N → ℝ) (q : Fin N → Bool) : ℝ :=
  ∏ m, bitWeight f m (q m)

/-- The density in the Fourier-occupation Fock basis. -/
def density (f : Fin N → ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun q => (weight f q : ℂ)

/-- The positive square root of the density in the same basis. -/
def halfDensity (f : Fin N → ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun q => (√(weight f q) : ℂ)

theorem bitWeight_pos (f : Fin N → ℝ) (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1)
    (m : Fin N) (b : Bool) : 0 < bitWeight f m b := by
  cases b
  · exact sub_pos.mpr (h1 m)
  · exact h0 m

theorem weight_pos (f : Fin N → ℝ) (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1)
    (q : Fin N → Bool) : 0 < weight f q :=
  Finset.prod_pos fun m _ => bitWeight_pos f h0 h1 m (q m)

theorem weight_sum_one (f : Fin N → ℝ) : ∑ q, weight f q = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (bitWeight f)]
  exact Finset.prod_eq_one fun _ _ => by simp [bitWeight]

theorem density_trace (f : Fin N → ℝ) : (density f).trace = 1 := by
  rw [density, Matrix.trace_diagonal, ← Complex.ofReal_sum, weight_sum_one, Complex.ofReal_one]

theorem density_posDef (f : Fin N → ℝ) (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1) :
    (density f).PosDef := by
  rw [density, Matrix.posDef_diagonal_iff]
  intro q
  exact_mod_cast weight_pos f h0 h1 q

theorem density_star (f : Fin N → ℝ) : (density f)ᴴ = density f := by
  simp [density]

theorem halfDensity_star (f : Fin N → ℝ) : (halfDensity f)ᴴ = halfDensity f := by
  simp [halfDensity]

theorem halfDensity_posSemidef (f : Fin N → ℝ) : (halfDensity f).PosSemidef := by
  rw [halfDensity, Matrix.posSemidef_diagonal_iff]
  intro q
  exact_mod_cast Real.sqrt_nonneg (weight f q)

theorem halfDensity_mul_self (f : Fin N → ℝ) (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1) :
    halfDensity f * halfDensity f = density f := by
  rw [halfDensity, density, Matrix.diagonal_mul_diagonal]
  congr 1
  funext q
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (weight_pos f h0 h1 q).le]

/-- The two products agree on all but one bit, which supplies the modular ratio. -/
theorem weight_ratio (f : Fin N → ℝ) (m : Fin N) (q p : Fin N → Bool)
    (hq : q m = true) (hp : p m = false)
    (hrest : ∀ k, k ≠ m → q k = p k) :
    (1 - f m) * weight f q = f m * weight f p := by
  unfold weight
  have hrestProd : (∏ k ∈ Finset.univ.erase m, bitWeight f k (q k)) =
      ∏ k ∈ Finset.univ.erase m, bitWeight f k (p k) :=
    Finset.prod_congr rfl fun k hk => by rw [hrest k (Finset.mem_erase.mp hk).1]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => bitWeight f k (q k)) (Finset.mem_univ m),
    ← Finset.mul_prod_erase Finset.univ (fun k => bitWeight f k (p k)) (Finset.mem_univ m),
    hrestProd, hq, hp]
  simp only [bitWeight, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Real occupation ratio at one thermal mode. -/
def odds (f : Fin N → ℝ) (m : Fin N) : ℝ := f m / (1 - f m)

theorem odds_pos (f : Fin N → ℝ) (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1)
    (m : Fin N) : 0 < odds f m :=
  div_pos (h0 m) (sub_pos.mpr (h1 m))

theorem weight_eq_odds_mul (f : Fin N → ℝ) (h1 : ∀ m, f m < 1)
    (m : Fin N) (q p : Fin N → Bool) (hq : q m = true) (hp : p m = false)
    (hrest : ∀ k, k ≠ m → q k = p k) :
    weight f q = odds f m * weight f p := by
  unfold odds
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt (sub_pos.mpr (h1 m))), mul_comm (weight f q)]
  exact weight_ratio f m q p hq hp hrest

end C174Density

end

end
