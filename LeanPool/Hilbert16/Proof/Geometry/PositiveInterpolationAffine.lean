/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.PositiveInterpolation

/-! # Affine dependence of positive squared interpolation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–213.
DAG node: `G02_PositiveInterpolationAffine`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16

/-- For nonempty rows, squared interpolation is linear in its nodal data.
Source: §2.2, lines 199–213. Distribute each coefficient through the finite sums, then
use the ring homomorphisms embedding each univariate factor into the two coordinates.
Nonemptiness excludes the constant-one fallback, which is affine rather than linear. -/
theorem positiveInterpolant_affine {s : ℕ}
    (c : Fin (2 * s + 1) → ℝ) (R : Fin (2 * s + 1) → Finset ℝ)
    (hne : ∀ j, (R j).Nonempty)
    (d e : Fin (2 * s + 1) → ℝ → ℝ) (τ : ℝ) :
    positiveInterpolant c R (fun j x ↦ d j x + τ * e j x) =
      positiveInterpolant c R d + MvPolynomial.C τ * positiveInterpolant c R e := by
  classical
  have hrow (j : Fin (2 * s + 1)) :
      positiveInterpolationRow (R j) (fun x ↦ d j x + τ * e j x) =
        positiveInterpolationRow (R j) (d j) +
          Polynomial.C τ * positiveInterpolationRow (R j) (e j) := by
    simp [positiveInterpolationRow, hne j, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simp only [positiveInterpolant, hrow, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end Hilbert16
