/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagLaw.Coefficients

/-! # Phase Coefficient -/

@[expose] public section
noncomputable section

open MeasureTheory C182TriadOp
open scoped InnerProductSpace ComplexConjugate

namespace C182FiniteTag

/-- Diagonal unit phases on the restricted tag Gram preserve the literal
determinant coefficient for every ordered array, including repeated labels. -/
theorem modeCoefficient_eq_of_gram_rephase
    {d m k : ℕ} (u v : Tags m k) (S : Finset (Fin m))
    (phase : Fin m → ℂ) (hphase : ∀ i ∈ S, ‖phase i‖ = 1)
    (hgram : ∀ i ∈ S, ∀ j ∈ S,
      ⟪u i, u j⟫_ℂ = (star (phase i) * phase j) * ⟪v i, v j⟫_ℂ)
    (Ω : Fin m → Set (Site d)) (A : Set (Site d)) (R : ℝ) (n : ℕ) :
    modeCoefficient u S Ω A R n = modeCoefficient v S Ω A R n := by
  classical
  unfold modeCoefficient
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  apply congrArg Complex.re
  let a (i : Fin n) : ℂ := phase (p i).1.val
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    ⟪v (p i).1.val, v (p j).1.val⟫_ℂ * occupiedBandKernel A R (p i).2 (p j).2
  have eq :
      Matrix.of (fun i j : Fin n =>
        ⟪u (p i).1.val, u (p j).1.val⟫_ℂ * occupiedBandKernel A R (p i).2 (p j).2) =
      Matrix.of (fun i j => star (a i) * (Matrix.of fun x y => a y * V x y) i j) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [hgram _ (p i).1.property _ (p j).1.property]
    simp only [a, V, Matrix.of_apply]
    ring
  change (Matrix.of fun i j : Fin n => _).det = V.det
  rw [eq, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
  have un (i : Fin n) : star (a i) * a i = 1 := by
    change conj (a i) * a i = 1
    rw [Complex.conj_mul', hphase _ (p i).1.property]
    norm_num
  simp only [un, Finset.prod_const_one, one_mul]

end C182FiniteTag
