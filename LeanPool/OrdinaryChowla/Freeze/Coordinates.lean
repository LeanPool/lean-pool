/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Basic
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialKernelValues
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialIntegerInputs
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialTermCount

/-! # Scalar coordinates on a long observation interval

When a polynomial is slow at scale H, passing to an observation window
of length up to exp(p) H costs one exponential factor per degree.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

/-- Scalar coordinate polynomial in the realified basis. -/
def coord (g : Poly D) (k : Fin d) : MvPolynomial Unit ℝ :=
  coordinate (((D.basis.baseChange ℝ).coord k).toAddMonoidHom)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

lemma coord_degree (g : Poly D) (k : Fin d) : (coord D g k).totalDegree ≤ s :=
  (degreeLE_one_iff_basis_totalDegree (D.basis.baseChange ℝ) s _).mp
    ((D.filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE k

lemma coord_value (g : Poly D) (k : Fin d) (x : ℕ) :
    (D.basis.baseChange ℝ).repr (valAt D x g).coord k =
      MvPolynomial.eval (fun _ => (x : ℝ)) (coord D g k) := by
  let G : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L) := g.coord.val
  have he : eval₂ (fun _ : Unit => (x : ℝ)) G = eval (fun _ => ((x : ℤ) : ℚ)) G := by
    simpa only [map_natCast, Int.cast_natCast] using
      eval₂_algebraMap (S := ℝ) (fun _ => ((x : ℤ) : ℚ)) G
  change (D.basis.baseChange ℝ).coord k (eval (fun _ => ((x : ℤ) : ℚ)) G) = _
  rw [← he, coordinate_eval₂]
  rfl

/-- Factor bounding the cost of estimating the coordinate coefficients. -/
def terms (s : ℕ) : ℕ := (s + 1) * 2 ^ s

lemma coord_count (g : Poly D) (k : Fin d) : (coord D g k).support.card ≤ terms s := by
  simpa only [Fintype.card_unit, terms, one_add_one_eq_two] using
    polynomial_support_card_le _ (coord_degree D g k)

private lemma scale (a : ℝ) (α : Unit →₀ ℕ) :
    monomialScale (fun _ => a) α = a ^ Finsupp.weight wt α := by
  classical
  simp only [monomialScale, Finsupp.prod, prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, wt, mul_one]

variable {D} {H N p δ : ℝ} {g : Poly D}

lemma rescale (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    (α : Unit →₀ ℕ) (k : Fin d) :
    |(coord D g k).coeff α| ≤
      Real.exp (p + s * p) / monomialScale (fun _ => N) α := by
  rw [coord, coeff_coordinate]
  by_cases h : s < Finsupp.weight wt α
  · have hz : coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α = 0 :=
      ((D.filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE α h
    rw [hz, map_zero, abs_zero, scale]
    positivity
  apply (hg α k).trans
  apply (div_le_div_iff₀
    (monomialScale_pos (fun _ => H) (fun _ => hH) α)
    (monomialScale_pos (fun _ => N) (fun _ => hN) α)).mpr
  rw [scale, scale, Real.exp_add, Real.exp_natCast_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (pow_le_pow_left₀ hN.le hNH _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_exp hp)
    (le_of_not_gt h)) (by positivity)

lemma slow_size (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    {x : ℕ} (hx : (x : ℝ) ≤ N) :
    Bounded D (valAt D x g) (terms s * Real.exp (p + s * p)) := by
  intro k
  rw [coord_value]
  have hv : ∀ _i : Unit, |(x : ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg x)).trans_le hx
  exact (abs_eval_le_scaled_box_bound _ _ _ (fun _ => hN) (Real.exp_pos _).le
    (fun α => rescale hp hH hN hNH hg α k) hv).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coord_count D g k)) (Real.exp_pos _).le)

lemma slow_difference (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    {x y : ℕ} (hx : (x : ℝ) ≤ N) (hy : (y : ℝ) ≤ N) (hδ : 0 ≤ δ)
    (hxy : |(x : ℝ) - y| ≤ N * δ) (k : Fin d) :
    |(D.basis.baseChange ℝ).repr (valAt D x g).coord k -
      (D.basis.baseChange ℝ).repr (valAt D y g).coord k| ≤
      terms s * Real.exp (p + s * p) * s * δ := by
  rw [coord_value, coord_value]
  have hv : ∀ _i : Unit, |(x : ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg x)).trans_le hx
  have hw : ∀ _i : Unit, |(y : ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg y)).trans_le hy
  have hu := abs_eval_sub_eval_scaled_box_bound _ _ _ _ (fun _ => hN) (Real.exp_pos _).le hδ
    (fun α => rescale hp hH hN hNH hg α k) hv hw (fun _ => hxy) (coord_degree D g k)
  rw [Fintype.card_unit, Nat.cast_one, mul_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coord_count D g k)) (Real.exp_pos _).le)
    (Nat.cast_nonneg s)) hδ)

end Chowla.Freeze
