/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.LinCoeff
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.ScaledPolynomialDualBounds

/-! # Grid denominators and slow factors on a progression -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L)

theorem back_grid (a : ℤ) (q : ℕ) (hq : 0 < q) (m : ℕ)
    (p : PolyGroup F.realification) (hp : F.PolynomialRationalGrid e wt m p) :
    F.PolynomialRationalGrid e wt (q ^ s * m)
      (pull F.realification (-(a : ℚ) / q) (q : ℚ)⁻¹ p) := by
  obtain ⟨z, hz⟩ := hp
  refine ⟨fun t => ∑ j : Fin (s + 1), (q : ℤ) ^ (s - j.val) * (-a) ^ (j.val - t.1 ())*
    (j.val.choose (t.1 ()) : ℤ) * z (Finsupp.single () j.val, t.2), ?_⟩
  funext t
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, back_coefficients,
    map_sum, Finsupp.finsetSum_apply, map_rat_smul, Finsupp.smul_apply, Rat.smul_def,
    Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun hz (Finsupp.single () j.val, t.2)
  simp only [Pi.smul_apply, smul_eq_mul] at h
  rw [Int.cast_mul, h, ← back_integer a q j.val (t.1 ()) s hq (Nat.le_of_lt_succ j.isLt)]
  ring

theorem back_slow (a : ℤ) (q : ℕ) (hq : 0 < q)
    (H B M : ℝ) (hH : 0 < H) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (ha : |(a : ℝ)| ≤ B * H) (p : PolyGroup F.realification)
    (hp : F.PolynomialSlowBound e wt (fun _ => H) M p) :
    F.PolynomialSlowBound e wt (fun _ => H) ((s + 1 : ℝ) * ((B * 2) ^ s * M))
      (pull F.realification (-(a : ℚ) / q) (q : ℚ)⁻¹ p) := by
  intro α i
  simp only [unit_scale, back_coefficients, map_sum, Finsupp.finsetSum_apply,
    map_rat_smul, Finsupp.smul_apply, Rat.smul_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (s + 1), ((B * 2) ^ s * M) / H ^ (α ()) := by
      apply Finset.sum_le_sum
      intro j _
      apply back_estimate a q j.val (α ()) s hq (Nat.le_of_lt_succ j.isLt) H B M _ hH hB hM ha
      simpa only [unit_scale, Finsupp.single_eq_same] using hp (Finsupp.single () j.val) i
    _ = _ := by simp [mul_div_assoc]

end Chowla.StepDrop
