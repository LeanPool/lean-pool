/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Andréief's identity for integrable cross products on a sigma-finite measure space. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PathLaws

local notation "ε" σ:arg => ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem det_mul_leibniz {A : Type*} {n : ℕ} (f g : Fin n → A → ℝ)
    (w : Fin n → A) :
    Matrix.det (fun i j => f i (w j)) * Matrix.det (fun i j => g j (w i)) =
      ∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        (ε σ * ε τ) * ∏ i, f (σ i) (w i) * g (τ i) (w i) := by
  classical
  -- Transpose the second matrix so both Leibniz products use the same coordinate.
  have htranspose : Matrix.det (fun i j => g j (w i)) =
      Matrix.det (fun i j => g i (w j)) :=
    Matrix.det_transpose (fun i j => g i (w j))
  rw [htranspose, Matrix.det_apply' (fun i j => f i (w j)),
    Matrix.det_apply' (fun i j => g i (w j)), Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

private theorem sum_perm_cross {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (τ : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), (ε σ * ε τ) * ∏ i, M (σ i) (τ i)) = M.det := by
  classical
  -- Replace σ by σ * τ, then reindex the coordinate product by τ.
  calc
    _ = ∑ σ : Equiv.Perm (Fin n),
        (ε (σ * τ) * ε τ) * ∏ i, M ((σ * τ) i) (τ i) :=
      (Equiv.sum_comp (Equiv.mulRight τ) _).symm
    _ = M.det := by
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsign : ε (σ * τ) * ε τ = ε σ := by
        rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_assoc,
          ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          Int.cast_one, mul_one]
      rw [hsign]
      congr 1
      exact Equiv.prod_comp τ (fun i => M (σ i) i)

/-- Andréief's identity: the determinant of cross integrals is the integral of the
two determinants divided by the factorial. The cross-integrability assumptions also
give integrability of the determinant product. This is the identity cited in the proof
of `prop:KMG`(iii), with the standard proof by Leibniz expansion and product Fubini. -/
theorem det_integral_mul_eq_integral_det_mul {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [SigmaFinite ν] {n : ℕ} (f g : Fin n → A → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j))
    (hfg : ∀ i j, Integrable (fun a => f i a * g j a) ν) :
    let d := fun w : Fin n → A =>
      Matrix.det (fun i j => f i (w j)) * Matrix.det (fun i j => g j (w i))
    let νn := Measure.pi (fun _ : Fin n => ν)
    Integrable d νn ∧
    Matrix.det (fun i j => ∫ a, f i a * g j a ∂ν) =
      (∫ w, d w ∂νn) / (n.factorial : ℝ) := by
  classical
  dsimp only
  let νn := Measure.pi (fun _ : Fin n => ν)
  let T := fun (τ σ : Equiv.Perm (Fin n)) (w : Fin n → A) =>
    (ε σ * ε τ) * ∏ i, f (σ i) (w i) * g (τ i) (w i)
  -- Every Leibniz summand is measurable and integrable by the cross assumptions.
  have hTmeas (τ σ : Equiv.Perm (Fin n)) : Measurable (T τ σ) := by
    exact (Finset.measurable_prod Finset.univ fun i _ =>
      ((hf (σ i)).comp (measurable_pi_apply i)).mul
        ((hg (τ i)).comp (measurable_pi_apply i))).const_mul _
  have hTint (τ σ : Equiv.Perm (Fin n)) : Integrable (T τ σ) νn :=
    (Integrable.fintype_prod (fun i => hfg (σ i) (τ i))).const_mul _
  have hsum_int : Integrable (fun w => ∑ τ, ∑ σ, T τ σ w) νn :=
    integrable_finsetSum _ fun τ _ => integrable_finsetSum _ fun σ _ => hTint τ σ
  have hsum_meas : Measurable (fun w => ∑ τ, ∑ σ, T τ σ w) :=
    Finset.measurable_sum _ fun τ _ => Finset.measurable_sum _ fun σ _ => hTmeas τ σ
  have hexpand (w : Fin n → A) :
      Matrix.det (fun i j => f i (w j)) * Matrix.det (fun i j => g j (w i)) =
        ∑ τ, ∑ σ, T τ σ w := det_mul_leibniz f g w
  refine ⟨?_, ?_⟩
  · simp_rw [hexpand]
    exact ⟨hsum_meas.aestronglyMeasurable, hsum_int.hasFiniteIntegral⟩
  -- Integrate the finite expansions and apply product Fubini to each summand.
  have hTintegral (τ σ : Equiv.Perm (Fin n)) :
      (∫ w, T τ σ w ∂νn) =
        (ε σ * ε τ) * ∏ i, ∫ a, f (σ i) a * g (τ i) a ∂ν := by
    dsimp only [T, νn]
    rw [integral_const_mul]
    exact congrArg ((ε σ * ε τ) * ·)
      (integral_fintype_prod_eq_prod (fun i a => f (σ i) a * g (τ i) a))
  have hintegral :
      (∫ w, Matrix.det (fun i j => f i (w j)) *
        Matrix.det (fun i j => g j (w i)) ∂νn) =
        (n.factorial : ℝ) * Matrix.det (fun i j => ∫ a, f i a * g j a ∂ν) := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ (fun τ _ =>
      integrable_finsetSum _ fun σ _ => hTint τ σ)]
    simp_rw [integral_finsetSum _ (fun σ _ => hTint _ σ), hTintegral]
    -- The inner permutation sum is the determinant; there are n! outer terms.
    simp_rw [sum_perm_cross (fun i j => ∫ a, f i a * g j a ∂ν)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hintegral, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

end PathLaws
