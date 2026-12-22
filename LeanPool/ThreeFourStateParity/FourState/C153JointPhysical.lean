/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153D8Upper

public import Mathlib.LinearAlgebra.Matrix.Kronecker
/-! # Explicit connection to the four-state marked Kronecker-sum generator in (22) -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal Matrix.Norms.Operator Kronecker

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity

theorem fourier_shift {z : ℂ} (hz : ‖z‖ = 1) (a : ℤ) (f : Mass) :
    massFourier z hz (shift a f) = z ^ a * massFourier z hz f := by
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  have h := mass_atom_hasSum f
  have hs := (h.mapL (shiftLinear a)).mapL (massFourier z hz)
  have hf := (h.mapL (massFourier z hz)).mul_left (z ^ a)
  have he : (fun k : ℤ ↦ massFourier z hz (shiftLinear a (f k • atom k))) =
      fun k : ℤ ↦ z ^ a * massFourier z hz (f k • atom k) := by
    funext k
    rw [map_smul, shiftLinear_apply, shift_atom, map_smul, map_smul, Complex.real_smul,
      Complex.real_smul, massFourier_atom, massFourier_atom, zpow_add₀ hz₀]
    ring
  rw [he] at hs
  exact hs.unique hf

theorem fourier_conv {z : ℂ} (hz : ‖z‖ = 1) (f g : Mass) :
    massFourier z hz (conv f g) = massFourier z hz f * massFourier z hz g := by
  have h := mass_atom_hasSum f
  have hs := (h.mapL (convFixedRight g)).mapL (massFourier z hz)
  have ht := (h.mapL (massFourier z hz)).mul_right (massFourier z hz g)
  have he : (fun k : ℤ ↦ massFourier z hz (convFixedRight g (f k • atom k))) =
      fun k : ℤ ↦ massFourier z hz (f k • atom k) * massFourier z hz g := by
    funext k
    simp only [map_smul, convFixedRight_apply, conv_atom_left, fourier_shift hz, massFourier_atom,
      Complex.real_smul, mul_assoc]
  rw [he] at hs
  exact hs.unique ht

/-- Two-state complex marked matrix. -/
abbrev M₂ := Matrix Bool Bool ℂ

/-- Four states indexed by the slow and fast bits respectively. -/
abbrev M₄ := Matrix (Bool × Bool) (Bool × Bool) ℂ

/-- Ring map placing the slow factor in the printed tensor order. -/
def kronLeft : M₂ →+* M₄ where
  toFun A := A ⊗ₖ (1 : M₂)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _

/-- Ring map placing the fast factor in the printed tensor order. -/
def kronRight : M₂ →+* M₄ where
  toFun A := (1 : M₂) ⊗ₖ A
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B

private theorem continuous_kronLeft : Continuous (kronLeft : M₂ → M₄) := by
  apply continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun A : M₂ ↦ A i.1 j.1 * (1 : M₂) i.2 j.2)
  exact ((continuous_id : Continuous (id : M₂ → M₂)).matrix_elem i.1 j.1).mul continuous_const

private theorem continuous_kronRight : Continuous (kronRight : M₂ → M₄) := by
  apply continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun A : M₂ ↦ (1 : M₂) i.1 j.1 * A i.2 j.2)
  exact continuous_const.mul ((continuous_id : Continuous (id : M₂ → M₂)).matrix_elem i.2 j.2)

/-- The semigroup of the actual Kronecker-sum generator is the tensor product
of the two checked two-state semigroups. -/
theorem exp_marked_kronecker_sum (A B : M₂) :
    NormedSpace.exp (A ⊗ₖ (1 : M₂) + (1 : M₂) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  have hc : Commute (A ⊗ₖ (1 : M₂)) ((1 : M₂) ⊗ₖ B) := by
    unfold Commute SemiconjBy
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
      one_mul, mul_one]
  have he : NormedSpace.exp (A ⊗ₖ (1 : M₂) + (1 : M₂) ⊗ₖ B) =
      NormedSpace.exp (A ⊗ₖ (1 : M₂)) * NormedSpace.exp ((1 : M₂) ⊗ₖ B) :=
    NormedSpace.exp_add_of_commute hc
  rw [he]
  have hl : NormedSpace.exp (A ⊗ₖ (1 : M₂)) = NormedSpace.exp A ⊗ₖ (1 : M₂) :=
    (NormedSpace.map_exp kronLeft continuous_kronLeft A).symm
  have hr : NormedSpace.exp ((1 : M₂) ⊗ₖ B) = (1 : M₂) ⊗ₖ NormedSpace.exp B :=
    (NormedSpace.map_exp kronRight continuous_kronRight B).symm
  rw [hl, hr, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- The actual four-state observation of (22), with its product stationary
preparation. -/
def jointObserve (p : ℝ) (A : M₄) : ℂ :=
  ∑ b : Bool × Bool, ((bitWeight (1 / 2) b.1 * bitWeight p b.2 : ℝ) : ℂ) *
    ∑ a : Bool × Bool, A a b

theorem jointObserve_kron (p : ℝ) (A B : M₂) :
    jointObserve p (A ⊗ₖ B) = observe (1 / 2) A * observe p B := by
  unfold jointObserve observe
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Fintype.sum_prod_type, Complex.ofReal_mul]
  change (bitWeight (1 / 2) b : ℂ) * (bitWeight p c : ℂ) *
      (∑ i : Bool, ∑ j : Bool, A i b * B j c) =
    ((bitWeight (1 / 2) b : ℂ) * ∑ i : Bool, A i b) *
      ((bitWeight p c : ℂ) * ∑ j : Bool, B j c)
  rw [← Finset.sum_mul_sum]
  ring

/-- The literal Eq. (22) four-state marked generator of the manuscript. -/
def fourStateGenerator (s : ℝ≥0) (z : ℂ) : M₄ :=
  slowGenerator Real.pi z ⊗ₖ (1 : M₂) +
    (1 : M₂) ⊗ₖ fastGenerator (s : ℝ) ((s ^ 3 : ℝ≥0) : ℝ) z

/-- The same integer law used in the total-variation estimate has exactly
the observed four-state marked semigroup, on the full unit circle. -/
theorem jointLaw_fourier_eq22 {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) {z : ℂ} (hz : ‖z‖ = 1) :
    massFourier z hz (jointLaw s t) =
      jointObserve (familyP s)
        (NormedSpace.exp (((t : ℝ) : ℂ) • fourStateGenerator s z)) := by
  rw [jointLaw, fourier_conv hz, slowLaw_fourier_eq_physical t hz,
    fastLaw_fourier_eq_physical hs (pow_pos hs _) z hz]
  unfold fourStateGenerator
  rw [smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
    exp_marked_kronecker_sum, jointObserve_kron]
  rfl

end C153.FastDefect
