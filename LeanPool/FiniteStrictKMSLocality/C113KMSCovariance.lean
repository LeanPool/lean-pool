/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

/-!
# Compressed KMS noise covariance

Matrix units identify the Choi tensor of (X \mapsto A X B^\dagger) with
(A \otimes \overline B). Testing both factors with linear functionals that
annihilate the identity removes every left and right drift term.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

noncomputable section

namespace C113.KMSCovariance

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
local notation "Op" => Matrix d d ℂ

/-- The two-sided summand of a generator or a Choi tensor. -/
def sandwich (A B X : Op) : Op := A * X * Bᴴ

/-- The general finite state-acting GKSL form, with coherent and
anticommutator contributions collected into the drift C. -/
def driftGenerator (C : Op) (J : a → Op) (X : Op) : Op :=
  sandwich C 1 X + sandwich 1 C X + ∑ b, sandwich (J b) (J b) X

/-- Hermitian modular sandwich used in the strict-KMS equality. -/
def modularSandwich (M X : Op) : Op := M * X * M

/-- Noise reversal by the Hermitian modular matrix and its inverse. -/
def reverseJump (M N J : Op) : Op := M * Jᴴ * N

/-- The first Choi contraction, transposed in the two indices left over. -/
def choiBlock (G : Op → Op) (f : Op →ₗ[ℂ] ℂ) : Op :=
  Matrix.of fun l k => f (Matrix.of fun i j => G (Matrix.single j l 1) i k)

/-- The Choi form tested against two linear coefficient functionals. -/
def choiForm (G : Op → Op) (f g : Op →ₗ[ℂ] ℂ) : ℂ :=
  star (g (choiBlock G f)ᴴ)

private theorem sandwich_single_apply (A B : Op) (i j k l : d) :
    sandwich A B (Matrix.single j l 1) i k = A i j * star (B k l) := by
  have hcol (q : d) :
      (A * Matrix.single j l (1 : ℂ) : Op) i q = if q = l then A i j else 0 := by
    by_cases h : q = l
    · subst q
      simp
    · rw [ite_eq_right (fun hq => (h hq).elim), Matrix.mul_single_apply_of_ne (1 : ℂ) j l i q h A]
  unfold sandwich
  rw [Matrix.mul_apply]
  simp_rw [hcol, Matrix.conjTranspose_apply, ite_mul, zero_mul]
  simp

private theorem choiBlock_sandwich (A B : Op) (f : Op →ₗ[ℂ] ℂ) :
    choiBlock (sandwich A B) f = f A • Bᴴ := by
  ext l k
  unfold choiBlock
  simp only [Matrix.of_apply, sandwich_single_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  have h : Matrix.of (fun i j => A i j * star (B k l)) = star (B k l) • A := by
    ext i j
    simp [mul_comm]
  rw [h, map_smul]
  exact mul_comm _ _

private theorem choiForm_sandwich (A B : Op) (f g : Op →ₗ[ℂ] ℂ) :
    choiForm (sandwich A B) f g = f A * star (g B) := by
  simp [choiForm, choiBlock_sandwich, Matrix.conjTranspose_smul]

private theorem choiBlock_generator (C : Op) (J : a → Op) (f : Op →ₗ[ℂ] ℂ) :
    choiBlock (driftGenerator C J) f =
      choiBlock (sandwich C 1) f + choiBlock (sandwich 1 C) f +
        ∑ b, choiBlock (sandwich (J b) (J b)) f := by
  ext l k
  have h :
      Matrix.of (fun i j => driftGenerator C J (Matrix.single j l 1) i k) =
        Matrix.of (fun i j => sandwich C 1 (Matrix.single j l 1) i k) +
          Matrix.of (fun i j => sandwich 1 C (Matrix.single j l 1) i k) +
          ∑ b, Matrix.of (fun i j => sandwich (J b) (J b) (Matrix.single j l 1) i k) := by
    ext i j
    simp [driftGenerator, Matrix.sum_apply]
  simp only [choiBlock, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply]
  rw [h, map_add, map_add, map_sum]

/-- Both drift terms vanish on tests from the trace-zero dual subspace.
The resulting covariance is independent of the whole generator's drift form. -/
theorem choiForm_generator (C : Op) (J : a → Op)
    (f g : Op →ₗ[ℂ] ℂ) (hf : f 1 = 0) (hg : g 1 = 0) :
    choiForm (driftGenerator C J) f g = ∑ b, f (J b) * star (g (J b)) := by
  have h (A B : Op) : star (g (choiBlock (sandwich A B) f)ᴴ) =
      f A * star (g B) := choiForm_sandwich A B f g
  simp only [choiForm, choiBlock_generator, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sum, map_add, map_sum, star_add, star_sum, h,
    hf, hg, star_zero, mul_zero, zero_mul, zero_add]

omit [DecidableEq d] in
private theorem modularSandwich_sandwich {M N : Op}
    (hM : M.IsHermitian) (hN : N.IsHermitian) (A B X : Op) :
    modularSandwich M (sandwich A B (modularSandwich N X)) =
      sandwich (M * A * N) (M * B * N) X := by
  simp only [modularSandwich, sandwich, Matrix.conjTranspose_mul, hM.eq, hN.eq,
    Matrix.mul_assoc]

/-- Strict KMS intertwining implies equality of the two exact drift generators
after reversing every jump. The original coherent term remains arbitrary. -/
theorem generator_eq_reversed {M N : Op} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hMN : M * N = 1) (hNM : N * M = 1) (C : Op) (J : a → Op)
    (hKMS : ∀ X, driftGenerator C J (modularSandwich M X) =
      modularSandwich M (driftGenerator Cᴴ (fun b => (J b)ᴴ) X)) :
    driftGenerator C J =
      driftGenerator (reverseJump M N C) (fun b => reverseJump M N (J b)) := by
  funext X
  have h := hKMS (modularSandwich N X)
  have hX : modularSandwich M (modularSandwich N X) = X := by
    unfold modularSandwich
    simpa only [hMN, hNM, one_mul, mul_one] using
      (show M * (N * X * N) * M = (M * N) * X * (N * M) by
        simp only [Matrix.mul_assoc])
  rw [hX] at h
  have hOne : M * (1 : Op) * N = 1 := by simpa only [mul_one] using hMN
  rw [h]
  conv_lhs =>
    unfold driftGenerator
  simp only [modularSandwich, mul_add, add_mul, Matrix.mul_sum, Matrix.sum_mul]
  change
    modularSandwich M (sandwich Cᴴ 1 (modularSandwich N X)) +
      modularSandwich M (sandwich 1 Cᴴ (modularSandwich N X)) +
      ∑ b, modularSandwich M (sandwich (J b)ᴴ (J b)ᴴ (modularSandwich N X)) = _
  simp only [modularSandwich_sandwich hM hN, hOne, driftGenerator, reverseJump]

/-- Exact covariance equality in all trace-zero tests from strict global KMS,
using the full generator including its original drift. -/
theorem covariance_eq_reverse {M N : Op} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hMN : M * N = 1) (hNM : N * M = 1) (C : Op) (J : a → Op)
    (hKMS : ∀ X, driftGenerator C J (modularSandwich M X) =
      modularSandwich M (driftGenerator Cᴴ (fun b => (J b)ᴴ) X))
    (f g : Op →ₗ[ℂ] ℂ) (hf : f 1 = 0) (hg : g 1 = 0) :
    (∑ b, f (J b) * star (g (J b))) =
      ∑ b, f (reverseJump M N (J b)) * star (g (reverseJump M N (J b))) := by
  rw [← choiForm_generator C J f g hf hg,
    generator_eq_reversed hM hN hMN hNM C J hKMS, choiForm_generator _ _ f g hf hg]

/-- Equation (10) in arbitrary forbidden-coordinate tests. Positivity proves
the vanishing of each reversed coordinate in the complete jump family. -/
theorem reverse_forbidden_zero {M N : Op} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hMN : M * N = 1) (hNM : N * M = 1) (C : Op) (J : a → Op)
    (hKMS : ∀ X, driftGenerator C J (modularSandwich M X) =
      modularSandwich M (driftGenerator Cᴴ (fun b => (J b)ᴴ) X))
    (f : Op →ₗ[ℂ] ℂ) (hf : f 1 = 0) (hJ : ∀ b, f (J b) = 0) (b : a) :
    f (reverseJump M N (J b)) = 0 := by
  have h := covariance_eq_reverse hM hN hMN hNM C J hKMS f f hf hf
  have hz : (∑ b, Complex.normSq (f (reverseJump M N (J b)))) = 0 := by
    have hre := congrArg Complex.re h.symm
    simpa only [hJ, star_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re,
      Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re] using hre
  apply Complex.normSq_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => Complex.normSq_nonneg (f (reverseJump M N (J b))))).mp
    hz b (Finset.mem_univ b)

/-- Reversal preserves the trace-zero hyperplane. -/
theorem trace_reverseJump {M N : Op} (hNM : N * M = 1) (J : Op) :
    (reverseJump M N J).trace = star J.trace := by
  unfold reverseJump
  rw [Matrix.trace_mul_comm (M * Jᴴ) N, ← Matrix.mul_assoc, hNM, one_mul,
    Matrix.trace_conjTranspose]

/-- Ordinary trace centering in physical spin dimension. -/
def center (J : Op) : Op :=
  J - (J.trace / (Fintype.card d : ℂ)) • 1

/-- Every forbidden Pauli-coordinate test is unchanged by ordinary trace centering
because it annihilates the identity, which has empty support. -/
theorem center_preserves_coordinate (J : Op) (f : Op →ₗ[ℂ] ℂ) (hf : f 1 = 0) :
    f (center J) = f J := by
  simp [center, hf]

/-- Ordinary trace centering preserves every local operator subspace containing
the identity. This applies separately to the original interval of every jump. -/
theorem center_mem_submodule {S : Submodule ℂ Op} (h1 : (1 : Op) ∈ S)
    {J : Op} (hJ : J ∈ S) : center J ∈ S :=
  S.sub_mem hJ (S.smul_mem _ h1)

/-- Centering produces a traceless representative in every nonempty dimension. -/
theorem trace_center [Nonempty d] (J : Op) : (center J).trace = 0 := by
  have hd : (Fintype.card d : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [center, Matrix.trace_one, div_mul_cancel₀ _ hd]

/-- The forbidden-coordinate conclusion still holds after centering the
original jump and applying modular reversal. -/
theorem reverse_center_forbidden_zero {M N : Op} (hM : M.IsHermitian)
    (hN : N.IsHermitian) (hMN : M * N = 1) (hNM : N * M = 1)
    (C : Op) (J : a → Op)
    (hKMS : ∀ X, driftGenerator C J (modularSandwich M X) =
      modularSandwich M (driftGenerator Cᴴ (fun b => (J b)ᴴ) X))
    (f : Op →ₗ[ℂ] ℂ) (hf : f 1 = 0) (hJ : ∀ b, f (J b) = 0) (b : a) :
    f (reverseJump M N (center (J b))) = 0 := by
  have h : reverseJump M N (center (J b)) =
      reverseJump M N (J b) -
        star ((J b).trace / (Fintype.card d : ℂ)) • 1 := by
    simp only [reverseJump, center, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, mul_sub, sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_one, hMN]
  rw [h, map_sub, map_smul, hf, smul_zero, sub_zero]
  exact reverse_forbidden_zero hM hN hMN hNM C J hKMS f hf hJ b

/-- The same coordinate obstruction with the ordinary matrix inverse of a
positive-definite Gibbs weight. -/
theorem reverse_center_forbidden_zero_of_posDef {M : Op} (hM : M.PosDef)
    (C : Op) (J : a → Op)
    (hKMS : ∀ X, driftGenerator C J (modularSandwich M X) =
      modularSandwich M (driftGenerator Cᴴ (fun b => (J b)ᴴ) X))
    (f : Op →ₗ[ℂ] ℂ) (hf : f 1 = 0) (hJ : ∀ b, f (J b) = 0) (b : a) :
    f (reverseJump M M⁻¹ (center (J b))) = 0 := by
  let _ := hM.isUnit.invertible
  exact reverse_center_forbidden_zero hM.isHermitian hM.isHermitian.inv
    (Matrix.mul_inv_of_invertible _) (Matrix.inv_mul_of_invertible _)
    C J hKMS f hf hJ b

end C113.KMSCovariance
