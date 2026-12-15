/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic

/-! Finite SampleCH for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset Matrix Polynomial
open scoped BigOperators Norms.Operator

namespace C153.FiniteSampleCH

/-- A finite marked rate model, with one physical preparation and no reset. -/
structure Model (q R : ℕ) where
  /-- The rates indexed by destination phase, source phase, and integer displacement. -/
  rates : Fin q → Fin q → ℤ → ℝ
  rates_nonneg : ∀ a b r, 0 ≤ rates a b r
  rates_support : ∀ a b r, r < -(R : ℤ) ∨ (R : ℤ) < r → rates a b r = 0
  /-- The initial probability weights on the hidden phases. -/
  preparation : Fin q → ℝ
  preparation_nonneg : ∀ b, 0 ≤ preparation b
  preparation_sum : ∑ b, preparation b = 1

/-- The sum of all rates from column `b`, including counted transitions with unchanged hidden
phase. -/
def Model.exitRate {q R : ℕ} (m : Model q R) (b : Fin q) : ℝ :=
  ∑ a, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r

/-- Column convention; counted self transitions cancel from the z=1 column sum. -/
def Model.tilted {q R : ℕ} (m : Model q R) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun a b =>
    (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (m.rates a b r : ℂ) * z ^ r) -
      if a = b then (m.exitRate b : ℂ) else 0

/-- The sum of the entries of the vector obtained by applying `A` to the preparation `π`. -/
def visible {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (π : Fin q → ℂ) : ℂ :=
  ∑ a, ∑ b, A a b * π b

/-- The visible Fourier endpoint at integer time `n`, computed from the tilted matrix
exponential. -/
def Model.endpoint {q R : ℕ} (m : Model q R) (z : ℂ) (n : ℕ) : ℂ :=
  visible (NormedSpace.exp (n • m.tilted z)) (fun b => (m.preparation b : ℂ))

lemma visible_add {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℂ) (π : Fin q → ℂ) :
    visible (A + B) π = visible A π + visible B π := by
  simp [visible, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma visible_smul {q : ℕ} (c : ℂ) (A : Matrix (Fin q) (Fin q) ℂ)
    (π : Fin q → ℂ) : visible (c • A) π = c * visible A π := by
  simp [visible, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma visible_sum {q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin q) (Fin q) ℂ) (π : Fin q → ℂ) :
    visible (∑ i ∈ s, f i) π = ∑ i ∈ s, visible (f i) π := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [visible]
  | @insert i s hi ih => simp [Finset.sum_insert hi, visible_add, ih]

lemma visible_one {q : ℕ} (π : Fin q → ℂ) :
    visible (1 : Matrix (Fin q) (Fin q) ℂ) π = ∑ b, π b := by
  simp [visible, Matrix.one_apply]

/-- The exact degree-q sampled endpoint relation for an arbitrary one-time
preparation. It is obtained from the matrix Cayley-Hamilton theorem. -/
theorem finite_sample_CH {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ)
    (π : Fin q → ℂ) :
    ∑ n ∈ Finset.range (q + 1),
      (M.charpoly.coeff n) * visible (M ^ n) π = 0 := by
  have hq : M.charpoly.natDegree < q + 1 := by
    simp
  have hCH : (∑ n ∈ Finset.range (q + 1),
      M.charpoly.coeff n • M ^ n) = 0 := by
    rw [← Polynomial.aeval_eq_sum_range' hq M]
    exact Matrix.aeval_self_charpoly M
  have hv := congrArg (fun A : Matrix (Fin q) (Fin q) ℂ => visible A π) hCH
  rw [visible_sum] at hv
  simp only [visible_smul] at hv
  simpa [visible] using hv

/-- The marked model's physical samples use the actual exp(nL), and obey
the characteristic-polynomial recurrence of its actual one-step exp(L). -/
theorem Model.physical_sample_CH {q R : ℕ} (m : Model q R) (z : ℂ) :
    let M := NormedSpace.exp (m.tilted z)
    ∑ n ∈ Finset.range (q + 1),
      (M.charpoly.coeff n) * m.endpoint z n = 0 := by
  intro M
  have hn (n : ℕ) : m.endpoint z n =
      visible (M ^ n) (fun b => (m.preparation b : ℂ)) := by
    unfold Model.endpoint
    change visible (NormedSpace.exp (n • m.tilted z)) _ =
      visible ((NormedSpace.exp (m.tilted z)) ^ n) _
    exact congrArg (fun A : Matrix (Fin q) (Fin q) ℂ =>
      visible A (fun b => (m.preparation b : ℂ)))
      (NormedSpace.exp_nsmul n (m.tilted z))
  simp_rw [hn]
  exact finite_sample_CH M _

theorem Model.endpoint_zero {q R : ℕ} (m : Model q R) (z : ℂ) :
    m.endpoint z 0 = 1 := by
  simp only [Model.endpoint, zero_smul, NormedSpace.exp_zero]
  rw [visible_one]
  exact_mod_cast m.preparation_sum

end C153.FiniteSampleCH
