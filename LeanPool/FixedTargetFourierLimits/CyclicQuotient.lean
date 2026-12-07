/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.FiniteSampleCH
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Tactic

/-! Cyclic Quotient for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Matrix Finset
open C153.FiniteSampleCH

namespace C153.CyclicQuotient

/-- The physical finite cyclic quotient acts on each spatial residue and hidden state.
The shift is from source residue `x-r` to destination residue `x`; counted
self transitions are included and the true source exit rate is subtracted. -/
def quotientAction {q R n : ℕ} (m : Model q R)
    (f : ZMod n × Fin q → ℂ) (x : ZMod n) (a : Fin q) : ℂ :=
  (∑ b : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      (m.rates a b r : ℂ) * f (x - (r : ZMod n), b)) -
    (m.exitRate a : ℂ) * f (x, a)

/-- Nonnegative physical transition rates on the spatial quotient. -/
def quotientRate {q R n : ℕ} (m : Model q R)
    (row col : ZMod n × Fin q) : ℝ :=
  ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
    if row.1 = col.1 + (r : ZMod n) then m.rates row.2 col.2 r else 0

theorem quotientRate_nonneg {q R n : ℕ} (m : Model q R)
    (row col : ZMod n × Fin q) : 0 ≤ quotientRate m row col := by
  unfold quotientRate
  exact Finset.sum_nonneg fun r hr => by
    split_ifs with h
    · exact m.rates_nonneg _ _ _
    · exact le_refl 0

/-- The true finite quotient generator in column convention; its entries are
real, with diagonal exit-rate subtraction, then cast to complex for Fourier analysis. -/
def quotientGenerator {q R n : ℕ} (m : Model q R) :
    Matrix (ZMod n × Fin q) (ZMod n × Fin q) ℂ :=
  fun row col => (quotientRate m row col : ℂ) -
    if row = col then (m.exitRate col.2 : ℂ) else 0

/-- The quotient generator before complexification. -/
def quotientGeneratorReal {q R n : ℕ} (m : Model q R) :
    Matrix (ZMod n × Fin q) (ZMod n × Fin q) ℝ :=
  fun row col => quotientRate m row col -
    if row = col then m.exitRate col.2 else 0

theorem quotientGenerator_real_cast {q R n : ℕ} (m : Model q R)
    (row col : ZMod n × Fin q) :
    quotientGenerator m row col = (quotientGeneratorReal m row col : ℂ) := by
  by_cases h : row = col <;> simp [quotientGenerator, quotientGeneratorReal, h]

theorem quotientGeneratorReal_offdiag_nonneg {q R n : ℕ} (m : Model q R)
    (row col : ZMod n × Fin q) (h : row ≠ col) :
    0 ≤ quotientGeneratorReal m row col := by
  simpa [quotientGeneratorReal, h] using quotientRate_nonneg m row col

theorem quotientRate_column_sum {q R n : ℕ} [NeZero n] (m : Model q R)
    (col : ZMod n × Fin q) :
    (∑ row : ZMod n × Fin q, quotientRate m row col) =
      m.exitRate col.2 := by
  classical
  simp only [quotientRate, Fintype.sum_prod_type]
  calc
    _ = ∑ a : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          ∑ x : ZMod n,
            if x = col.1 + (r : ZMod n) then m.rates a col.2 r else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = m.exitRate col.2 := by
      simp [Model.exitRate]

theorem quotientGeneratorReal_column_sum_zero {q R n : ℕ} [NeZero n]
    (m : Model q R) (col : ZMod n × Fin q) :
    (∑ row : ZMod n × Fin q, quotientGeneratorReal m row col) = 0 := by
  classical
  simp [quotientGeneratorReal, Finset.sum_sub_distrib,
    quotientRate_column_sum]

/-- A Fourier fiber of a vector on the hidden states. -/
def fourierLift {q n : ℕ} (χ : ZMod n → ℂ)
    (v : Fin q → ℂ) (x : ZMod n) (a : Fin q) : ℂ :=
  χ (-x) * v a

/-- The finite cyclic quotient restricts on a Fourier fiber to the literal
marked tilted generator, including self-event rates. This assumes the precise
character relation for `z`; a later lemma can instantiate the root of unity. -/
theorem quotient_fourier_intertwining {q R n : ℕ} (m : Model q R)
    (z : ℂ) (χ : ZMod n → ℂ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (hχz : ∀ r : ℤ, χ (r : ZMod n) = z ^ r)
    (v : Fin q → ℂ) (x : ZMod n) (a : Fin q) :
    quotientAction m (fun p => fourierLift χ v p.1 p.2) x a =
      fourierLift χ ((m.tilted z).mulVec v) x a := by
  have hshift (r : ℤ) :
      χ (-(x - (r : ZMod n))) = χ (-x) * z ^ r := by
    have heq : -(x - (r : ZMod n)) = -x + (r : ZMod n) := by abel
    rw [heq, hχ, hχz]
  simp only [quotientAction, fourierLift, hshift, Matrix.mulVec_apply_eq_sum, Model.tilted]
  simp [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, mul_comm, mul_left_comm, mul_assoc]

private theorem sum_shift {n : ℕ} [NeZero n] (x : ZMod n)
    (r : ℤ) (f : ZMod n → ℂ) :
    (∑ y : ZMod n, if x = y + (r : ZMod n) then f y else 0) =
      f (x - (r : ZMod n)) := by
  classical
  have heq (y : ZMod n) : x = y + (r : ZMod n) ↔
      y = x - (r : ZMod n) := by
    constructor
    · intro h
      calc y = (y + (r : ZMod n)) - (r : ZMod n) := by abel
           _ = x - (r : ZMod n) := by rw [h]
    · intro h
      calc x = (x - (r : ZMod n)) + (r : ZMod n) := by abel
           _ = y + (r : ZMod n) := by rw [← h]
  simp_rw [heq]
  simp

private theorem sum_shift_weight {n : ℕ} [NeZero n] (x : ZMod n)
    (r : ℤ) (c : ℂ) (f : ZMod n → ℂ) :
    (∑ y : ZMod n, (if x = y + (r : ZMod n) then c else 0) * f y) =
      c * f (x - (r : ZMod n)) := by
  simpa only [ite_mul, zero_mul] using sum_shift x r (fun y => c * f y)

theorem quotientGenerator_mulVec {q R n : ℕ} [NeZero n] (m : Model q R)
    (f : ZMod n × Fin q → ℂ) (x : ZMod n) (a : Fin q) :
    (quotientGenerator m).mulVec f (x, a) = quotientAction m f x a := by
  classical
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hpos :
      (∑ y : ZMod n, ∑ b : Fin q,
        (∑ r ∈ S, if x = y + (r : ZMod n)
          then (m.rates a b r : ℂ) else 0) * f (y,b)) =
        ∑ b : Fin q, ∑ r ∈ S,
          (m.rates a b r : ℂ) * f (x - (r : ZMod n),b) := by
    calc
      _ = ∑ b : Fin q, ∑ r ∈ S, ∑ y : ZMod n,
          (if x = y + (r : ZMod n)
            then (m.rates a b r : ℂ) else 0) * f (y,b) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro b _
              rw [Finset.sum_comm]
      _ = _ := by simp only [sum_shift_weight]
  have hneg :
      (∑ y : ZMod n, ∑ b : Fin q,
        (if x = y ∧ a = b then (m.exitRate b : ℂ) else 0) * f (y,b)) =
        (m.exitRate a : ℂ) * f (x,a) := by
    simp [ite_and]
  simp only [quotientGenerator, quotientRate, quotientAction,
    Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type]
  simp only [sub_mul, Finset.sum_sub_distrib]
  push_cast
  simp only [Prod.mk.injEq]
  have hite (P : Prop) [Decidable P] (u : ℝ) :
      ((if P then u else 0 : ℝ) : ℂ) = if P then (u : ℂ) else 0 := by
    split_ifs <;> simp
  simp_rw [hite]
  simpa only [S] using congrArg₂ (· - ·) hpos hneg

/-- Exact Fourier block of the actual finite quotient generator. -/
theorem quotientGenerator_fourier_intertwining {q R n : ℕ} [NeZero n]
    (m : Model q R) (z : ℂ) (χ : ZMod n → ℂ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (hχz : ∀ r : ℤ, χ (r : ZMod n) = z ^ r)
    (v : Fin q → ℂ) (x : ZMod n) (a : Fin q) :
    (quotientGenerator m).mulVec
      (fun p => fourierLift χ v p.1 p.2) (x,a) =
      fourierLift χ ((m.tilted z).mulVec v) x a := by
  rw [quotientGenerator_mulVec]
  exact quotient_fourier_intertwining m z χ hχ hχz v x a

/-- An eigenpair of the tilted generator gives an eigenpair of the real
finite quotient after complexification, provided the Fourier character is
normalized at zero. This is eigenpair inclusion, without any diagonalizability. -/
theorem quotient_eigenpair_of_tilted_eigenpair {q R n : ℕ} [NeZero n]
    (m : Model q R) (z μ : ℂ) (χ : ZMod n → ℂ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (hχz : ∀ r : ℤ, χ (r : ZMod n) = z ^ r)
    (hχ0 : χ 0 = 1) (v : Fin q → ℂ) (hv : v ≠ 0)
    (heig : (m.tilted z).mulVec v = μ • v) :
    ∃ w : ZMod n × Fin q → ℂ,
      w ≠ 0 ∧ (quotientGenerator m).mulVec w = μ • w := by
  let w : ZMod n × Fin q → ℂ := fun p => fourierLift χ v p.1 p.2
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    funext b
    have hb := congrFun hw0 (0, b)
    simpa [w, fourierLift, hχ0] using hb
  refine ⟨w, hw, ?_⟩
  funext p
  rcases p with ⟨x,a⟩
  rw [quotientGenerator_fourier_intertwining m z χ hχ hχz v x a, heig]
  simp [w, fourierLift, Pi.smul_apply, smul_eq_mul, mul_comm]
  ring

/-- At any actual n-th root of unity, the standard ZMod additive character
provides the Fourier fiber used above. -/
theorem root_of_unity_quotient_eigenpair {q R n : ℕ} [NeZero n]
    (m : Model q R) (z μ : ℂ) (hz : z ^ n = 1)
    (v : Fin q → ℂ) (hv : v ≠ 0)
    (heig : (m.tilted z).mulVec v = μ • v) :
    ∃ w : ZMod n × Fin q → ℂ,
      w ≠ 0 ∧ (quotientGenerator m).mulVec w = μ • w := by
  let χ : ZMod n → ℂ := AddChar.zmodChar n hz
  have hχ : ∀ x y : ZMod n, χ (x + y) = χ x * χ y := by
    intro x y
    exact AddChar.map_add_eq_mul (AddChar.zmodChar n hz) x y
  have hχz : ∀ r : ℤ, χ (r : ZMod n) = z ^ r := by
    intro r
    have h := AddChar.map_zsmul_eq_zpow (AddChar.zmodChar n hz) r (1 : ZMod n)
    have hχ1 : AddChar.zmodChar n hz (1 : ZMod n) = z := by
      simpa using (AddChar.zmodChar_apply' (n := n) hz 1)
    simpa [χ, zsmul_one, hχ1] using h
  have hχ0 : χ 0 = 1 := AddChar.map_zero_eq_one (AddChar.zmodChar n hz)
  exact quotient_eigenpair_of_tilted_eigenpair m z μ χ hχ hχz hχ0 v hv heig


end C153.CyclicQuotient
