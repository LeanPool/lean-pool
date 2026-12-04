/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Polynomial.Opposites
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Star.Basic

/-! # Coefficientwise transport of (anti-)automorphisms to `R[X]` and `R⟦X⟧`

Three small pieces of plumbing:

* `polyCongr` / `powerSeriesCongr` — a ring isomorphism of coefficient rings induces one of the
  polynomial / power series rings.  (`Polynomial.map`/`PowerSeries.map` are ring homs for
  arbitrary, possibly noncommutative, semirings; only the packaging as an equivalence is new.)
* `powerSeriesOpRingEquiv : R⟦X⟧ᵐᵒᵖ ≃+* Rᵐᵒᵖ⟦X⟧` — the power-series mirror of Mathlib's
  `Polynomial.opRingEquiv`.  The only content is the antidiagonal swap
  (`Finset.Nat.sum_antidiagonal_swap`): reversing a product reverses the convolution, and the
  convolution is symmetric under `(i, j) ↦ (j, i)`.

Chaining the two gives, for any ring `R` with an **anti-automorphism** `ψ : R ≃+* Rᵐᵒᵖ`, an
anti-automorphism of `R[X]` and of `R⟦X⟧` (`polyOpCongr`, `powerSeriesOpCongr`), acting
coefficientwise; and since a star operation is an anti-automorphism of order two, the same
composite equips `R[X]` and `R⟦X⟧` with a `StarRing` structure whenever `R` has one
(`Polynomial.starRing`, `PowerSeries.starRing` below), the involutivity being checked
coefficientwise.

`MP12`/`MP14` infrastructure for `P162` (anti-automorphic) and `P163` (involutive),
-/

@[expose] public section

namespace DartLean

open Polynomial PowerSeries MulOpposite



section Congr

variable {R S : Type*} [Semiring R] [Semiring S]

/-- A ring isomorphism of coefficient rings induces one of the polynomial rings. -/
noncomputable def polyCongr (ψ : R ≃+* S) : R[X] ≃+* S[X] :=
  { Polynomial.mapRingHom (ψ : R →+* S) with
    invFun := Polynomial.map (ψ.symm : S →+* R)
    left_inv := fun p => by ext n; simp
    right_inv := fun p => by ext n; simp }

@[simp]
theorem coeff_polyCongr (ψ : R ≃+* S) (p : R[X]) (n : ℕ) :
    (polyCongr ψ p).coeff n = ψ (p.coeff n) := by
  simp [polyCongr]

/-- A ring isomorphism of coefficient rings induces one of the power series rings. -/
noncomputable def powerSeriesCongr (ψ : R ≃+* S) : R⟦X⟧ ≃+* S⟦X⟧ :=
  { PowerSeries.map (ψ : R →+* S) with
    invFun := PowerSeries.map (ψ.symm : S →+* R)
    left_inv := fun p => by ext n; simp
    right_inv := fun p => by ext n; simp }

@[simp]
theorem coeff_powerSeriesCongr (ψ : R ≃+* S) (p : R⟦X⟧) (n : ℕ) :
    coeff n (powerSeriesCongr ψ p) = ψ (coeff n p) := rfl

end Congr

section Opposite

variable (R : Type*) [Semiring R]

/-- The power-series mirror of `Polynomial.opRingEquiv`: `R⟦X⟧ᵐᵒᵖ ≃+* Rᵐᵒᵖ⟦X⟧`, coefficientwise
`op`.  Missing from Mathlib. -/
noncomputable def powerSeriesOpRingEquiv : R⟦X⟧ᵐᵒᵖ ≃+* Rᵐᵒᵖ⟦X⟧ where
  toFun f := PowerSeries.mk fun n => op (coeff n f.unop)
  invFun F := op (PowerSeries.mk fun n => (coeff n F).unop)
  left_inv f := by
    refine unop_injective (PowerSeries.ext fun n => ?_)
    simp
  right_inv F := by
    refine PowerSeries.ext fun n => ?_
    simp
  map_add' f g := by
    refine PowerSeries.ext fun n => ?_
    simp
  map_mul' f g := by
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_mk, unop_mul, PowerSeries.coeff_mul, Finset.op_sum]
    rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ =>
        op (coeff p.1 (unop g) * coeff p.2 (unop f)))]
    exact Finset.sum_congr rfl fun p _ => by simp

@[simp]
theorem coeff_powerSeriesOpRingEquiv (f : R⟦X⟧ᵐᵒᵖ) (n : ℕ) :
    coeff n (powerSeriesOpRingEquiv R f) = op (coeff n f.unop) := by
  simp [powerSeriesOpRingEquiv]

end Opposite

section AntiAut

variable {R : Type*} [Ring R]

/-- An anti-automorphism of `R` induces one of `R[X]`, acting coefficientwise. -/
noncomputable def polyOpCongr (ψ : R ≃+* Rᵐᵒᵖ) : R[X] ≃+* (R[X])ᵐᵒᵖ :=
  (polyCongr ψ).trans (Polynomial.opRingEquiv R).symm

/-- An anti-automorphism of `R` induces one of `R⟦X⟧`, acting coefficientwise. -/
noncomputable def powerSeriesOpCongr (ψ : R ≃+* Rᵐᵒᵖ) : R⟦X⟧ ≃+* (R⟦X⟧)ᵐᵒᵖ :=
  (powerSeriesCongr ψ).trans (powerSeriesOpRingEquiv R).symm

theorem coeff_polyOpCongr (ψ : R ≃+* Rᵐᵒᵖ) (p : R[X]) (n : ℕ) :
    ((polyOpCongr ψ p).unop).coeff n = (ψ (p.coeff n)).unop := by
  have := Polynomial.coeff_opRingEquiv ((Polynomial.opRingEquiv R).symm (polyCongr ψ p)) n
  rw [RingEquiv.apply_symm_apply] at this
  have h2 := congrArg MulOpposite.unop this
  simpa [polyOpCongr] using h2.symm

theorem coeff_powerSeriesOpCongr (ψ : R ≃+* Rᵐᵒᵖ) (p : R⟦X⟧) (n : ℕ) :
    coeff n ((powerSeriesOpCongr ψ p).unop) = (ψ (coeff n p)).unop := by
  have := coeff_powerSeriesOpRingEquiv R
    ((powerSeriesOpRingEquiv R).symm (powerSeriesCongr ψ p)) n
  rw [RingEquiv.apply_symm_apply] at this
  have h2 := congrArg MulOpposite.unop this
  simpa [powerSeriesOpCongr] using h2.symm

end AntiAut

section Star

variable (R : Type*) [Ring R] [StarRing R]

/-- Coefficientwise star makes `R[X]` a `*`-ring whenever `R` is one. -/
@[instance_reducible] noncomputable def polynomialStarRing : StarRing R[X] where
  star p := (polyOpCongr (starRingEquiv (R := R)) p).unop
  star_involutive p := by
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
    rw [coeff_polyOpCongr, coeff_polyOpCongr]
    simp [starRingEquiv]
  star_mul p q := by
    have := map_mul (polyOpCongr (starRingEquiv (R := R))) p q
    exact congrArg MulOpposite.unop this
  star_add p q := by
    have := map_add (polyOpCongr (starRingEquiv (R := R))) p q
    exact congrArg MulOpposite.unop this

/-- Coefficientwise star makes `R⟦X⟧` a `*`-ring whenever `R` is one. -/
@[instance_reducible] noncomputable def powerSeriesStarRing : StarRing R⟦X⟧ where
  star p := (powerSeriesOpCongr (starRingEquiv (R := R)) p).unop
  star_involutive p := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_powerSeriesOpCongr, coeff_powerSeriesOpCongr]
    simp [starRingEquiv]
  star_mul p q := by
    have := map_mul (powerSeriesOpCongr (starRingEquiv (R := R))) p q
    exact congrArg MulOpposite.unop this
  star_add p q := by
    have := map_add (powerSeriesOpCongr (starRingEquiv (R := R))) p q
    exact congrArg MulOpposite.unop this

end Star

end DartLean
