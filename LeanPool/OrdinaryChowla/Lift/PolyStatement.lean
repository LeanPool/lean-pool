/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.PrimeTwist.PrimeCount
public import Mathlib.Algebra.Polynomial.Taylor

/-! # Polynomial phase comparison and the logarithmic conclusion -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter Chowla.PrimeTwist

variable {α : Type*}

/-- Edge polynomial before translation to the common integral center. -/
def edge (f : α → ℝ[X]) (x y : α) (p q : ℕ) : ℝ[X] :=
  (f x).comp (C (q : ℝ) * X) - (f y).comp (C (p : ℝ) * X)

/-- On each prescribed edge, one integral center works simultaneously
for all coefficients of positive order. -/
def Compatible (E : Edges α) (x : α → ℝ) (f : α → ℝ[X]) (k b : ℕ) (Q h L : ℝ) : Prop :=
  ∀ ⦃a b' p q⦄, (p, q) ∈ E a b' → ∃ m : ℤ, |(m : ℝ) - h * x a / q| ≤ h / Q ∧
    ∀ i : ℕ, 0 < i → i ≤ k →
      Near ((b : ℝ) * (taylor (m : ℝ) (edge f a b' p q)).coeff i) (L * (Q / h) ^ i)

/-- Integer polynomial with its coefficients cast to the reals. -/
def integerPart (R : ℤ[X]) : ℝ[X] := R.map (Int.castRingHom ℝ)

/-- One local decomposition, with an explicit Lipschitz bound. -/
def Local (p : ℝ[X]) (k b : ℕ) (z h T M : ℝ) : Prop :=
  ∃ (c : ℝ) (R : ℤ[X]) (F : ℝ → ℝ), R.natDegree ≤ k ∧
    (∀ t : ℝ, |t - z| ≤ h → p.eval t = c + (integerPart R).eval t / b +
      T * Real.log (t / z) + F t ∧ |F t| ≤ M) ∧
    ∀ u v : ℝ, |u - z| ≤ h → |v - z| ≤ h → |F v - F u| ≤ M * |v - u| / h

/-- The form with Lipschitz control on the original interval. -/
def LipschitzConclusion (E : Edges α) (x : α → ℝ) (f : α → ℝ[X])
    (P : Finset ℕ) (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card : ℝ) ^ 2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b : ℝ) ≤ M ∧ |T| ≤ M * L * Y ^ (k + 1) ∧
    ∀ a ∈ S, Local (f a) k b (h * x a) h T (M * L)

/-- Uniform over vertex sets, intervals, edge subcollections and polynomials. -/
def LipschitzTheorem (k D : ℕ) : Prop :=
  ∃ (A : ℝ) (L : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q ^ 5 * E₀ ≤ h →
        (P.card : ℝ) ^ (-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀ : ℝ) ≤ 1 / δ ^ D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        LipschitzConclusion E x f P k Y h E₀ (A / δ ^ L)

end Poly
end
end Chowla.Lift
