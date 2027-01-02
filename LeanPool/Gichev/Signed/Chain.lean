/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Fiber
public import LeanPool.Gichev.Signed.Winding

/-!
# Joining the algebraic and boundary arguments

This theorem is conditional on a geometric presentation. Its hypotheses
are stated separately so the remaining work for spherical harmonics can
be inspected directly.
-/

@[expose] public section

open Finset Module unitInterval
noncomputable section
namespace ForgetDB.Harmonics.Signed

variable {P A V Z : Type} [Fintype P] [DecidableEq P] [Fintype Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Geometric inputs to the signed bound. A is the fixed quotient space.
V parametrizes the forms of degree n - 1. X and Y represent multiplication
by the two affine coordinates. -/
structure Presentation (n : ℕ) (p : P → Point) (γ : P → Boundary)
    (L : A →ₗ[ℝ] ℝ) (Q : Point → V → A) (B : Point → Point → A)
    (J : Point → ℝ) where
  dimV : 2 * finrank ℝ V = n * (n + 1)
  dimA : finrank ℝ A = n * n
  square_continuous : Continuous (fun z : Point × V => Q z.1 z.2)
  square_scale : ∀ u c a, Q u ((c : ℝ) • a) = c ^ 2 • Q u a
  positive : ∀ a, a ≠ 0 → 0 < L (Q 0 a)
  determinant_continuous : Continuous (fun z : Point × Point => B z.1 z.2)
  distinct : Function.Injective p
  /-- The operator representing multiplication by the first affine coordinate on the quotient. -/
  X : A →ₗ[ℝ] A
  /-- The operator representing multiplication by the second affine coordinate on the quotient. -/
  Y : A →ₗ[ℝ] A
  nonzero : ∀ i, B 0 (p i) ≠ 0
  first : ∀ i, X (B 0 (p i)) = (p i).1 • B 0 (p i)
  second : ∀ i, Y (B 0 (p i)) = (p i).2 • B 0 (p i)
  regular : ∀ ε > 0, Nonempty (RegularFiber p (fun i => (γ i).degree) Q B J ε)

/-- The angular inputs at a particular zero. The parameter value 1 is
excluded because it describes the same point as 0. -/
structure AngularZeros (γ : Boundary) (k l : ℕ) where
  /-- A set of at most `2k` times covering all real-part zeros before the loop closes. -/
  first : Finset I
  /-- A set of at most `2l` times covering all imaginary-part zeros before the loop closes. -/
  second : Finset I
  re_zero : ∀ t : I, t < 1 → (γ.path t).re = 0 → t ∈ first
  im_zero : ∀ t : I, t < 1 → (γ.path t).im = 0 → t ∈ second
  first_card : #first ≤ 2 * k
  second_card : #second ≤ 2 * l

theorem signed_of_geometry (n : ℕ) (p : P → Point) (γ : P → Boundary)
    (L : A →ₗ[ℝ] ℝ) (Q : Point → V → A) (B : Point → Point → A)
    (J : Point → ℝ) (a : Presentation n p γ L Q B J)
    (k l : P → ℕ) (zeros : ∀ i, AngularZeros (γ i) (k i) (l i))
    (e : P × Bool ≃ Z) (branches : Z → ℕ)
    (hb : ∀ i j, branches (e (i, j)) = k i * l i) :
    let d := fun i => (γ i).degree
    let ω := fun i => L (B 0 (p i))
    (n : ℤ) ≤ count ω d ∧
    count ω d ≤ ∑ i, |d i| ∧
    (∑ i, |d i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
    (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i ∧
    2 * n ≤ ∑ z, branches z := by
  intro d ω
  have hi := independent_classes p a.distinct a.X a.Y _ a.nonzero a.first a.second
  have hlo := signed_of_regular_fibers n p d L Q B J a.dimV a.dimA
    a.square_continuous a.square_scale a.positive a.determinant_continuous hi a.regular
  have hdeg (i : P) := (γ i).degree_le_orders (k i) (l i) _ _
    (zeros i).re_zero (zeros i).im_zero (zeros i).first_card (zeros i).second_card
  obtain ⟨h₁, h₂, h₃⟩ := upper_chain ω d k l (fun i => (hdeg i).1) (fun i => (hdeg i).2)
  refine ⟨hlo, h₁, h₂, h₃, ?_⟩
  have hsum := lift_sum e (fun i => (k i : ℤ) * l i) (fun z => (branches z : ℤ))
    (fun i j => by rw [hb]; push_cast; rfl)
  have hc : (n : ℤ) ≤ ∑ i, (k i : ℤ) * l i := ((hlo.trans h₁).trans h₂).trans h₃
  have hh : 2 * (n : ℤ) ≤ ∑ z, (branches z : ℤ) := by rw [hsum]; omega
  exact_mod_cast hh

end ForgetDB.Harmonics.Signed
