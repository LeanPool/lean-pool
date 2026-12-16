/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.Ultrafield.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.Algebra.Ring.Action.Basic

/-!
# Packing up the conjugate sequences

`Witness` specifies an enlargement E of the function field K,
inside an ultraproduct of number fields N, with marker `t`.
A finite group acts; on its invariant field, evaluation lands
in the ultraproduct of rational fields.
-/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter

/-- Given the values of some functions and all their conjugates, test
these and the differences. -/
def tests {G I K : Type} [Sub K] (x : G → I → K) :
    G × I ⊕ G × G × I → K
  | .inl (g, j) => x g j
  | .inr (g, h, j) => x g j - x h j

variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]

/-- Conjugate stage embeddings and compatible limit fields used to compare Jacobian bounds. -/
structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  /-- The stage fields containing the conjugates of the evaluated inputs. -/
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  /-- The finite group indexing the conjugate embeddings. -/
  G : Type
  [group : Group G]
  [fin : Fintype G]
  /-- The field embedding for a group element at each stage. -/
  emb : G → ∀ i, F i →+* N i
  /-- The positive integer testing parameter chosen at each stage. -/
  r : ι → ℕ
  r_pos (i) : 0 < r i
  marks (i) : Marks (r i) (tests (fun g j => emb g i (eval (x j) i)))
  /-- The field containing the limit conjugates. -/
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  /-- The embedding of the limit field into the ultraproduct of stage fields. -/
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i
  /-- The conjugate embeddings of the input field into the limit field. -/
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  /-- The field over which the local derivation bounds are formulated. -/
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  rat (z : L) : ∃ q : ι → ℚ, Ultrafield.mk (fun i => (q i : N i)) = φ (algebraMap L E z)
  /-- The element whose image in the ultraproduct is represented by the stage testing
  parameters. -/
  t : L
  marker : Ultrafield.mk (fun i => (r i : N i)) = φ (algebraMap L E t)

namespace Witness
attribute [instance] fieldN nfN group fin fieldE charE fgE act fieldL charL alg finite

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
