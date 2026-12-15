/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Definitions

/-! Target of the formalization. This file defines the proposition.
A proof must inhabit BGT.Theorem210 without further assumptions. -/

@[expose] public section
namespace BGT
open Local

/-- Definition 2.9. The entire preimage lies in W and is taken there.
Normal form and its volume bounds refer to the quotient progression. -/
def CosetNormal {G : Type} (L : Local G) (P : Finset G)
    (r s : ℕ) (C : ℝ) : Prop :=
  ∃ (Q : Type) (D : L.QuotientData Q) (B : Finset Q),
    D.quotient.Normal B r s C ∧
    ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B

/-- Breuillard–Green–Tao, Theorem 2.10, under Gupta's identity-containing
cover convention `Local.Approximate`. All bounds are uniform over the ambient
group and approximate group. The normality parameter may vary below a uniform
bound because increasing it enlarges the auxiliary word domains in Definition 2.6(i). -/
def Theorem210 : Prop :=
  ∀ K : ℝ, 1 ≤ K →
  ∃ (rankBound stepBound : ℕ) (normalBound sizeBound : ℝ),
    1 ≤ normalBound ∧ 1 ≤ sizeBound ∧
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ sizeBound * P.card ∧
        r ≤ rankBound ∧ s ≤ stepBound ∧ C ≤ normalBound ∧
        CosetNormal L P r s C

end BGT
