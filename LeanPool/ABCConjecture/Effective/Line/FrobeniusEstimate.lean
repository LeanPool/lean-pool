/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Zero.Tangent
public import LeanPool.ABCConjecture.RingTheory.LogValuation.Basic

/-!
# Frobenius extraction with two valuations (statement)

Interface used in the valued zero estimate.
-/

@[expose] public section
namespace OAI.NumberTheory.ABC.Effective.Line.Root

open ABC.Witt ABC.Zero OAI.RingTheory MvPolynomial

/-- Extract a Frobenius coefficient with simultaneous valuation estimates.
`v` is the valuation to keep large. The reversed estimate on `w` expresses
that the coefficient was obtained by cheap differentiation.

Killing every level-`k` tangent saves work on that level and above, leading
to costs at scale `p ^ k`. -/
def Compare : Prop :=
  ∀ {σ K Γ : Type} [Fintype σ] [Field K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {p s : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p] [NeZero s]
    (k : Fin s)
    (v w : LogValuation (WP σ s K) Γ) {t u : WithBot Γ} (_ : 0 ≤ t) (_ : 0 ≤ u)
    (_ : ∀ j, v (X j) ≤ (p ^ j.2.val) • t)
    (_ : ∀ j, w (X j) ≤ (p ^ j.2.val) • t)
    (_ : ∀ i j f, w (D p i j f) ≤ w f + (p ^ j.val) • u)
    {f : WP σ s K} (_ : ∀ i, D p i k f = 0)
    {d : ℝ} (_ : Deg (wt p) (p * d) f),
    ∃ g, Deg (wt p) d g ∧
      v f ≤ p • v g + (Fintype.card σ * p ^ k.val) • t ∧
      p • w g ≤ w f + (Fintype.card σ * p ^ k.val) • (t + u)

end OAI.NumberTheory.ABC.Effective.Line.Root
