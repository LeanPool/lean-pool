/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Hull.Certificate
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Compare.Subcarpet

/-! # Signature of the hull construction -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open OAI.NumberTheory.BSD.RADCOM.Log

/-- A dense, framed family `M` of sublattices of anchor cuts in which penalized pressure problems
attain optima. -/
structure Anchors.Hull {I : Type 1} {V : Coh} (A : V.Anchors I)
    (M : Expr I → Set V.G.Cut) : Prop extends A.Sublattices M where
  dense : A.DenseIn M
  framed : A.Framed M
  opt (x) {n : ℕ} (p : Pens (Fin n) V.G.Cut) (t : ℝ) :
    p.Nonneg → (∀ i, p.tgt i ∈ M x) →
      ∃ X ∈ M x, (V.D (A.bun x)).POpt p t X

/-- Hypothesis class: every hull `M` of anchors is realized by a covering comparison from a dense
trimmed coherent category. -/
class HullTheory : Prop where
  hull {I : Type 1} {V : Coh} [V.Core] {A : V.Anchors I} {M} : A.Hull M →
    ∃ (W : Coh) (_ : W.Core) (_ : W.Dense) (_ : W.Trimmed) (B : W.Anchors I)
      (P : Comparison B A), B.Covers ∧ P.Onto M ∧ P.Deep

end OAI.NumberTheory.BSD.RADCOM.Coh
