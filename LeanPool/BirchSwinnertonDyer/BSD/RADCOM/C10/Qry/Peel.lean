/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Det
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Block

/-! # Peeling of residuals -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Sweep

/-- Reindex to the base indices, individuals, and last spread slot. -/
def peelMap {I J K : Type} (f : I → J) (q : J) :
    I ⊕ (K ⊕ Unit) → J ⊕ K :=
  Sum.elim (Sum.inl <| f ·) (Sum.elim Sum.inr fun _ => Sum.inl q)

/-- After eliminating a positive-definite base (all spread indices but q,
base determinant m), residual in order individuals, q. -/
def Peel {J K : Type} [Finite K] (D : HMat (J ⊕ K)) (q : J) (m c : ℝ)
    (b : QCol K) (C : HMat K) : Prop :=
  0 < c ∧ ∃ I : Type, ∃ _ : Fintype I, ∃ f : I ↪ J,
    (∀ j, j ∈ Set.range f ↔ j ≠ q) ∧ ∃ A B C₀,
      D.select (peelMap f q) = HMat.block A B C₀ ∧
      A.PosDef ∧ m = A.det ∧ A.schur B C₀ = HMat.aug C b c

end OAI.NumberTheory.BSD.RADCOM.C10.Sweep
