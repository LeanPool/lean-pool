/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Forced principal minors

The left summand stays in every principal minor. Column selection on the
right summand implements the two determinant expansions used in the packet.
-/

@[expose] public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The principal minor with all forced points and the chosen optional subset. -/
noncomputable def forcedMinor {β γ : Type*} [Fintype β]
    (L : Matrix (β ⊕ γ) (β ⊕ γ) ℝ) (S : Finset γ) : ℝ := by
  classical
  let e : β ⊕ S → β ⊕ γ := Sum.elim Sum.inl (Sum.inr ∘ Subtype.val)
  exact (L.submatrix e e).det

open Classical in
/-- Use columns of `M` on the selected optional sites and columns of `L` elsewhere. -/
def optionalColumnMix {β γ R : Type*} [DecidableEq γ]
    (L M : Matrix (β ⊕ γ) (β ⊕ γ) R) (A : Finset γ) :
    Matrix (β ⊕ γ) (β ⊕ γ) R :=
  Matrix.of fun i j => match j with
    | Sum.inl b => L i (Sum.inl b)
    | Sum.inr a => if a ∈ A then M i (Sum.inr a) else L i (Sum.inr a)

end KPZDirectedLandscape.TASEP
