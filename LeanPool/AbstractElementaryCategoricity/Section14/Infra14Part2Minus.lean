/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport

/-!
Choose the pieces on the minus side.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_2_minus (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (_hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (_hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (_htop : Finset.univ ∈ L)
    (_hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (_hreach : ∃ s, s ∈ L ∧ A.kappa s = κ) :
    ∃ HX : ∀ s, s ∈ L → Set (X.vertex s).carrier,
      (∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s) ∧
      (∀ t, X.inP t = PointClosureOf (X.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}) ∧
      PX.IsBasisPartition HX := by
  refine ⟨X.piece, ?_, ?_, PX.piece_disjoint, PX.piece_indep⟩
  · intro s hs
    rw [X.piece_card]
    exact (hassign s hs).1
  · intro t
    exact X.span t

end
end AEC
