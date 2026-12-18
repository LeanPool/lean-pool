/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.CardinalAssignment
public import LeanPool.AbstractElementaryCategoricity.Section14.BasisPartition
public import LeanPool.AbstractElementaryCategoricity.Section12.PrescribedBoundaryIso
public import LeanPool.AbstractElementaryCategoricity.Section10.PointedModel
public import LeanPool.AbstractElementaryCategoricity.Section1.UnboundedCategoricity
public import LeanPool.AbstractElementaryCategoricity.Section1.CategoricalTail
public import LeanPool.AbstractElementaryCategoricity.Section12.Results

/-! # Results support -/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A pointed boundary isomorphism extends to a pointed isomorphism of the tops. -/
def BoundaryExtendsToTop {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y : GeometricSystem K n L} (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) : Prop :=
  ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
    K.Strong e.toEmbedding ∧
    (∀ a, e (PX.copy Finset.univ a) = PY.copy Finset.univ a) ∧
    ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
      e (X.le (Finset.subset_univ s) x) =
        Y.le (Finset.subset_univ s) (h.onFace s hs x)

end
end AEC
