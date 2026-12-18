/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split

/-!
# Vertices at equal faces

- result: Lemma 12.3 (Joint boundary comparisons), transport between equal faces
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:157
- step: helper: when two faces of a system are equal as sets of axes, the inclusion maps in both
  directions are mutually inverse, so the two vertices are isomorphic along the system's own
  inclusions (no cast). Used when a face of the restricted or glued system is the image of another
  face (aec.tex 4714 "the restriction of the plus step to the axes s ∪ {k}").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The isomorphism of the vertices at two equal faces, given by the inclusions of the system. -/
def GeometricSystem.leEquiv (Z : GeometricSystem K n L) {s t : Finset (Fin n)} (h : s = t) :
    (Z.vertex s).carrier ≃[K.τ] (Z.vertex t).carrier where
  toFun := Z.le h.le
  invFun := Z.le h.ge
  left_inv x := by
    show Z.le h.ge (Z.le h.le x) = x
    rw [infra_11_5_le_le Z h.le h.ge (Finset.Subset.refl s), Z.le_refl]
    rfl
  right_inv y := by
    show Z.le h.le (Z.le h.ge y) = y
    rw [infra_11_5_le_le Z h.ge h.le (Finset.Subset.refl t), Z.le_refl]
    rfl
  map_fun' := (Z.le h.le).map_fun'
  map_rel' := (Z.le h.le).map_rel'

@[simp] theorem GeometricSystem.leEquiv_apply (Z : GeometricSystem K n L) {s t : Finset (Fin n)}
    (h : s = t) (x : (Z.vertex s).carrier) : Z.leEquiv h x = Z.le h.le x := rfl


end
end AEC
