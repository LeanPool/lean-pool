/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split
public import LeanPool.AbstractElementaryCategoricity.Section12.StepOfShape
public import LeanPool.AbstractElementaryCategoricity.Section12.PrescribedBoundaryIso

/-!
# Splitting off the last axis

- result: Lemma 12.3 (Joint boundary comparisons), splitting off the last axis
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:72-77
- step: definition: splitting off the last axis k of an (n+1)-axis system Z of shape L' = L ∪ {s ∪
  {k} : s ∈ Q} gives the arrow X → Y of G_L on a (X_s = Z_s, Y_s = Z_{s∪{k}}); at a uniform level
  it is a step of shape Q. A prescribed boundary isomorphism of two such systems splits into the
  full lower isomorphism e and compatible isomorphisms h_s of the proper upper vertices.
- excerpt: aec.tex 4682 "Write the axis set as a ∪ \{k\}, with k last and \textbar a\textbar{} = n
  - 1. Splitting off k writes the two systems as X⁻ → Y⁻, X⁺ → Y⁺ in the scheme G_L on a."; 4684
  "The arrows add rank µ at the labels in a fixed upward closed Q ⊆ L and add no rank at the other
  labels. Call such a step a step of shape Q. The boundary prescription gives a full system
  isomorphism e: X⁻ ≃ X⁺ and compatible isomorphisms h_s: Y_s⁻ ≃ Y_s⁺ (s ⊊ a) whose restrictions to
  X_s⁻ agree with e."; 4364 (Lemma 11.5) "splitting off the last axis identifies a system of shape
  L' with an arrow X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is
  empty for s ∉ Q."
- note: INTERPRETATION (Dec 15): the layers are Lemma 11.5's `lowerLayer`/`upperLayer` (aec.tex
  4372); the split arrow is the layer inclusion Z_s ≤ Z_{s∪{k}}, packaged here as a
  `GeometricArrow` (its independence clause is Theorem 10.5's transfer along strong inclusions,
  `infra_11_5_indep_le`). The lower part e of the boundary prescription is defined on every lower
  vertex, since every lower vertex s is the proper face s of the (n+1)-axis system.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L Q : Set (Finset (Fin n))}

/-- A lower label is a proper face of the system on one more axis. -/
theorem castUp_ne_univ (s : Finset (Fin n)) : castUp n s ≠ Finset.univ := fun h =>
  last_not_mem_castUp n s (by rw [h]; exact Finset.mem_univ _)

/-- An upper label over a proper lower label is a proper face. -/
theorem withLast_ne_univ {s : Finset (Fin n)} (hs : s ≠ Finset.univ) :
    withLast n s ≠ Finset.univ := fun h => by
  have h1 : withLast n (Finset.univ : Finset (Fin n)) ⊆ withLast n s := by
    rw [h]; exact Finset.subset_univ _
  exact hs (Finset.eq_univ_of_forall fun i =>
    (withLast_subset_withLast_iff.mp h1) (Finset.mem_univ i))


variable {Z Z' : GeometricSystem K (n + 1) (extendFamily n L Q)}

/-- The full system isomorphism `e : X⁻ ≃ X⁺` of the lower layers given by a boundary
prescription (aec.tex 4684). -/
def PrescribedBoundaryIso.splitLower (hL : Admissible n L) (h : PrescribedBoundaryIso K Z Z')
    (s : Finset (Fin n)) :
    ((Z.lowerLayer hL).vertex s).carrier ≃[K.τ] ((Z'.lowerLayer hL).vertex s).carrier :=
  h.onFace (castUp n s) (castUp_ne_univ s)

/-- The compatible isomorphisms `h_s : Y_s⁻ ≃ Y_s⁺` (`s ⊊ a`) of the proper upper vertices, as a
prescribed boundary isomorphism of the upper layers (aec.tex 4684–4686). -/
def PrescribedBoundaryIso.splitUpper (hL : Admissible n L) (hQ : Q ⊆ L)
    (h : PrescribedBoundaryIso K Z Z') :
    PrescribedBoundaryIso K (Z.upperLayer hL hQ) (Z'.upperLayer hL hQ) where
  onFace s hs := h.onFace (withLast n s) (withLast_ne_univ hs)
  onFace_strong _ _ := h.onFace_strong _ _
  comm _ _ _ _ hst := h.comm _ _ _ _ (withLast_mono hst)

/-- The upper maps restrict to `e` on the lower vertices (aec.tex 4688 "whose restrictions to
X_s⁻ agree with e"). -/
theorem PrescribedBoundaryIso.splitUpper_layerMap (hL : Admissible n L) (hQ : Q ⊆ L)
    (h : PrescribedBoundaryIso K Z Z') (s : Finset (Fin n)) (hs : s ≠ Finset.univ)
    (x : ((Z.lowerLayer hL).vertex s).carrier) :
    (h.splitUpper hL hQ).onFace s hs (Z.layerMap hL hQ s x) =
      Z'.layerMap hL hQ s (h.splitLower hL s x) :=
  DFunLike.congr_fun (h.comm _ _ (castUp_ne_univ s) (withLast_ne_univ hs)
    (castUp_subset_withLast s)) x

end
end AEC
