/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.GLSchemeBase
public import LeanPool.AbstractElementaryCategoricity.Section11.JointFreshness

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g5) reading the orbits at the top vertex: an equality of working-scheme diagrams over the
  presented object U of lists of top-vertex occurrences is implemented by a strong self-embedding
  of the top vertex of its G_L presentation matching the lists (Definition 5.2 diagram_iso,
  structural isomorphisms are permitted, permitted arrows are Definition 11.1 arrows).
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full
  isomorphism j_η: C_η ≃ R_ε. Let A be the list of all reference images of the splitting tests. Its
  length is at most χ, since there were at most χ splitting nodes and each test had length at most
  σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the
  same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow
  preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ε.
  Consequently the 2^ε lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of
  leaves, count of parameters, first splitting node, transfer of a difference along strong maps,
  reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the
  assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The scheme occurrence of an element of the top vertex of the presentation of an object. -/
def GLSchemeBase.topOcc {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
    (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (U : W.Object μ hμ)
    (z : ((Gb.G U).vertex Finset.univ).carrier) : Occurrence K S (W.asSystem hμ U) :=
  ⟨(Gb.F U).vertex.symm Finset.univ, ((Gb.F U).carrier _).symm
    (castCarrier ((Gb.F U).vertex.apply_symm_apply Finset.univ).symm z)⟩

theorem castCarrier_injective {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t) :
    Function.Injective (castCarrier (Y := Y) h) := by
  subst h
  exact fun _ _ e => e

theorem GLSchemeBase.topOcc_injective {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
    (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (U : W.Object μ hμ) :
    Function.Injective (Gb.topOcc U) := by
  intro z z' h
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  exact castCarrier_injective _ (((Gb.F U).carrier _).symm.injective h2)

theorem infra_12_3_sep_bridge {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
    (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (U : W.Object μ hμ)
    {γ : Type u} (hγ : #γ < μ) (u v : γ → ((Gb.G U).vertex Finset.univ).carrier)
    (h : W.DiagramEq (X := U) (Y := U) (fun k => Gb.topOcc U (u k)) (fun k => Gb.topOcc U (v k))) :
    ∃ e : Language.Embedding K.τ ((Gb.G U).vertex Finset.univ).carrier
        ((Gb.G U).vertex Finset.univ).carrier, K.Strong e ∧ ∀ k, e (u k) = v k := by
  obtain ⟨d, hd, hdm⟩ := (W.diagram_iso U U _ _ hγ).mp h
  obtain ⟨φ, hφ⟩ := (Gb.permitted_iff μ μ hμ hμ U U d).mp (W.structural_iso U U d hd)
  refine ⟨φ.onVertex Finset.univ, φ.onVertex_strong _, fun k => ?_⟩
  have hcast : ∀ {a b : Finset (Fin n)} (q : a = b) (z : ((Gb.G U).vertex b).carrier),
      φ.onVertex a (castCarrier q.symm z) = castCarrier q.symm (φ.onVertex b z) := by
    intro a b q z
    subst q
    rfl
  let w := (Gb.F U).vertex.symm Finset.univ
  have p : (Gb.F U).vertex w = Finset.univ := (Gb.F U).vertex.apply_symm_apply Finset.univ
  have e1 : ((Gb.F U).carrier w).symm (castCarrier p.symm (v k)) =
      d.onVertex w (((Gb.F U).carrier w).symm (castCarrier p.symm (u k))) :=
    eq_of_heq (Sigma.mk.inj (hdm k)).2
  obtain ⟨hw, hφw⟩ := hφ w
  have e2 := congrArg ((Gb.F U).carrier w) e1
  rw [Equiv.apply_symm_apply ((Gb.F U).carrier w), hφw,
    Equiv.apply_symm_apply ((Gb.F U).carrier w)] at e2
  have e3 : castCarrier p.symm (v k) = castCarrier p.symm (φ.onVertex Finset.univ (u k)) :=
    e2.trans (hcast p (u k))
  exact (castCarrier_injective _ e3).symm

end
end AEC
