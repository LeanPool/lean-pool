/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.BoundaryMap

/-!
# Retained-axis faces and face isomorphisms (Theorem 9.3, `P_s`)

`FaceFamily.restrict F u` retains the axes in the range of a strictly increasing
`u : Fin m ↪o Fin n`: its vertex `t ⊆ Fin m` is the vertex `u '' t` of `F`. This is the face
family of the projection `P_s` of Theorem 9.3 (text.md 62), with `s = u '' univ` listed in
increasing order. `FaceFamily.FaceIso` is a vertexwise bijective strong compatible map, and
`FaceFamily.top` reads an occurrence in the top vertex.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- Retain the axes listed by `u` (Theorem 9.3, the face family of `P_s`). -/
def FaceFamily.restrict {m n : ℕ} (F : FaceFamily K n) (u : Fin m ↪o Fin n) : FaceFamily K m where
  obj t := F.obj (u '' t)
  inK _ := F.inK _
  incl h := F.incl (Set.image_mono h)
  incl_strong _ := F.incl_strong _
  incl_refl _ := F.incl_refl _
  incl_trans _ _ := F.incl_trans _ _

/-- A vertexwise bijective compatible family of strong maps of face families. -/
structure FaceFamily.FaceIso {n : ℕ} (F G : FaceFamily K n) where
  /-- The component embedding of the family isomorphism at a face. -/
  on : ∀ s, Language.Embedding K.τ (F.obj s).carrier (G.obj s).carrier
  strong : ∀ s, K.Strong (on s)
  bij : ∀ s, Function.Bijective (on s)
  comm : ∀ {s t : Set (Fin n)} (h : s ⊆ t), (on t).comp (F.incl h) = (G.incl h).comp (on s)

/-- The image in the top vertex of an occurrence at some vertex. -/
def FaceFamily.top {n : ℕ} (F : FaceFamily K n) (o : Σ s : Set (Fin n), (F.obj s).carrier) :
    (F.obj Set.univ).carrier :=
  F.incl (Set.subset_univ o.1) o.2

theorem FaceFamily.incl_apply_trans {n : ℕ} (F : FaceFamily K n) {s t r : Set (Fin n)}
    (hst : s ⊆ t) (htr : t ⊆ r) (x : (F.obj s).carrier) :
    F.incl htr (F.incl hst x) = F.incl (hst.trans htr) x := by
  rw [F.incl_trans hst htr, Language.Embedding.comp_apply]

theorem FaceFamily.top_incl {n : ℕ} (F : FaceFamily K n) {s t : Set (Fin n)} (h : s ⊆ t)
    (x : (F.obj s).carrier) : F.top ⟨t, F.incl h x⟩ = F.top ⟨s, x⟩ :=
  F.incl_apply_trans h (Set.subset_univ t) x

theorem FaceFamily.incl_injective {n : ℕ} (F : FaceFamily K n) {s t : Set (Fin n)} (h : s ⊆ t) :
    Function.Injective (F.incl h) :=
  (F.incl h).injective

theorem FaceFamily.FaceIso.top_on {n : ℕ} {F G : FaceFamily K n} (e : F.FaceIso G)
    (s : Set (Fin n)) (x : (F.obj s).carrier) :
    G.top ⟨s, e.on s x⟩ = e.on Set.univ (F.top ⟨s, x⟩) := by
  have := congrArg (fun g => g x) (e.comm (Set.subset_univ s))
  simp only [Language.Embedding.comp_apply] at this
  exact this.symm

/-- Reading the top of a retained face inside the top of the original family. -/
theorem FaceFamily.restrict_top {m n : ℕ} (F : FaceFamily K n) (u : Fin m ↪o Fin n)
    (t : Set (Fin m)) (x : (F.obj (u '' t)).carrier) :
    F.incl (Set.subset_univ _) ((F.restrict u).top ⟨t, x⟩) = F.top ⟨u '' t, x⟩ :=
  F.incl_apply_trans _ _ x

end
end AEC
