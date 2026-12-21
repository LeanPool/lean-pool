/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:218-222
- step: whose proper-face maps are the restrictions of the given prescription
- excerpt: Apply Lemma 14.2 on both sides. This gives systems with the same piece sizes and maximum
  below κ, whose proper-face maps are the restrictions of the given prescription.

Restricting the prescription h to the subcubes, using h_t[U_t⁻] = U_t⁺ (Lemma 14.2(3), aec.tex
5216).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A bijective embedding as an isomorphism. -/
noncomputable def equivOfBij143r {L : Language} {M N : Type u} [L.Structure M]
    [L.Structure N] (f : M ↪[L] N) (hb : Function.Bijective (f : M → N)) : M ≃[L] N where
  toFun := f
  invFun := (Equiv.ofBijective (f : M → N) hb).invFun
  left_inv := (Equiv.ofBijective (f : M → N) hb).left_inv
  right_inv := (Equiv.ofBijective (f : M → N) hb).right_inv
  map_fun' := f.map_fun'
  map_rel' := f.map_rel'


theorem infra_14_3_st_restrict {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (hpt : h.IsPointed PX PY) (C : LiftCube D PX PY h HX HY A κ) :
    ∃ h' : PrescribedBoundaryIso K C.UX C.UY, h'.IsPointed C.PUX C.PUY ∧
      ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.UX.vertex s).carrier),
        C.intoY.onVertex s (h'.onFace s hs x) = h.onFace s hs (C.intoX.onVertex s x) := by
  classical
  have himg : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.UX.vertex s).carrier),
      ∃ y, C.intoY.onVertex s y = h.onFace s hs (C.intoX.onVertex s x) := by
    intro s hs x
    have hm : h.onFace s hs (C.intoX.onVertex s x) ∈ Set.range (C.intoY.onVertex s) := by
      rw [← C.face s hs]
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
    exact hm
  let g : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ),
      Language.Embedding K.τ (C.UX.vertex s).carrier (C.UY.vertex s).carrier := fun s hs =>
    factorEmbedding ((h.onFace s hs).toEmbedding.comp (C.intoX.onVertex s))
      (C.intoY.onVertex s) (himg s hs)
  have gapp : ∀ s hs x, C.intoY.onVertex s (g s hs x) = h.onFace s hs (C.intoX.onVertex s x) :=
    fun s hs x => factorEmbedding_apply _ _ (himg s hs) x
  have gbij : ∀ s hs, Function.Bijective (g s hs) := by
    intro s hs
    refine ⟨(g s hs).injective, fun y => ?_⟩
    have hm : C.intoY.onVertex s y ∈
        (h.onFace s hs).toEmbedding '' Set.range (C.intoX.onVertex s) := by
      rw [C.face s hs]
      exact ⟨y, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hm
    exact ⟨x, (C.intoY.onVertex s).injective (by rw [gapp]; exact hx)⟩
  have cX : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (x : (C.UX.vertex s).carrier),
      C.intoX.onVertex t (C.UX.le hst x) = X.le hst (C.intoX.onVertex s x) :=
    fun hst x => DFunLike.congr_fun (C.intoX.comm hst) x
  have cY : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (C.UY.vertex s).carrier),
      C.intoY.onVertex t (C.UY.le hst y) = Y.le hst (C.intoY.onVertex s y) :=
    fun hst y => DFunLike.congr_fun (C.intoY.comm hst) y
  refine ⟨{ onFace := fun s hs => equivOfBij143r (g s hs) (gbij s hs)
            onFace_strong := fun s hs => strong_of_equiv K _ (C.UX.inK s)
            comm := ?_ }, ?_, ?_⟩
  · intro s t hs ht hst
    ext x
    apply (C.intoY.onVertex t).injective
    change C.intoY.onVertex t (g t ht (C.UX.le hst x)) = C.intoY.onVertex t (C.UY.le hst (g s hs x))
    rw [gapp, cX, cY, gapp]
    exact DFunLike.congr_fun (h.comm s t hs ht hst) _
  · intro s hs a
    apply (C.intoY.onVertex s).injective
    change C.intoY.onVertex s (g s hs (C.PUX.copy s a)) = C.intoY.onVertex s (C.PUY.copy s a)
    rw [gapp]
    have e1 := DFunLike.congr_fun (C.ptX s) a
    have e2 := DFunLike.congr_fun (C.ptY s) a
    simp only [Language.Embedding.comp_apply] at e1 e2
    rw [e1, e2]
    exact hpt s hs a
  · intro s hs x
    exact gapp s hs x

end
end AEC
