/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StRestrict

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:218-222
- step: compatible full system isomorphisms f_i; every proper-face restriction of f_i is the given
  h_t
- excerpt: and compatible full system isomorphisms $ f_{i}: U_{i^{−}} ≃ U_{i^{+}}. $ Every
  proper-face restriction of $ f_{i} $ is the given $ h_{t} $ on that subface.

The full system isomorphism of a stage: its top map together with the restrictions of h on the
proper faces, commuting with all inclusions (aec.tex 5256).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_full {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (hpt : h.IsPointed PX PY) (S : LiftStage D PX PY h HX HY A κ) :
    ∃ φ : ∀ s, (S.UX.vertex s).carrier ≃[K.τ] (S.UY.vertex s).carrier,
      (∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (S.UX.vertex s).carrier),
        S.intoY.onVertex s (φ s x) = h.onFace s hs (S.intoX.onVertex s x)) ∧
      φ Finset.univ = S.top ∧
      (∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : (S.UX.vertex s).carrier),
        φ t (S.UX.le hst x) = S.UY.le hst (φ s x)) ∧
      ∀ s a, φ s (S.PUX.copy s a) = S.PUY.copy s a := by
  classical
  obtain ⟨h', hpt', happ⟩ := infra_14_3_st_restrict hpt S.toLiftCube
  let φ : ∀ s, (S.UX.vertex s).carrier ≃[K.τ] (S.UY.vertex s).carrier := fun s =>
    if hs : s = Finset.univ then (by subst hs; exact S.top) else h'.onFace s hs
  have hφu : φ Finset.univ = S.top := by
    change (if hs : (Finset.univ : Finset (Fin n)) = Finset.univ then _ else _) = S.top
    rw [dite_eq_left_of_eq_true (eq_self _)]
  have hφp : ∀ s (hs : s ≠ Finset.univ), φ s = h'.onFace s hs := fun s hs => by
    change (if hs : s = Finset.univ then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false hs)]
  have cX : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (x : (S.UX.vertex s).carrier),
      S.intoX.onVertex t (S.UX.le hst x) = X.le hst (S.intoX.onVertex s x) :=
    fun hst x => DFunLike.congr_fun (S.intoX.comm hst) x
  have cY : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (S.UY.vertex s).carrier),
      S.intoY.onVertex t (S.UY.le hst y) = Y.le hst (S.intoY.onVertex s y) :=
    fun hst y => DFunLike.congr_fun (S.intoY.comm hst) y
  refine ⟨φ, fun s hs x => by rw [hφp s hs]; exact happ s hs x, hφu, ?_, ?_⟩
  · intro s t hst x
    by_cases ht : t = Finset.univ
    · subst ht
      rw [hφu]
      by_cases hs : s = Finset.univ
      · subst hs
        rw [S.UX.le_refl, S.UY.le_refl]
        simp only [Language.Embedding.refl_apply, hφu]
      · rw [hφp s hs]
        apply (S.intoY.onVertex Finset.univ).injective
        rw [S.top_face s hs x, cY, happ s hs x]
    · have hs : s ≠ Finset.univ := fun h0 => ht (Finset.eq_univ_of_forall fun i =>
        hst (h0 ▸ Finset.mem_univ i))
      rw [hφp t ht, hφp s hs]
      exact DFunLike.congr_fun (h'.comm s t hs ht hst) x
  · intro s a
    by_cases hs : s = Finset.univ
    · subst hs
      rw [hφu]
      exact S.top_pt a
    · rw [hφp s hs]
      exact hpt' s hs a

end
end AEC
