/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pres

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), first assertion, no axes
- excerpt: aec.tex 4549 "On no axes, the first assertion is exactly the assertion that a prescribed
  isomorphism of the root models is an isomorphism of the systems."
- route: the only vertex is `∅`; `e_∅` is the map, the image of the root piece is a witnessing
  basis of `Y_∅` (`pointIndep_map_iff`, `PointClosureOf.image`, above `lam0`: aec.tex 4316 "All
  model sizes exceed the threshold of Corollary 10.10").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Over no axes every label is `∅`. -/
theorem infra_11_9_fin0_eq_empty (t : Finset (Fin 0)) : t = ∅ := Subsingleton.elim _ _

theorem infra_11_9_fin0_sub (t : Finset (Fin 0)) : t ⊆ ∅ := fun a _ => a.elim0

/-- The vertex map at `t` over no axes: through the root by the inclusions, `e_∅` at the root. -/
def infra119ZeroMap {K : AbstractElementaryClass.{u}} {L : Set (Finset (Fin 0))}
    (X Y : GeometricSystem K 0 L) (e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier)
    (t : Finset (Fin 0)) : Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier :=
  (Y.le (Finset.empty_subset t)).comp (e0.toEmbedding.comp (X.le (infra_11_9_fin0_sub t)))

theorem infra_11_9_zeroMap_empty {K : AbstractElementaryClass.{u}} {L : Set (Finset (Fin 0))}
    (X Y : GeometricSystem K 0 L) (e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier)
    (x : (X.vertex ∅).carrier) : infra119ZeroMap X Y e0 ∅ x = e0 x := by
  have hX : X.le (infra_11_9_fin0_sub ∅) = Language.Embedding.refl K.τ _ := X.le_refl ∅
  have hY : Y.le (Finset.empty_subset (∅ : Finset (Fin 0))) = Language.Embedding.refl K.τ _ :=
    Y.le_refl ∅
  simp [infra119ZeroMap, hX, hY]

theorem infra_11_9_first_zero (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ClassifyExtend D 0 ({∅} : Set (Finset (Fin 0))) μ := by
  classical
  -- Levels: all `μ ≥ λ₀` (aec.tex 4316 "All model sizes exceed the threshold").
  have hUniv : EligibleSubclass (Set.univ : Set Cardinal.{u}) Set.univ :=
    ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨eligibleTail Set.univ D.lam0, hUniv.tail _, ?_⟩
  rintro μ ⟨-, hμ⟩ X Y PX PY hX hY e0 he0 e
  set f := infra119ZeroMap X Y e0 with hf_def
  have hf0 : ∀ x, f ∅ x = e0 x := fun x => by rw [hf_def]; exact infra_11_9_zeroMap_empty X Y e0 x
  -- Strongness of the root isomorphism.
  have he0s : K.Strong e0.toEmbedding := by
    simpa using K.transport_strong (Language.Embedding.refl K.τ _) e0 (K.strong_refl _ (X.inK ∅))
  have hfs : ∀ t, K.Strong (f t) := fun t =>
    K.strong_trans _ _ (K.strong_trans _ _ (X.le_strong _) he0s) (Y.le_strong _)
  -- Vertex maps are bijective (only the root).
  have hbij : ∀ t, Function.Bijective (f t) := by
    intro t
    obtain rfl := infra_11_9_fin0_eq_empty t
    have : ⇑(f ∅) = ⇑e0 := funext hf0
    rw [this]; exact e0.bijective
  have hcomm : ∀ {s t : Finset (Fin 0)} (h : s ⊆ t),
      (f t).comp (X.le h) = (Y.le h).comp (f s) := by
    intro s t h
    obtain rfl := infra_11_9_fin0_eq_empty s
    obtain rfl := infra_11_9_fin0_eq_empty t
    have hX : X.le h = Language.Embedding.refl K.τ _ := X.le_refl ∅
    have hY : Y.le h = Language.Embedding.refl K.τ _ := Y.le_refl ∅
    rw [hX, hY]; ext x; simp
  have hpt : ∀ t, (f t).comp (PX.copy t) = PY.copy t := by
    intro t
    obtain rfl := infra_11_9_fin0_eq_empty t
    ext a
    simp only [Language.Embedding.comp_apply]
    rw [hf0]; exact he0 a
  -- Every vertex has size at least `λ₀`: it contains the root piece of size `μ`.
  have hcardX : ∀ t, D.lam0 ≤ Model.card (X.vertex t) := by
    intro t
    obtain rfl := infra_11_9_fin0_eq_empty t
    have h1 : #(X.piece ∅ (Set.mem_singleton _)) = μ := by
      rw [X.piece_card]; exact hX.2 _ _
    have h2 : #(X.piece ∅ (Set.mem_singleton _)) ≤ Model.card (X.vertex ∅) :=
      Cardinal.mk_set_le _
    exact hμ.trans (h1 ▸ h2)
  -- Independence is preserved and reflected along each vertex map (Theorem 10.5 transfer).
  have hpres : ∀ t (S : Set (X.vertex t).carrier), X.indep t S ↔ Y.indep t (f t '' S) := by
    intro t S
    rw [PX.indep_eq, PY.indep_eq]
    exact pointIndep_map_iff K D hD _ _ _ _ (f t) (X.inK t) (Y.inK t) (PX.copy_strong t)
      (hfs t) (hpt t) (hcardX t) hls0 S
  -- Points are preserved and reflected.
  have hinP : ∀ t, Y.inP t = f t '' X.inP t := by
    intro t
    ext y
    rw [PY.inP_eq, PX.inP_eq]
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := (hbij t).2 y
      refine ⟨x, ?_, rfl⟩
      obtain rfl := infra_11_9_fin0_eq_empty t
      have hinv : (e0.symm.toEmbedding).comp (f ∅) = Language.Embedding.refl K.τ _ := by
        ext z; simp [hf0]
      have hs : K.Strong e0.symm.toEmbedding := by
        simpa using K.transport_strong (Language.Embedding.refl K.τ _) e0.symm
          (K.strong_refl _ (Y.inK ∅))
      have hc : e0.symm.toEmbedding.comp (PY.copy ∅) = PX.copy ∅ := by
        rw [← hpt ∅, ← Language.Embedding.comp_assoc, hinv]; rfl
      have := point_image K D hD _ _ (PY.copy ∅) (PX.copy ∅) e0.symm.toEmbedding (Y.inK ∅)
        (X.inK ∅) (PY.copy_strong ∅) hs hc hy
      simpa [hf0] using this
    · rintro ⟨x, hx, rfl⟩
      exact point_image K D hD _ _ (PX.copy t) (PY.copy t) (f t) (X.inK t) (Y.inK t)
        (PX.copy_strong t) (hfs t) (hpt t) hx
  refine ⟨{
    onVertex := f
    onVertex_strong := hfs
    comm := hcomm
    pointed := hpt
    extends_witness := ⟨X.piece, fun s hs => f s '' X.piece s hs, PX.piece_witnessing, ?_,
      fun s hs => subset_rfl⟩ }, hbij, infra_11_9_zeroMap_empty X Y e0, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht hst
      exact absurd ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm) hst
    · intro F hF hsub
      have hF' : F = f Finset.univ '' (f Finset.univ ⁻¹' F) :=
        (Set.image_preimage_eq F (hbij _).2).symm
      rw [hF', ← hpres]
      apply PX.indep_eq _ _ |>.mpr
      refine PX.piece_indep _ (hF.preimage ((hbij _).1.injOn)) ?_
      intro x hx
      obtain ⟨s, hs, z, ⟨w, hw, rfl⟩, hz⟩ := hsub hx
      refine ⟨s, hs, w, hw, (hbij _).1 ?_⟩
      have := DFunLike.congr_fun (hcomm (Finset.subset_univ s)) w
      simp only [Language.Embedding.comp_apply] at this
      rw [this, hz]
    · intro t
      have hset : {y | ∃ s, ∃ hs : s ∈ ({∅} : Set (Finset (Fin 0))), ∃ hst : s ⊆ t, ∃ z,
            z ∈ f s '' X.piece s hs ∧ Y.le hst z = y} = f t '' X.lower t := by
        ext y
        constructor
        · rintro ⟨s, hs, hst, z, ⟨w, hw, rfl⟩, rfl⟩
          refine ⟨X.le hst w, ⟨s, hs, hst, w, hw, rfl⟩, ?_⟩
          have := DFunLike.congr_fun (hcomm hst) w
          simpa only [Language.Embedding.comp_apply] using this
        · rintro ⟨x, ⟨s, hs, hst, w, hw, rfl⟩, rfl⟩
          refine ⟨s, hs, hst, f s w, ⟨w, hw, rfl⟩, ?_⟩
          have := DFunLike.congr_fun (hcomm hst) w
          simpa only [Language.Embedding.comp_apply] using this.symm
      rw [hset, hinP, X.span_lower]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact PointClosureOf.image (f t) (hbij t).1 (hpres t) hx
      · intro hy
        obtain ⟨x, rfl⟩ := (hbij t).2 y
        refine ⟨x, ?_, rfl⟩
        -- reflect along the inverse of `e_∅`
        obtain rfl := infra_11_9_fin0_eq_empty t
        have hpres' : ∀ S : Set (Y.vertex ∅).carrier,
            Y.indep ∅ S ↔ X.indep ∅ (e0.symm '' S) := by
          intro S
          rw [hpres ∅ (e0.symm '' S), Set.image_image]
          simp [hf0]
        have := PointClosureOf.image (e0.symm : (Y.vertex ∅).carrier → (X.vertex ∅).carrier)
          e0.symm.injective hpres' hy
        rw [Set.image_image] at this
        simpa [hf0] using this
  · intro s hs hs0
    exact absurd (Set.mem_singleton_iff.mp hs) hs0

end
end AEC
