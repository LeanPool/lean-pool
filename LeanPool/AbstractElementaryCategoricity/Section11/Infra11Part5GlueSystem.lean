/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description,
  arrow to system: the glued system
- excerpt: aec.tex 4372 "Conversely, extend pieces of X to pieces of Y along such an arrow, give
  the old pieces labels s and their complements labels s ∪ {k}, and use X and Y as the two layers.
  The span identities give a system of shape L'."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace Glue115

open Finset

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

theorem le_self' (X : GeometricSystem K n L) {s : Finset (Fin n)} (h : s ⊆ s)
    (x : (X.vertex s).carrier) : X.le h x = x := by
  rw [show h = Finset.Subset.refl s from rfl, X.le_refl]; rfl

theorem le_le (X : GeometricSystem K n L) {s t u : Finset (Fin n)} (h₁ : s ⊆ t) (h₂ : t ⊆ u)
    (x : (X.vertex s).carrier) : X.le h₂ (X.le h₁ x) = X.le (h₁.trans h₂) x := by
  rw [X.le_trans h₁ h₂]; rfl

theorem comm_apply {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y) {s t : Finset (Fin n)}
    (h : s ⊆ t) (x : (X.vertex s).carrier) : f.onVertex t (X.le h x) = Y.le h (f.onVertex s x) := by
  have := congrArg (fun g => g x) (f.comm h)
  simpa using this

theorem family_transport (X : GeometricSystem K n L)
    (P : ∀ s, s ∈ L → Set (X.vertex s).carrier) {u u' : Finset (Fin n)} (h : u = u')
    (e : u ⊆ u') (hu : u ∈ L) (hu' : u' ∈ L) : X.le e '' P u hu = P u' hu' := by
  subst h
  ext y; simp [le_self']

theorem indep_transport (X : GeometricSystem K n L) {u u' : Finset (Fin n)} (h : u = u')
    (e : u ⊆ u') (S : Set (X.vertex u).carrier) : X.indep u' (X.le e '' S) ↔ X.indep u S := by
  subst h
  have : X.le e '' S = S := by ext y; simp [le_self']
  rw [this]

theorem le_surjective (X : GeometricSystem K n L) {u u' : Finset (Fin n)} (h : u = u')
    (e : u ⊆ u') : Function.Surjective (X.le e) := by
  subst h
  intro y; exact ⟨y, le_self' X e y⟩

theorem PointClosureOf.image_equiv {α β : Type u} (e : α ≃ β) {iA : Set α → Prop}
    {iB : Set β → Prop} (hpres : ∀ S : Set α, iA S ↔ iB (e '' S)) (A : Set α) :
    PointClosureOf iB (e '' A) = e '' PointClosureOf iA A := by
  ext y
  constructor
  · intro hy
    have hpres' : ∀ T : Set β, iB T ↔ iA (e.symm '' T) := by
      intro T; rw [hpres, ← Set.image_comp]; simp
    have := PointClosureOf.image e.symm e.symm.injective hpres' hy
    rw [← Set.image_comp] at this
    simp only [Equiv.symm_comp_self, Set.image_id] at this
    exact ⟨e.symm y, this, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact PointClosureOf.image e e.injective hpres hx

/-- A substructure of a model, as a model. -/
abbrev subModel (N : Model K.τ) (S : Language.Substructure K.τ N.carrier) : Model K.τ :=
  ⟨S, inferInstance⟩

/-- A substructure that is the range of a strong embedding is strong (by isomorphism). -/
theorem strong_subtype {M N : Model K.τ} (g : Language.Embedding K.τ M.carrier N.carrier)
    (hg : K.Strong g) (S : Language.Substructure K.τ N.carrier)
    (hS : ∀ y, y ∈ S ↔ ∃ x, g x = y) :
    K.Strong (M := subModel N S) (N := N) S.subtype := by
  let g' : Language.Embedding K.τ M.carrier (subModel N S).carrier :=
    Language.Embedding.codRestrict S g (fun x => (hS _).mpr ⟨x, rfl⟩)
  have hsurj : Function.Surjective g' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (hS y).mp hy
    exact ⟨x, rfl⟩
  let e := embeddingEquivOfSurjective g' hsurj
  have hmem : K.Mem (subModel N S) := K.iso_closed ⟨e⟩ (K.strong_mem_dom g hg)
  have heq : S.subtype = g.comp e.symm.toEmbedding := by
    ext y
    have h1 : g' (e.symm y) = y := e.apply_symm_apply y
    calc S.subtype y = (g' (e.symm y) : S).val := by rw [h1]; rfl
      _ = _ := rfl
  rw [heq]
  exact K.strong_trans _ _ (strong_of_equiv K e.symm hmem) hg


theorem toOld_mem {Q : Set (Finset (Fin n))} (hQ : Q ⊆ L) {t : Finset (Fin (n + 1))}
    (ht : t ∈ extendFamily n L Q) : toOld n t ∈ L := by
  rcases mem_extendFamily.mp ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
  · rw [toOld_castUp]; exact hs
  · rw [toOld_withLast]; exact hQ hq

section construction

variable {Q : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)

/-- The carrier of the glued vertex `t` inside `Y_{t ∖ {k}}`: everything when `k ∈ t`, the image
of `X_{t ∖ {k}}` otherwise (the lower layer is `X`, identified with its image in `Y`). -/
def R (t : Finset (Fin (n + 1))) : Language.Substructure K.τ (Y.vertex (toOld n t)).carrier :=
  if Fin.last n ∈ t then ⊤ else (f.onVertex (toOld n t)).toHom.range

theorem mem_R {t : Finset (Fin (n + 1))} {y : (Y.vertex (toOld n t)).carrier} :
    y ∈ R f t ↔ Fin.last n ∈ t ∨ ∃ x, f.onVertex (toOld n t) x = y := by
  unfold R
  split_ifs with h
  · simp [h]
  · change (∃ x, (f.onVertex (toOld n t)).toHom x = y) ↔ _
    simp [h]

/-- The glued vertex. -/
abbrev V (t : Finset (Fin (n + 1))) : Model K.τ := subModel (Y.vertex (toOld n t)) (R f t)

theorem strongR (t : Finset (Fin (n + 1))) :
    K.Strong (M := V f t) (N := Y.vertex (toOld n t)) (R f t).subtype := by
  by_cases hl : Fin.last n ∈ t
  · exact strong_subtype (Language.Embedding.refl K.τ _) (K.strong_refl _ (Y.inK _)) _
      (fun y => by simp [mem_R, hl])
  · exact strong_subtype (f.onVertex _) (f.onVertex_strong _) _ (fun y => by simp [mem_R, hl])

/-- The glued inclusion. -/
noncomputable def le' {s t : Finset (Fin (n + 1))} (h : s ⊆ t) :
    Language.Embedding K.τ (V f s).carrier (V f t).carrier :=
  Language.Embedding.codRestrict (R f t) ((Y.le (toOld_mono h)).comp (R f s).subtype) (by
    intro c
    rcases (mem_R f).mp c.property with hl | ⟨x, hx⟩
    · exact (mem_R f).mpr (Or.inl (h hl))
    · refine (mem_R f).mpr (Or.inr ⟨X.le (toOld_mono h) x, ?_⟩)
      rw [comm_apply, hx]; rfl)


/-- The glued pieces: `H_s` of `X` at `s`, the complement `C_s` at `s ∪ {k}`. -/
def gPiece (hQ : Q ⊆ L) (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (t : Finset (Fin (n + 1)))
    (ht : t ∈ extendFamily n L Q) : Set (V f t).carrier :=
  if Fin.last n ∈ t then Subtype.val ⁻¹' C (toOld n t) (toOld_mem hQ ht)
  else Subtype.val ⁻¹' (f.onVertex (toOld n t) '' X.piece (toOld n t) (toOld_mem hQ ht))

/-- The glued system (aec.tex 4372). -/
noncomputable def glued (hL : Admissible n L) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
    (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier) :
    GeometricSystem K (n + 1) (extendFamily n L Q) where
  admissible := Admissible.step hL hQ hQu
  level := X.level
  vertex := V f
  inK t := K.strong_mem_dom _ (strongR f t)
  le := le' f
  le_strong {s t} h := K.coherence (M₂ := Y.vertex (toOld n t)) (le' f h)
    ((Y.le (toOld_mono h)).comp (R f s).subtype) (R f t).subtype
    (K.strong_trans _ _ (strongR f s) (Y.le_strong _)) (strongR f t)
    (Language.Embedding.ext fun _c => rfl)
  le_refl _s := Language.Embedding.ext fun _c => Subtype.ext (le_self' Y _ _)
  le_trans _h₁ _h₂ := Language.Embedding.ext fun _c => Subtype.ext (le_le Y _ _ _).symm
  indep t S := Y.indep (toOld n t) (Subtype.val '' S)
  inP t := PointClosureOf (fun S => Y.indep (toOld n t) (Subtype.val '' S))
    {y | ∃ s, ∃ hs : s ∈ extendFamily n L Q, ∃ hst : s ⊆ t, ∃ z,
      z ∈ gPiece f hQ C s hs ∧ le' f hst z = y}
  piece := gPiece f hQ C
  pieceRank t ht := #(gPiece f hQ C t ht)
  piece_card _ _ := rfl
  span _ := rfl

theorem glued_inP (hL : Admissible n L) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
    (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (t : Finset (Fin (n + 1))) :
    (glued f hL hQ hQu C).inP t =
      PointClosureOf (α := (V f t).carrier) (fun S => Y.indep (toOld n t) (Subtype.val '' S))
      {y : (V f t).carrier | ∃ s, ∃ hs : s ∈ extendFamily n L Q, ∃ hst : s ⊆ t, ∃ z,
        z ∈ gPiece f hQ C s hs ∧ le' f hst z = y} := rfl

/-- The lower identification `X_s ≅ Z_s`. -/
noncomputable def a0 (s : Finset (Fin n)) :
    Language.Embedding K.τ (X.vertex s).carrier (V f (castUp n s)).carrier :=
  Language.Embedding.codRestrict _
    ((Y.le (le_of_eq (toOld_castUp s).symm)).comp (f.onVertex s)) (fun x =>
      (mem_R f).mpr (Or.inr ⟨X.le (le_of_eq (toOld_castUp s).symm) x, comm_apply f _ x⟩))

theorem a0_surj (s : Finset (Fin n)) : Function.Surjective (a0 f s) := by
  rintro ⟨y, hy⟩
  rcases (mem_R f).mp hy with hl | ⟨x', rfl⟩
  · exact absurd hl (last_not_mem_castUp n s)
  · refine ⟨X.le (le_of_eq (toOld_castUp s)) x', Subtype.ext ?_⟩
    change Y.le _ (f.onVertex s (X.le _ x')) = _
    rw [comm_apply, le_le, le_self']

/-- The upper identification `Y_s ≅ Z_{s ∪ {k}}`. -/
noncomputable def b0 (s : Finset (Fin n)) :
    Language.Embedding K.τ (Y.vertex s).carrier (V f (withLast n s)).carrier :=
  Language.Embedding.codRestrict _ (Y.le (le_of_eq (toOld_withLast s).symm)) (fun _y =>
      (mem_R f).mpr (Or.inl (last_mem_withLast n s)))

theorem b0_surj (s : Finset (Fin n)) : Function.Surjective (b0 f s) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := le_surjective Y (toOld_withLast s).symm (le_of_eq (toOld_withLast s).symm) y
  exact ⟨x, Subtype.ext hx⟩

end construction


section facts

variable {Q : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
  (hL : Admissible n L) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
  (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier)

theorem piece_castUp {s : Finset (Fin n)} (hs : s ∈ L) :
    a0 f s '' X.piece s hs = gPiece f hQ C (castUp n s) (castUp_mem_extendFamily hs) := by
  have ht := family_transport X (fun s hs => X.piece s hs) (toOld_castUp s).symm
    (le_of_eq (toOld_castUp s).symm) hs (toOld_mem hQ (castUp_mem_extendFamily (Q := Q) hs))
  ext ⟨y, hy⟩
  unfold gPiece
  simp only [last_not_mem_castUp n s, ↓reduceIte, Set.mem_preimage]
  rw [← ht]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨X.le _ x, ⟨x, hx, rfl⟩, ?_⟩
    rw [comm_apply]; exact congrArg Subtype.val hxy
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
    refine ⟨x, hx, Subtype.ext ?_⟩
    change Y.le _ (f.onVertex s x) = y
    rw [← comm_apply]; exact hxy

theorem complement_withLast (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅)
    {s : Finset (Fin n)} (hs : s ∈ L) :
    b0 f s '' C s hs = (glued f hL hQ hQu C).upperComplement s hs := by
  by_cases hq : s ∈ Q
  · have ht := family_transport Y C (toOld_withLast s).symm (le_of_eq (toOld_withLast s).symm) hs
      (toOld_mem hQ (withLast_mem_extendFamily (L := L) hq))
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨hq, ?_⟩
      change b0 f s c ∈ gPiece f hQ C _ (withLast_mem_extendFamily hq)
      unfold gPiece
      simp only [last_mem_withLast n s, ↓reduceIte]
      rw [Set.mem_preimage, ← ht]; exact ⟨c, hc, rfl⟩
    · rintro ⟨_, hy⟩
      change y ∈ gPiece f hQ C _ (withLast_mem_extendFamily hq) at hy
      unfold gPiece at hy
      simp only [last_mem_withLast n s, ↓reduceIte] at hy
      rw [Set.mem_preimage, ← ht] at hy
      obtain ⟨c, hc, hcy⟩ := hy
      exact ⟨c, hc, Subtype.ext hcy⟩
  · ext y
    simp only [hCn s hs hq, Set.image_empty, GeometricSystem.upperComplement,
      Set.mem_empty_iff_false, false_iff]
    rintro ⟨h, -⟩; exact hq h

theorem indep_castUp (s : Finset (Fin n)) (S : Set (X.vertex s).carrier) :
    (glued f hL hQ hQu C).indep (castUp n s) (a0 f s '' S) ↔ X.indep s S := by
  change Y.indep _ (Subtype.val '' (a0 f s '' S)) ↔ _
  rw [Set.image_image,
    show (fun x => (a0 f s x).val) = (fun x => Y.le (le_of_eq (toOld_castUp s).symm)
      (f.onVertex s x)) from rfl, ← Set.image_image (Y.le _),
    indep_transport Y (toOld_castUp s).symm, ← f.indep_image]

theorem indep_withLast (s : Finset (Fin n)) (S : Set (Y.vertex s).carrier) :
    (glued f hL hQ hQu C).indep (withLast n s) (b0 f s '' S) ↔ Y.indep s S := by
  change Y.indep _ (Subtype.val '' (b0 f s '' S)) ↔ _
  rw [Set.image_image,
    show (fun x => (b0 f s x).val) = Y.le (le_of_eq (toOld_withLast s).symm) from rfl,
    indep_transport Y (toOld_withLast s).symm]

theorem lower_castUp (s : Finset (Fin n)) :
    {y | ∃ u, ∃ hu : u ∈ extendFamily n L Q, ∃ hut : u ⊆ castUp n s, ∃ z,
      z ∈ gPiece f hQ C u hu ∧ le' f hut z = y} = a0 f s '' X.lower s := by
  ext y
  constructor
  · rintro ⟨u, hu, hut, z, hz, rfl⟩
    have hl : Fin.last n ∉ u := fun h => last_not_mem_castUp n s (hut h)
    unfold gPiece at hz
    simp only [hl, ↓reduceIte] at hz
    obtain ⟨p, hp, hpz⟩ := hz
    have hus : toOld n u ⊆ s := (toOld_mono hut).trans (le_of_eq (toOld_castUp s))
    refine ⟨X.le hus p, ⟨toOld n u, toOld_mem hQ hu, hus, p, hp, rfl⟩, Subtype.ext ?_⟩
    change Y.le _ (f.onVertex s (X.le hus p)) = Y.le _ z.val
    rw [← hpz, comm_apply, le_le]
  · rintro ⟨x, ⟨u', hu', hus, p, hp, rfl⟩, rfl⟩
    refine ⟨castUp n u', castUp_mem_extendFamily hu', castUp_mono hus, a0 f u' p, ?_, ?_⟩
    · rw [← piece_castUp f hQ C hu']; exact ⟨p, hp, rfl⟩
    · apply Subtype.ext
      change Y.le _ (Y.le _ (f.onVertex u' p)) = Y.le _ (f.onVertex s (X.le hus p))
      rw [comm_apply, le_le, le_le]

include hL hQu in
theorem lower_withLast (hC : IsPieceExtension f C)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅) (s : Finset (Fin n)) :
    {y | ∃ u, ∃ hu : u ∈ extendFamily n L Q, ∃ hut : u ⊆ withLast n s, ∃ z,
      z ∈ gPiece f hQ C u hu ∧ le' f hut z = y} = b0 f s '' Y.lower s := by
  ext y
  constructor
  · rintro ⟨u, hu, hut, z, hz, rfl⟩
    have hus : toOld n u ⊆ s := (toOld_mono hut).trans (le_of_eq (toOld_withLast s))
    have hq : z.val ∈ Y.piece (toOld n u) (toOld_mem hQ hu) := by
      unfold gPiece at hz
      split_ifs at hz with hl
      · rw [← (hC _ _).2]; exact Or.inr hz
      · exact f.extends_piece _ _ hz
    refine ⟨Y.le hus z.val, ⟨toOld n u, toOld_mem hQ hu, hus, z.val, hq, rfl⟩, Subtype.ext ?_⟩
    change Y.le _ (Y.le hus z.val) = Y.le _ z.val
    rw [le_le]
  · rintro ⟨x, ⟨u', hu', hus, q, hq, rfl⟩, rfl⟩
    rw [← (hC u' hu').2] at hq
    rcases hq with ⟨p, hp, rfl⟩ | hq
    · refine ⟨castUp n u', castUp_mem_extendFamily hu', castUp_subset_withLast_iff.mpr hus,
        a0 f u' p, ?_, ?_⟩
      · rw [← piece_castUp f hQ C hu']; exact ⟨p, hp, rfl⟩
      · apply Subtype.ext
        change Y.le _ (Y.le _ (f.onVertex u' p)) = Y.le _ (Y.le hus (f.onVertex u' p))
        rw [le_le, le_le]
    · have hQ' : u' ∈ Q := by
        by_contra h
        rw [hCn u' hu' h] at hq; exact hq
      have hmem : b0 f u' q ∈ (glued f hL hQ hQu C).upperComplement u' hu' := by
        rw [← complement_withLast f hL hQ hQu C hCn hu']; exact ⟨q, hq, rfl⟩
      obtain ⟨_, hmem⟩ := hmem
      refine ⟨withLast n u', withLast_mem_extendFamily hQ', withLast_mono hus, b0 f u' q,
        hmem, ?_⟩
      apply Subtype.ext
      change Y.le _ (Y.le _ q) = Y.le _ (Y.le hus q)
      rw [le_le, le_le]

end facts

end Glue115

open Glue115 in
/-- The glued system of shape `L'`: lower layer `X`, upper layer `Y`, old pieces at the labels `s`,
complements at the labels `s ∪ {k}`; its vertices are identified with those of `X` and `Y`
compatibly with inclusions, the arrow, independence, point sets and pieces, and it is uniform
at `µ` (aec.tex 4372). -/
theorem infra_11_5_glue_system (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (_hD : D.ProductAxioms) (_hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u})
    (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
    (X Y : GeometricSystem K n L) (hX : X.UniformAt μ) (_hY : Y.UniformAt μ)
    (f : GeometricArrow K X Y) (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hC : IsPieceExtension f C) (hCQ : ∀ s (hs : s ∈ L), s ∈ Q → #(C s hs) = μ)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅) :
    ∃ (Z : GeometricSystem K (n + 1) (extendFamily n L Q))
      (a : ∀ s, (X.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
      (b : ∀ s, (Y.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier),
      Z.UniformAt μ ∧
      (∀ {s t} (h : s ⊆ t) x, a t (X.le h x) = Z.le (castUp_mono h) (a s x)) ∧
      (∀ {s t} (h : s ⊆ t) y, b t (Y.le h y) = Z.le (withLast_mono h) (b s y)) ∧
      (∀ s x, b s (f.onVertex s x) = Z.layerMap hL hQ s (a s x)) ∧
      (∀ s (S : Set (X.vertex s).carrier), Z.indep (castUp n s) (a s '' S) ↔ X.indep s S) ∧
      (∀ s (S : Set (Y.vertex s).carrier), Z.indep (withLast n s) (b s '' S) ↔ Y.indep s S) ∧
      (∀ s, Z.inP (castUp n s) = a s '' X.inP s) ∧
      (∀ s, Z.inP (withLast n s) = b s '' Y.inP s) ∧
      (∀ s (hs : s ∈ L), a s '' X.piece s hs =
        Z.piece (castUp n s) (castUp_mem_extendFamily hs)) ∧
      (∀ s (hs : s ∈ L), b s '' C s hs = Z.upperComplement s hs) := by
  -- aec.tex 4372: the lower layer is `X` (realized as its image in `Y`), the upper layer is `Y`,
  -- the old pieces keep the labels `s` and the complements `C_s` get the labels `s ∪ {k}`.
  let Z := glued f hL hQ hQu C
  let ea : ∀ s, (X.vertex s).carrier ≃ (Z.vertex (castUp n s)).carrier := fun s =>
    Equiv.ofBijective (a0 f s) ⟨(a0 f s).injective, a0_surj f s⟩
  let eb : ∀ s, (Y.vertex s).carrier ≃ (Z.vertex (withLast n s)).carrier := fun s =>
    Equiv.ofBijective (b0 f s) ⟨(b0 f s).injective, b0_surj f s⟩
  refine ⟨Z, fun s => embeddingEquivOfSurjective (a0 f s) (a0_surj f s),
    fun s => embeddingEquivOfSurjective (b0 f s) (b0_surj f s), ⟨hX.1, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    change #(gPiece f hQ C t ht) = μ
    rcases mem_extendFamily.mp ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
    · rw [← piece_castUp f hQ C hs, Cardinal.mk_image_eq (a0 f s).injective, X.piece_card]
      exact hX.2 s hs
    · have h := complement_withLast f hL hQ hQu C hCn (hQ hq)
      have : gPiece f hQ C (withLast n s) ht = b0 f s '' C s (hQ hq) := by
        rw [h]; ext y; exact ⟨fun hy => ⟨hq, hy⟩, fun ⟨_, hy⟩ => hy⟩
      rw [this, Cardinal.mk_image_eq (b0 f s).injective]
      exact hCQ s (hQ hq) hq
  · intro s t h x
    apply Subtype.ext
    change Y.le _ (f.onVertex t (X.le h x)) = Y.le _ (Y.le _ (f.onVertex s x))
    rw [comm_apply, le_le, le_le]
  · intro s t h y
    apply Subtype.ext
    change Y.le _ (Y.le h y) = Y.le _ (Y.le _ y)
    rw [le_le, le_le]
  · intro s x
    apply Subtype.ext
    change Y.le _ (f.onVertex s x) = Y.le _ (Y.le _ (f.onVertex s x))
    rw [le_le]
  · exact fun s S => indep_castUp f hL hQ hQu C s S
  · exact fun s S => indep_withLast f hL hQ hQu C s S
  · intro s
    change Z.inP (castUp n s) = ea s '' X.inP s
    rw [glued_inP, lower_castUp f hQ C s, X.span_lower]
    exact PointClosureOf.image_equiv (ea s)
      (fun S => (indep_castUp f hL hQ hQu C s S).symm) _
  · intro s
    change Z.inP (withLast n s) = eb s '' Y.inP s
    rw [glued_inP, lower_withLast f hL hQ hQu C hC hCn s, Y.span_lower]
    exact PointClosureOf.image_equiv (eb s)
      (fun S => (indep_withLast f hL hQ hQu C s S).symm) _
  · exact fun s hs => piece_castUp f hQ C hs
  · exact fun s hs => complement_withLast f hL hQ hQu C hCn hs

end
end AEC
