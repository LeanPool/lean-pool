/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110
public import LeanPool.AbstractElementaryCategoricity.Section11.PointBasis
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7Image

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: source/openai-tex/build/sections/11-geometric-systems.tex:598-608
- step: Types in the pointed scheme over a whole pointed base are the underlying K-types: an
  amalgam or type identification over that base already fixes the point.
- reading: on zero axes an arrow of `G_∅` is a pointed strong embedding for which some basis of
  the domain's point set extends to a basis of the codomain's (aec.tex 4338). A K-amalgam of the
  roots over `X_∅` carries the copy of `M₀` (it commutes with `f₀, f₁`, which fix the point), so
  it is a pointed model; with a basis of its point set it is a pointed zero-axis system, and both
  maps are arrows of `G_∅` (Lemma 11.4: independent images extend to bases).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_10_zero_lift (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n = 0)
    (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
    (P1 : Y1.IsPointed D) (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1)
    (hf0 : f0.IsPointed PX P0) (hf1 : f1.IsPointed PX P1)
    (hc0 : ∀ t, D.lam0 ≤ Model.card (Y0.vertex t)) (hc1 : ∀ t, D.lam0 ≤ Model.card (Y1.vertex t))
    {μ : Cardinal.{u}} (hY0 : Y0.UniformAt μ)
    {k : ℕ} (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier) (b1 : ∀ i, (Y1.vertex (labs i)).carrier)
    (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
    (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier)
    (hN : K.Mem N) (hh0 : ∀ t, K.Strong (h0 t)) (hh1 : ∀ t, K.Strong (h1 t))
    (hcomm : ∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t))
    (hb : ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i)) (hcN : Model.card N ≤ μ) :
    SamePointedGeometricType D μ P0 P1 f0 f1 labs b0 b1 := by
  classical
  subst hn
  have hsub : ∀ s t : Finset (Fin 0), s = t := fun s t => Subsingleton.elim s t
  have hL0 : (∅ : Finset (Fin 0)) ∈ L := hL.empty_mem
  let u : Finset (Fin 0) := Finset.univ
  let c : Language.Embedding K.τ D.M0.carrier N.carrier := (h0 u).comp (P0.copy u)
  have hc : K.Strong c := K.strong_trans _ _ (P0.copy_strong u) (hh0 u)
  have hcardN : D.lam0 ≤ Model.card N :=
    (hc0 u).trans (Cardinal.mk_le_of_injective (h0 u).injective)
  have hc1eq : (h1 u).comp (P1.copy u) = c := by
    have e0 := hf0 u
    have e1 := hf1 u
    have e := hcomm u
    change (h1 u).comp (P1.copy u) = (h0 u).comp (P0.copy u)
    rw [← e0, ← e1]
    ext x
    exact DFunLike.congr_fun e.symm (PX.copy u x)
  -- the images of the named pieces are finitely independent in `N`
  have himg : ∀ (Y : GeometricSystem K 0 L) (P : Y.IsPointed D)
      (h : ∀ t, Language.Embedding K.τ (Y.vertex t).carrier N.carrier),
      (∀ t, K.Strong (h t)) → (∀ t, D.lam0 ≤ Model.card (Y.vertex t)) →
      (h u).comp (P.copy u) = c →
      ∀ F : Set N.carrier, F.Finite →
        F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y.piece s hs ∧ h s z = y} →
        pointIndep D N c F := by
    intro Y P h hh hcY hcopy F hF hFsub
    let F0 : Set (Y.vertex u).carrier := (h u) ⁻¹' F
    have hF0 : F0.Finite := hF.preimage (h u).injective.injOn
    have hF0sub : F0 ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y.piece s hs ∧
        Y.le (Finset.subset_univ s) z = y} := by
      intro z hz
      obtain ⟨s, hs, z', hz', hzz⟩ := hFsub hz
      obtain rfl : s = u := hsub s u
      have hz'' : z' = z := (h u).injective hzz
      subst hz''
      refine ⟨_, hs, z', hz', ?_⟩
      rw [show Y.le (Finset.subset_univ _) = Language.Embedding.refl K.τ _ from Y.le_refl _]
      rfl
    obtain ⟨ys, hI, hys⟩ := P.piece_indep F0 hF0 hF0sub
    have hI' := infra_10_7_image K D hD (Y.vertex u) N (P.copy u) (h u) (Y.inK u) hN
      (P.copy_strong u) (hh u) (hcY u) hls0 ys hI
    rw [hcopy] at hI'
    refine ⟨ys.map (h u), hI', fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨s, hs, z', hz', rfl⟩ := hFsub hz
      obtain rfl : s = u := hsub s u
      exact List.mem_map.mpr ⟨z', (hys z').mp hz, rfl⟩
    · intro hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
      exact (hys z').mpr hz'
  obtain ⟨Q0, hAQ0, hQ0, hspan0⟩ := exists_point_basis K D hD N c hN hc hcardN hls0
    {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y0.piece s hs ∧ h0 s z = y}
    (fun F hF hFs => himg Y0 P0 h0 hh0 hc0 rfl F hF hFs)
  obtain ⟨Q1, hAQ1, hQ1, hspan1⟩ := exists_point_basis K D hD N c hN hc hcardN hls0
    {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y1.piece s hs ∧ h1 s z = y}
    (fun F hF hFs => himg Y1 P1 h1 hh1 hc1 hc1eq F hF hFs)
  have hlow : ∀ (Q : Set N.carrier) (t : Finset (Fin 0)),
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ Q ∧
        (Language.Embedding.refl K.τ N.carrier) z = y} = Q := by
    intro Q t
    ext y
    constructor
    · rintro ⟨s, hs, hst, z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨∅, hL0, Finset.empty_subset t, y, hy, rfl⟩
  let Z : GeometricSystem K 0 L := {
    admissible := hL
    level := μ
    vertex := fun _ => N
    inK := fun _ => hN
    le := fun _ => Language.Embedding.refl K.τ N.carrier
    le_strong := fun _ => K.strong_refl N hN
    le_refl := fun _ => rfl
    le_trans := fun _ _ => by ext; rfl
    indep := fun _ => pointIndep D N c
    inP := fun _ => {x | InPointSet D N c x}
    piece := fun _ _ => Q0
    pieceRank := fun _ _ => #Q0
    piece_card := fun _ _ => rfl
    span := fun t => by
      show {x | InPointSet D N c x} = PointClosureOf (pointIndep D N c)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ Q0 ∧
          (Language.Embedding.refl K.τ N.carrier) z = y}
      rw [hlow Q0 t]
      exact hspan0 }
  let PZ : Z.IsPointed D := {
    copy := fun _ => c
    copy_strong := fun _ => hc
    copy_delta := fun _ =>
      D.Delta_strong _ _ _ _ (Y0.inK u) hN (hh0 u) (P0.copy_delta u)
    root_diagram := D.HasDiagram_strong _ _ _ _ (Y0.inK u) hN (hh0 u) (P0.diagram u)
    copy_comm := fun _ => by ext; rfl
    inP_eq := fun _ => rfl
    indep_eq := fun _ _ => Iff.rfl
    piece_disjoint := fun s _ t _ hst => absurd (hsub s t) hst
    piece_indep := fun F hF hFs => hQ0 F hF (by
      intro y hy
      obtain ⟨s, hs, z, hz, rfl⟩ := hFs hy
      exact hz) }
  have wit : ∀ Q : Set N.carrier,
      (∀ F : Set N.carrier, F.Finite → F ⊆ Q → pointIndep D N c F) →
      {x | InPointSet D N c x} = PointClosureOf (pointIndep D N c) Q →
      Z.IsWitnessingPartition (fun _ _ => Q) := by
    intro Q hQ hspan
    refine ⟨fun s _ t _ hst => absurd (hsub s t) hst, fun F hF hFs => hQ F hF ?_, fun t => ?_⟩
    · intro y hy
      obtain ⟨s, hs, z, hz, rfl⟩ := hFs hy
      exact hz
    · change {x | InPointSet D N c x} = PointClosureOf (pointIndep D N c)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ Q ∧
          (Language.Embedding.refl K.τ N.carrier) z = y}
      rw [hlow Q t]
      exact hspan
  let g0 : PointedSystemMap P0 PZ := {
    onVertex := h0
    onVertex_strong := hh0
    comm := by
      intro s t h
      obtain rfl : s = t := hsub s t
      ext x
      change h0 _ (Y0.le h x) = h0 _ x
      rw [show Y0.le h = Language.Embedding.refl K.τ _ from Y0.le_refl _]
      rfl
    pointed := by
      intro t
      obtain rfl : t = u := hsub t u
      rfl
    extends_witness := ⟨Y0.piece, fun _ _ => Q0, P0.piece_witnessing, wit Q0 hQ0 hspan0,
      fun s hs => by
        rintro _ ⟨z, hz, rfl⟩
        exact hAQ0 ⟨s, hs, z, hz, rfl⟩⟩ }
  let g1 : PointedSystemMap P1 PZ := {
    onVertex := h1
    onVertex_strong := hh1
    comm := by
      intro s t h
      obtain rfl : s = t := hsub s t
      ext x
      change h1 _ (Y1.le h x) = h1 _ x
      rw [show Y1.le h = Language.Embedding.refl K.τ _ from Y1.le_refl _]
      rfl
    pointed := by
      intro t
      obtain rfl : t = u := hsub t u
      exact hc1eq
    extends_witness := ⟨Y1.piece, fun _ _ => Q1, P1.piece_witnessing, wit Q1 hQ1 hspan1,
      fun s hs => by
        rintro _ ⟨z, hz, rfl⟩
        exact hAQ1 ⟨s, hs, z, hz, rfl⟩⟩ }
  -- `Z` is uniform at `μ`: its piece contains the image of `Y0`'s piece (rank `μ`) and lies in
  -- `N`, of size at most `μ` (aec.tex 4316 "At an eligible uniform level µ, all vertices have
  -- size µ").
  have hQ0card : #Q0 = μ := by
    refine le_antisymm ((Cardinal.mk_set_le Q0).trans hcN) ?_
    have hpc := Y0.piece_card ∅ hL0
    rw [hY0.2 ∅ hL0] at hpc
    rw [← hpc]
    refine Cardinal.mk_le_of_injective (f := fun z : Y0.piece ∅ hL0 =>
      (⟨h0 ∅ z.val, hAQ0 ⟨∅, hL0, z.val, z.property, rfl⟩⟩ : Q0)) ?_
    intro a b hab
    exact Subtype.ext ((h0 ∅).injective (congrArg Subtype.val hab))
  have hZu : Z.UniformAt μ := ⟨rfl, fun _ _ => hQ0card⟩
  exact ⟨Z, PZ, hZu, g0, g1, hcomm, hb⟩

end
end AEC
