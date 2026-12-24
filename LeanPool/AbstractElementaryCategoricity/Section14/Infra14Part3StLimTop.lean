/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section2.ChainLift
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: put f_i = ⋃_{j<i} f_j. The maps are coherent, so f_i is an onto isomorphism between these
  unions, with its required face restrictions.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} =
  \bigcup_{j<i} f_{j} $. The maps are coherent, so $ f_{i} $ is an onto isomorphism between these
  unions, with its required face restrictions.

Given a cube whose vertex ranges are the unions of the ranges of a chain of stages, the union of
the stage top maps is a pointed isomorphism of its tops with the required face restrictions,
extending every stage (aec.tex 5272, corrected against source/eventual.pdf). REPAIR OF STUB
DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_lim_top {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (I : Type u) [LinearOrder I] [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hmono : ∀ i j, i ≤ j → (S i).Le (S j))
    (C : LiftCube D PX PY h HX HY A κ)
    (hrX : ∀ t, Set.range (C.intoX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t))
    (hrY : ∀ t, Set.range (C.intoY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t)) :
    ∃ T : LiftStage D PX PY h HX HY A κ, T.toLiftCube = C ∧ ∀ i, (S i).Le T := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  -- transition maps between the stage tops
  have himgS : ∀ {i j : I}, i ≤ j → ∀ x, ∃ y,
      (S j).intoX.onVertex Finset.univ y = (S i).intoX.onVertex Finset.univ x :=
    fun hij x => (hmono _ _ hij).1 Finset.univ ⟨x, rfl⟩
  let m : ∀ {i j : I}, i ≤ j → Language.Embedding K.τ ((S i).UX.vertex Finset.univ).carrier
      ((S j).UX.vertex Finset.univ).carrier := fun hij => factorEmbedding _ _ (himgS hij)
  have hm : ∀ {i j : I} (hij : i ≤ j) x,
      (S j).intoX.onVertex Finset.univ (m hij x) = (S i).intoX.onVertex Finset.univ x :=
    fun hij x => factorEmbedding_apply _ _ _ x
  -- the stage tops inside the union tops
  have hgX : ∀ i x, ∃ y, C.intoX.onVertex Finset.univ y = (S i).intoX.onVertex Finset.univ x := by
    intro i x
    have hx : (S i).intoX.onVertex Finset.univ x ∈ Set.range (C.intoX.onVertex Finset.univ) := by
      rw [hrX]; exact Set.mem_iUnion.2 ⟨i, x, rfl⟩
    exact hx
  have hgY : ∀ i y, ∃ z, C.intoY.onVertex Finset.univ z = (S i).intoY.onVertex Finset.univ y := by
    intro i y
    have hy : (S i).intoY.onVertex Finset.univ y ∈ Set.range (C.intoY.onVertex Finset.univ) := by
      rw [hrY]; exact Set.mem_iUnion.2 ⟨i, y, rfl⟩
    exact hy
  let gX : ∀ i, Language.Embedding K.τ ((S i).UX.vertex Finset.univ).carrier
      (C.UX.vertex Finset.univ).carrier := fun i => factorEmbedding _ _ (hgX i)
  let gY : ∀ i, Language.Embedding K.τ ((S i).UY.vertex Finset.univ).carrier
      (C.UY.vertex Finset.univ).carrier := fun i => factorEmbedding _ _ (hgY i)
  have hgXa : ∀ i x, C.intoX.onVertex Finset.univ (gX i x) = (S i).intoX.onVertex Finset.univ x :=
    fun i x => factorEmbedding_apply _ _ _ x
  have hgYa : ∀ i y, C.intoY.onVertex Finset.univ (gY i y) = (S i).intoY.onVertex Finset.univ y :=
    fun i y => factorEmbedding_apply _ _ _ y
  have hcomm : ∀ {i j : I} (hij : i ≤ j) x,
      gY j ((S j).top (m hij x)) = gY i ((S i).top x) := by
    intro i j hij x
    obtain ⟨x', hx'1, hx'2⟩ := (hmono i j hij).2.2 x
    have he : m hij x = x' := ((S j).intoX.onVertex Finset.univ).injective ((hm hij x).trans
      hx'1.symm)
    apply (C.intoY.onVertex Finset.univ).injective
    rw [hgYa, hgYa, he, hx'2]
  obtain ⟨v, -, hv⟩ := chain_lift K (fun i => (S i).UX.vertex Finset.univ) m
    (fun i x => ((S i).intoX.onVertex Finset.univ).injective (hm (le_refl i) x))
    (fun {i j k} hij hjk => Language.Embedding.ext fun x => by
      simp only [Language.Embedding.comp_apply]
      exact ((S k).intoX.onVertex Finset.univ).injective
        ((hm (le_trans hij hjk) x).trans ((hm hjk _).trans (hm hij x)).symm))
    (fun i => (S i).UX.inK _)
    (fun hij => strong_factorEmbedding _ _ ((S _).intoX.onVertex_strong _)
      ((S _).intoX.onVertex_strong _) _)
    (C.UX.vertex Finset.univ) (C.UX.inK _) gX
    (fun i => strong_factorEmbedding _ _ ((S i).intoX.onVertex_strong _)
      (C.intoX.onVertex_strong _) _)
    (fun {i j} hij => Language.Embedding.ext fun x => by
      simp only [Language.Embedding.comp_apply]
      exact (C.intoX.onVertex Finset.univ).injective
        ((hgXa j _).trans ((hm hij x).trans (hgXa i x).symm)))
    (fun y => by
      have hy : C.intoX.onVertex Finset.univ y ∈ ⋃ i,
        Set.range ((S i).intoX.onVertex Finset.univ) := by
        rw [← hrX]; exact ⟨y, rfl⟩
      obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 hy
      exact ⟨i, x, (C.intoX.onVertex Finset.univ).injective ((hgXa i x).trans hx)⟩)
    (C.UY.vertex Finset.univ) (C.UY.inK _) (fun i => (gY i).comp (S i).top.toEmbedding)
    (fun i => K.strong_trans _ _ (strong_of_equiv K (S i).top ((S i).UX.inK _))
      (strong_factorEmbedding _ _ ((S i).intoY.onVertex_strong _) (C.intoY.onVertex_strong _) _))
    (fun {i j} hij => Language.Embedding.ext fun x => by
      simp only [Language.Embedding.comp_apply]
      exact hcomm hij x)
  have hvx : ∀ i x, v (gX i x) = gY i ((S i).top x) := fun i x => DFunLike.congr_fun (hv i) x
  have hsurj : Function.Surjective v := by
    intro y
    have hy : C.intoY.onVertex Finset.univ y ∈ ⋃ i,
      Set.range ((S i).intoY.onVertex Finset.univ) := by
      rw [← hrY]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hy
    refine ⟨gX i ((S i).top.symm w), ?_⟩
    rw [hvx]
    apply (C.intoY.onVertex Finset.univ).injective
    rw [hgYa, Language.Equiv.apply_symm_apply, hw]
  let top := embeddingEquivOfSurjective v hsurj
  have htop : ∀ x, top x = v x := fun x => rfl
  have top_pt : ∀ a, top (C.PUX.copy Finset.univ a) = C.PUY.copy Finset.univ a := by
    intro a
    have e1 : C.PUX.copy Finset.univ a = gX i0 ((S i0).PUX.copy Finset.univ a) := by
      apply (C.intoX.onVertex Finset.univ).injective
      rw [hgXa, show C.intoX.onVertex Finset.univ (C.PUX.copy Finset.univ a) =
        PX.copy Finset.univ a from
        DFunLike.congr_fun (C.ptX _) a]
      exact (DFunLike.congr_fun ((S i0).ptX _) a).symm
    rw [htop, e1, hvx, (S i0).top_pt]
    apply (C.intoY.onVertex Finset.univ).injective
    rw [hgYa, show C.intoY.onVertex Finset.univ (C.PUY.copy Finset.univ a) =
      PY.copy Finset.univ a from
      DFunLike.congr_fun (C.ptY _) a]
    exact DFunLike.congr_fun ((S i0).ptY _) a
  have top_face : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.UX.vertex s).carrier),
      C.intoY.onVertex Finset.univ (top (C.UX.le (Finset.subset_univ s) x)) =
        Y.le (Finset.subset_univ s) (h.onFace s hs (C.intoX.onVertex s x)) := by
    intro s hs x
    have hx : C.intoX.onVertex s x ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) := by
      rw [← hrX]; exact ⟨x, rfl⟩
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.1 hx
    have e1 : C.UX.le (Finset.subset_univ s) x = gX i ((S i).UX.le (Finset.subset_univ s) z) := by
      apply (C.intoX.onVertex Finset.univ).injective
      have hc1 := DFunLike.congr_fun (C.intoX.comm (Finset.subset_univ s)) x
      have hc2 := DFunLike.congr_fun ((S i).intoX.comm (Finset.subset_univ s)) z
      simp only [Language.Embedding.comp_apply] at hc1 hc2
      rw [hgXa, hc1, hc2, hz]
    rw [htop, e1, hvx, hgYa, (S i).top_face s hs z, hz]
  let T : LiftStage D PX PY h HX HY A κ :=
    { toLiftCube := C, top := top, top_pt := top_pt, top_face := top_face }
  refine ⟨T, rfl, fun i => ⟨fun t => ?_, fun t => ?_, fun x => ?_⟩⟩
  · change Set.range ((S i).intoX.onVertex t) ⊆ Set.range (C.intoX.onVertex t)
    rw [hrX t]
    exact Set.subset_iUnion (fun i => Set.range ((S i).intoX.onVertex t)) i
  · change Set.range ((S i).intoY.onVertex t) ⊆ Set.range (C.intoY.onVertex t)
    rw [hrY t]
    exact Set.subset_iUnion (fun i => Set.range ((S i).intoY.onVertex t)) i
  · refine ⟨gX i x, hgXa i x, ?_⟩
    change C.intoY.onVertex Finset.univ (top (gX i x)) = _
    rw [htop, hvx, hgYa]

end
end AEC
