/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.MarkLayout
public import LeanPool.AbstractElementaryCategoricity.Section8.FixedPrefixPresentation

/-! # Increment marked -/

@[expose] public section

namespace AEC.CubeScheme

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {C : CubeScheme K n}
  {D : CubeScheme K (n + 1)} {p : StationaryPrescription K _ C.W}
  {μ ν : Cardinal.{u}} {hμ : μ ∈ D.W.eligible} {hν : ν ∈ D.W.eligible}
  {A : D.W.Object μ hμ} {B : D.W.Object ν hν}

/-- Unlike `Layer.arr`, restriction on the underlying systems does not assume permission. -/
def Layer.restrictArrow {b} (L : Layer D C b)
    (f : SystemArrow K _ (D.W.asSystem hμ A) (D.W.asSystem hν B)) :
    SystemArrow K _ (C.W.asSystem _ (L.obj A)) (C.W.asSystem _ (L.obj B)) where
  onVertex v := (L.iso B v).toEmbedding.comp
    ((f.onVertex (L.vmap v)).comp (L.iso A v).symm.toEmbedding)
  onVertex_strong v := K.strong_trans _ _
    (K.strong_trans _ _ (strong_of_equiv K (L.iso A v).symm ((C.W.asSystem _ (L.obj A)).inK v))
      (f.onVertex_strong _)) (strong_of_equiv K (L.iso B v) ((D.W.asSystem _ B).inK _))
  comm := by
    rintro ⟨s⟩ ⟨t⟩ h
    let s' : (cubeShape.{u} n).Vertex := ⟨s⟩
    let t' : (cubeShape.{u} n).Vertex := ⟨t⟩
    have h' : (L.vmap ⟨s⟩).down ⊆ (L.vmap ⟨t⟩).down := by
      rw [L.face, L.face]
      cases b
      · exact Set.image_mono h
      · exact Set.insert_subset_insert (Set.image_mono h)
    ext x
    obtain ⟨y, rfl⟩ := (L.iso A s').surjective x
    have src := (congrArg (L.iso A t').symm (L.edge A h y).symm).trans
      ((L.iso A t').symm_apply_apply _)
    have comm := DFunLike.congr_fun (f.comm (i := L.vmap s') (j := L.vmap t') h') y
    change (L.iso B t') (f.onVertex _ ((L.iso A t').symm _)) =
      (C.faces _ (L.obj B)).incl h (L.iso B s' (f.onVertex _ ((L.iso A s').symm (L.iso A s' y))))
    rw [(L.iso A s').symm_apply_apply]
    exact (congrArg (fun z => L.iso B t' (f.onVertex _ z)) src).trans
      ((congrArg (L.iso B t') comm).trans (L.edge B h _))

theorem Layer.restrictArrow_comm {b} (L : Layer D C b)
    (f : SystemArrow K _ (D.W.asSystem hμ A) (D.W.asSystem hν B)) (v x) :
    (L.restrictArrow f).onVertex v (L.iso A v x) = L.iso B v (f.onVertex (L.vmap v) x) := by
  simp only [restrictArrow, Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
    Language.Equiv.symm_apply_apply]

theorem Increment.label_injective (step : Increment C D p)
    (inj : ∀ {κ} {hκ : κ ∈ C.W.eligible} (X : C.W.Object κ hκ),
      Function.Injective (C.markData.lab X)) (A : D.W.Object μ hμ) :
    Function.Injective (D.markData.lab A) := by
  let l := Sum.map (C.markData.lab (step.lower.obj A)) (Sum.map
    (C.markData.lab (step.upper.obj A)) (p.arity _ (step.lower.obj A)))
  have hl : Function.Injective l := Sum.map_injective.mpr ⟨inj _,
    Sum.map_injective.mpr ⟨inj _, (p.arity _ (step.lower.obj A)).injective⟩⟩
  have e : D.markData.lab A = step.markLabel ∘ l ∘ step.markIdx A := by
    funext d
    obtain ⟨i, rfl⟩ := (step.markIdx A).symm.surjective d
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rcases i with i | i | i
    · exact (step.mark_lower A i).2
    · exact (step.mark_upper A i).2
    · exact (step.mark_axis A i).2
  exact e ▸ step.markLabel_injective.comp (hl.comp (step.markIdx A).injective)

/-- The three kinds of specified data suffice for permission. In particular we may
restrict a mark-preserving system arrow *before* knowing it is permitted. -/
theorem Increment.section8Arrows (step : Increment C D p) (m : C.IsMarked) :
    Section8Arrows D.W D.markData := by
  intro μ ν hμ hν A B f
  refine ⟨fun hf => ⟨f.onVertex_strong, step.permitted_preserves m A B f hf⟩, ?_⟩
  rintro ⟨_, σ, hσ⟩
  obtain ⟨ι, l, hl, obj⟩ := m.ddFixed.objectLabels m.arrows
  let e {κ} {hκ : κ ∈ C.W.eligible} (X : C.W.Object κ hκ) := (obj X).choose
  have he {κ} {hκ : κ ∈ C.W.eligible} (X : C.W.Object κ hκ) (i) :
      C.markData.lab X i = l (e X i) := (obj X).choose_spec i
  have inj {κ} {hκ : κ ∈ C.W.eligible} (X : C.W.Object κ hκ) :
      Function.Injective (C.markData.lab X) := fun i j h =>
    (e X).injective (hl ((he X i).symm.trans (h.trans (he X j))))
  have unique := step.label_injective @inj B
  let L := step.lower
  let U := step.upper
  let mA := step.axis A
  let mB := step.axis B
  let aX := L.restrictArrow f
  let aY := U.restrictArrow f
  let τ (X : C.W.Object μ (L.levels hμ)) (Y : C.W.Object ν (L.levels hν)) :=
    (e X).trans (e Y).symm
  have hlab (X : C.W.Object μ (L.levels hμ)) (Y : C.W.Object ν (L.levels hν)) (i) :
      C.markData.lab Y (τ X Y i) = C.markData.lab X i := by
    rw [he Y, he X]
    simp [τ]
  have image (d : D.markData.idx A) (d' : D.markData.idx B)
      (h : D.markData.lab A d = D.markData.lab B d') :
      f.mapOcc (D.markData.dat A d) = D.markData.dat B d' := by
    rw [← unique ((hσ d).1.trans h)]
    exact (hσ d).2
  have px : C.markData.Preserves aX := by
    refine ⟨τ (L.obj A) (L.obj B), fun i => ⟨hlab _ _ _, L.pullOcc_injective B ?_⟩⟩
    let j := τ (L.obj A) (L.obj B) i
    rw [← L.mapOcc_pullOcc f aX (L.restrictArrow_comm f), ← (step.mark_lower A i).1,
      ← (step.mark_lower B j).1]
    apply image
    rw [(step.mark_lower A i).2, (step.mark_lower B j).2, hlab]
  have py : C.markData.Preserves aY := by
    refine ⟨τ (U.obj A) (U.obj B), fun i => ⟨hlab _ _ _, U.pullOcc_injective B ?_⟩⟩
    let j := τ (U.obj A) (U.obj B) i
    rw [← U.mapOcc_pullOcc f aY (U.restrictArrow_comm f), ← (step.mark_upper A i).1,
      ← (step.mark_upper B j).1]
    apply image
    rw [(step.mark_upper A i).2, (step.mark_upper B j).2, hlab]
  let ρ := (p.arity _ (L.obj A)).trans (p.arity _ (L.obj B)).symm
  have marks (i) : aY.mapOcc (mA.mark i) = mB.mark (ρ i) := by
    apply U.pullOcc_injective B
    rw [← U.mapOcc_pullOcc f aY (U.restrictArrow_comm f), ← (step.mark_axis A i).1,
      ← (step.mark_axis B (ρ i)).1]
    apply image
    rw [(step.mark_axis A i).2, (step.mark_axis B (ρ i)).2]
    simp [ρ, L]
  apply (step.arrows A B f).2
  refine ⟨⟨aX, aY, (m.arrows _ _ _).2 ⟨aX.onVertex_strong, px⟩,
    (m.arrows _ _ _).2 ⟨aY.onVertex_strong, py⟩, ?_, ρ, marks⟩,
    rfl, L.restrictArrow_comm f, U.restrictArrow_comm f⟩
  apply SystemArrow.ext
  intro v
  ext x
  obtain ⟨y, rfl⟩ := (L.iso A v).surjective x
  change aY.onVertex v (mA.incl.onVertex v (L.iso A v y)) =
    mB.incl.onVertex v (aX.onVertex v (L.iso A v y))
  have h : (L.vmap v).down ⊆ (U.vmap v).down := by
    rw [show v = ⟨v.down⟩ from rfl, L.face, U.face]
    exact Set.subset_insert ..
  have sq := DFunLike.congr_fun (f.comm (i := L.vmap v) (j := U.vmap v) h) y
  exact (congrArg (aY.onVertex v) (mA.vertical v.down y).symm).trans
    ((U.restrictArrow_comm f v _).trans ((congrArg (U.iso B v) sq).trans
      ((mB.vertical v.down _).trans (congrArg (mB.incl.onVertex v)
        (L.restrictArrow_comm f v y).symm))))

/-- Equip the same cube scheme with the indicated order template. -/
def withTemplate (D : CubeScheme K n) (F : TermTemplate K (cubeShape n)) : CubeScheme K n where
  W := D.W.withTemplate F
  edge_refl := D.edge_refl
  edge_trans := D.edge_trans
  markData := D.markData.withTemplate F

/-- Transport a layer map to the cube scheme using the specified presentation template. -/
def Layer.withTemplate {b} (L : Layer D C b) (F : TermTemplate K _) :
    Layer (D.withTemplate F) C b where
  vmap := L.vmap
  levels := L.levels
  obj := L.obj
  iso := L.iso
  arr := L.arr
  arr_permitted := L.arr_permitted
  arr_comm := L.arr_comm
  face := L.face
  edge := L.edge

/-- Rebuild the increment with the indicated template for the larger scheme. -/
def Increment.withTemplate (step : Increment C D p) (F : TermTemplate K _) :
    Increment C (D.withTemplate F) p where
  levels := step.levels
  lower := step.lower.withTemplate F
  upper := step.upper.withTemplate F
  lower_comparison := by
    intro μ ν hμ hν X Y α xs ys hx hy
    exact step.lower_comparison X Y xs ys hx hy
  axis := fun A => let m := step.axis A
    ⟨m.incl, m.permitted, m.vertical, m.mark, m.realizes, m.dominated⟩
  covers := step.covers
  arrows := step.arrows
  markLabel := step.markLabel
  markLabel_injective := step.markLabel_injective
  markIdx := step.markIdx
  mark_lower := step.mark_lower
  mark_upper := step.mark_upper
  mark_axis := step.mark_axis

/-- Once the cube geometry is constructed, its positional arrow law and mark layout
give the next marked scheme without any extra assumption on its distinguished terms. -/
theorem Increment.exists_marked (step : Increment C D p) (m : C.IsMarked)
    (pkg : IsWorkingPackage D.W) (iso : ComponentwiseIso D.W) :
    ∃ E : CubeScheme K (n + 1), E.IsMarked ∧ Nonempty (Increment C E p) := by
  have arr : Section8Arrows D.W D.markData := step.section8Arrows m
  obtain ⟨ι, l, hl, labels⟩ := m.ddFixed.objectLabels m.arrows
  have inj {κ} {hκ : κ ∈ C.W.eligible} (X : C.W.Object κ hκ) : Function.Injective (C.markData.lab
    X) := by
    obtain ⟨e, he⟩ := labels X
    exact fun i j h => e.injective (hl ((he i).symm.trans (h.trans (he j))))
  obtain ⟨J, lo, ne, pkg', fixed⟩ := D.markData.exists_fixedPrefix pkg
    (fun X Y f hf => ((arr X Y f).mp hf).2) (fun X => step.label_injective @inj X)
  let F := D.W.template.withFixedSupport J
  refine ⟨D.withTemplate F, ⟨pkg', ?_, fun μ hμ => m.working μ (step.levels.1 hμ),
    fun X Y f => arr X Y f, fun X Y f => iso X Y f, ⟨Set.Subset.rfl, step.levels.2⟩,
    fixed⟩, ⟨step.withTemplate F⟩⟩
  intro μ hμ
  obtain ⟨fs, N, _⟩ := fixed
  let I := μ.ord.ToType
  have hI : #I = μ := Cardinal.mk_ord_toType μ
  have : Nonempty I := Cardinal.mk_ne_zero_iff.mp
    (hI.trans_ne (aleph0_pos.trans_le (D.W.eligible_infinite μ hμ)).ne')
  exact ⟨N.pres hμ I hI⟩

end AEC.CubeScheme
