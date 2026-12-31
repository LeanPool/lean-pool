/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: tied freeness of a lift depends only on the type it lifts
- excerpt: aec.tex 3010 "Choose a much larger eligible λ > ν and lift the type to a level-λ base by
  a presentation arrow."
- note: piece of `infra_79s_lift`: the lift is tied free over the type `p`, read as the restriction
  of the realization.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A list bounded below the level of the source of an arrow is bounded below the level of its
target (if the shape has a vertex, the vertex embeddings compare the levels; otherwise there are
no occurrences and the list is empty). -/
theorem infra_79s_lt_of_arrow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    {α : Type u} (xs : α → Occurrence K S (W.asSystem hμ X)) (hα : #α < μ) : #α < ν := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have a := W.vertex_card hμ X v
    have b := W.vertex_card hν Y v
    have : μ ≤ ν := by
      rw [← a, ← b]
      exact Cardinal.mk_le_of_injective (f.onVertex v).injective
    exact hα.trans_le this
  · have hα0 : IsEmpty α := ⟨fun a => hv ⟨(xs a).1⟩⟩
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite ν hν)

/-- The level of a tuple's host is at least the level of its base, as seen by bounded lists. -/
theorem infra_79s_lt_host {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (t : TupleOver K S W hμ A) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem t.hν t.host)) (hα : #α < μ) : #α < t.ν := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have a := W.vertex_card hμ A v
    have b := W.vertex_card t.hν t.host v
    have h : Model.card ((W.asSystem hμ A).obj v) ≤ Model.card ((W.asSystem t.hν t.host).obj v) :=
      Cardinal.mk_le_of_injective (t.incl.onVertex v).injective
    have h' := h.trans_eq b
    rw [a] at h'
    have : μ ≤ t.ν := h'
    exact hα.trans_le this
  · have hα0 : IsEmpty α := ⟨fun a => hv ⟨(xs a).1⟩⟩
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite _ t.hν)

/-- Reindexing a diagram equality along an equivalence (any working scheme). -/
theorem infra_79s_dEq_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α β : Type u}
    {xs : α → Occurrence K S (W.asSystem hμ X)}
    {ys : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (π : β ≃ α)
    {xs' : β → Occurrence K S (W.asSystem hμ X)}
    {ys' : β → Occurrence K S (W.asSystem hν Y)}
    (hx : ∀ b, xs' b = xs (π b)) (hy : ∀ b, ys' b = ys (π b)) :
    W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  have h2 := (W.diagram_reindex X Y π.symm xs ys).mp h
  have e1 : xs' = fun b => xs (π.symm.symm b) := funext fun b => by simpa using hx b
  have e2 : ys' = fun b => ys (π.symm.symm b) := funext fun b => by simpa using hy b
  rw [e1, e2]; exact h2

/-- A Galois identification identifies the bounded diagrams over every parameter list
(any working scheme; the single-model form is `infra_78_diagramEq_of_sameGalois`). -/
theorem infra_79s_diagramEq_of_sameGalois {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {A : W.Object ν hν}
    {t1 t2 : TupleOver K S W hν A} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2)
    {β : Type u} (Z : β → Occurrence K S (W.asSystem hν A))
    (h1 : #(ι ⊕ β) < t1.ν) (h2 : #(ι ⊕ β) < t2.ν) :
    W.DiagramEq (X := t1.host) (Y := t2.host)
      (alignJoint e1 (typeJoint (p := t1) Z))
      (alignJoint e2 (typeJoint (p := t2) Z)) := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  have d1 := W.diagram_preserved t1.host top f1 hf1
    (alignJoint e1 (typeJoint (p := t1) Z)) h1
    (infra_79s_lt_of_arrow f1 (alignJoint e1 (typeJoint (p := t1) Z)) h1)
  have d2 := W.diagram_preserved t2.host top f2 hf2
    (alignJoint e2 (typeJoint (p := t2) Z)) h2
    (infra_79s_lt_of_arrow f2 (alignJoint e2 (typeJoint (p := t2) Z)) h2)
  have heq : ∀ s, (⟨(alignJoint e1 (typeJoint (p := t1) Z) s).1,
        f1.onVertex _ (alignJoint e1 (typeJoint (p := t1) Z) s).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
      ⟨(alignJoint e2 (typeJoint (p := t2) Z) s).1,
        f2.onVertex _ (alignJoint e2 (typeJoint (p := t2) Z) s).2⟩ := by
    intro s
    cases s with
    | inl i => exact hval i
    | inr b =>
      have hc := DFunLike.congr_fun (hcomm (Z b).1) (Z b).2
      simp only [Language.Embedding.comp_apply] at hc
      change (⟨(Z b).1, f1.onVertex (Z b).1 (t1.incl.onVertex (Z b).1 (Z b).2)⟩ :
          Occurrence K S (W.asSystem hρ top)) =
        ⟨(Z b).1, f2.onVertex (Z b).1 (t2.incl.onVertex (Z b).1 (Z b).2)⟩
      rw [hc]
  have d2' : W.DiagramEq (X := t2.host) (Y := top) (alignJoint e2 (typeJoint (p := t2) Z))
      (fun s => ⟨(alignJoint e1 (typeJoint (p := t1) Z) s).1,
        f1.onVertex _ (alignJoint e1 (typeJoint (p := t1) Z) s).2⟩) := by
    have : (fun s => (⟨(alignJoint e1 (typeJoint (p := t1) Z) s).1,
        f1.onVertex _ (alignJoint e1 (typeJoint (p := t1) Z) s).2⟩ :
        Occurrence K S (W.asSystem hρ top))) = fun s => ⟨(alignJoint e2 (typeJoint (p :=
          t2) Z) s).1,
        f2.onVertex _ (alignJoint e2 (typeJoint (p := t2) Z) s).2⟩ := funext heq
    rw [this]; exact d2
  exact W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2')

/-- Approximation sequences transfer along equal small-test diagrams (any working scheme; the
single-model form is `infra78SeqDiagramTransfer`). -/
noncomputable def infra79sSeqDiagramTransfer {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {X : W.Object ν hν}
    {t1 t2 : TupleOver K S W hν X} (e : t1.idx ≃ t2.idx)
    (seq : ApproximationSequence t1)
    (hD : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν X)),
      #β ≤ seq.τ →
      W.DiagramEq (X := t1.host) (Y := t2.host)
        (typeJoint (p := t1) Z) (fun s => typeJoint (p := t2) Z (Sum.map e id s))) :
    ApproximationSequence t2 where
  τ := seq.τ
  κIndex := seq.κIndex
  family := fun i k => seq.family i (e.symm k)
  concat_bounded := by
    have : #(seq.κIndex × t2.idx) = #(seq.κIndex × t1.idx) :=
      Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl _) e.symm)
    rw [this]; exact seq.concat_bounded
  few_exceptions := fun {β} Z hZ => by
    refine le_trans ?_ (seq.few_exceptions Z hZ)
    refine Cardinal.mk_le_of_injective (f := fun j => ⟨j.val, fun hgood => j.property ?_⟩)
      (by
        intro j₁ j₂ hj
        apply Subtype.ext
        have := congrArg Subtype.val hj
        exact this)
    have d1 := W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (hD Z hZ)) hgood
    refine infra_79s_dEq_transport d1 (Equiv.sumCongr e.symm (Equiv.refl β)) ?_ ?_
    · rintro (k | x)
      · change t2.val k = t2.val (e (e.symm k))
        rw [Equiv.apply_symm_apply]
      · rfl
    · rintro (k | x) <;> rfl

/-- Mixed tied freeness depends only on the small-test diagrams of the lower type (any working
scheme; the single-model form is `infra_78_tiedFreeMixed_left_congr`). -/
theorem infra_79s_tiedFreeMixed_left_congr {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {q q' : TupleOver K S W hν A}
    {qB : TupleOver K S W hμ B} (eB : q.idx ≃ qB.idx) (e : q'.idx ≃ q.idx)
    (H : General.IsTiedFreeMixed f q qB eB)
    (hD : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν A)),
      #β < ν →
      W.DiagramEq (X := q'.host) (Y := q.host)
        (typeJoint (p := q') Z) (fun s => typeJoint (p := q) Z (Sum.map e id s))) :
    General.IsTiedFreeMixed f q' qB (e.trans eB) := by
  classical
  intro seq ι Z Z0 hlen hιτ hιν hmove
  let seqS : ApproximationSequence q' :=
    { τ := #ι
      κIndex := seq.κIndex
      family := seq.family
      concat_bounded := seq.concat_bounded
      few_exceptions := fun {β} W hW => seq.few_exceptions W (hW.trans hιτ) }
  let seqT : ApproximationSequence q :=
    infra79sSeqDiagramTransfer e seqS (fun Z hZ => hD Z (hZ.trans_lt hιν))
  have hlenT : seqT.τ + ℵ₀ < #seqT.κIndex := (add_le_add hιτ le_rfl).trans_lt hlen
  have hmoveT : General.infra78IsMoveMixed f seqT Z Z0 := by
    intro i
    refine infra_79s_dEq_transport (hmove i) (Equiv.sumCongr e.symm (Equiv.refl ι)) ?_ ?_
    · rintro (k | x) <;> rfl
    · rintro (k | x) <;> rfl
  have d := H seqT Z Z0 hlenT le_rfl hιν hmoveT
  have d' := infra_79s_dEq_transport d (Equiv.sumCongr e (Equiv.refl ι))
    (xs' := fun s => typeJoint (p := q) Z0 (Sum.map e id s))
    (ys' := General.infra612Anchored (e.trans eB) qB.incl qB.val Z)
    (fun _ => rfl) (by rintro (k | x) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ (hD Z0 hιν) d'

/-- Tied freeness over `A` is a property of the type over `A`: a lift tied free over `q` is tied
  free over its own restriction to `A`. -/
theorem infra_79s_tied_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hl B) (e : q.idx ≃ qB.idx),
        qB.ν = l → #q.idx < ν →
        SameGaloisType q (qB.restrict f hf) e (Equiv.refl _) →
        General.IsTiedFreeMixed f q qB e →
        General.IsTiedFreeMixed f (qB.restrict f hf) qB (Equiv.refl _) := by
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro ν l hνT hlT hν hl hνl A B f hf q qB e hqB hlen hgal htied
  have hlen' : #(qB.restrict f hf).idx < ν := (Cardinal.mk_congr e).symm.trans_lt hlen
  have H := infra_79s_tiedFreeMixed_left_congr f e e.symm htied (q' := qB.restrict f hf)
    (fun {β} Z hβ => by
      have hs : #(qB.idx ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hlen' hβ
      have D := infra_79s_diagramEq_of_sameGalois hgal Z
        (infra_79s_lt_host q (alignJoint e (typeJoint (p := q) Z)) hs)
        (infra_79s_lt_host (qB.restrict f hf) (alignJoint (Equiv.refl _)
          (typeJoint (p := qB.restrict f hf) Z)) hs)
      have D' := W.diagram_symm _ _ _ _ D
      refine infra_79s_dEq_transport D' (Equiv.sumCongr (Equiv.refl _) (Equiv.refl β)) ?_ ?_
      · rintro (k | x) <;> rfl
      · rintro (k | x)
        · change q.val (e.symm k) = q.val (e.symm k); rfl
        · rfl)
  have h1 : e.symm.trans e = Equiv.refl qB.idx := Equiv.symm_trans_self e
  have key : ∀ e' : qB.idx ≃ qB.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed f (qB.restrict f hf) qB e' →
      General.IsTiedFreeMixed f (qB.restrict f hf) qB (Equiv.refl _) := by
    rintro e' rfl h; exact h
  exact key _ h1 H

end
end AEC
