/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.IteratedIncrement
public import LeanPool.AbstractElementaryCategoricity.Section9.FaceRestrict

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:205
- step: For s ⊆ {1,..., n}, retaining the axes in s in their induced order gives a projection
  $ P_{s}: C_{n} \longrightarrow C_{|s|}. $ Every such projection takes objects and arrows to
  objects and arrows, including mixed arrows, ...
- excerpt: Composing elementary axis deletions proves the assertion for every $ P_{s}. $
- note: an elementary axis deletion `AxisDeletion C C' i` forgets the axis `i` of an
  `(n+1)`-cube: a scheme projection whose vertex `s` is the face `succAbove i '' s`, compatible
  with the face inclusions, with the diagram comparison of Proposition 9.1, lifting the
  prescription, and carrying the marks with their kinds (`MarkKinds`). `Retains C C' u` is the
  object part of a retained-axis projection `P_s`, `s = u '' univ`. A deletion gives one for
  `succAbove i` (`AxisDeletion.retains`), these compose (`Retains.comp`), and forgetting the newest
  axis is the lower layer of the increment (`AxisDeletion.ofLayer`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

namespace FaceFamily

variable {m n : ℕ}

/-- Read a face family along a monotone map of vertices. -/
def reindex (F : FaceFamily K n) (a : Set (Fin m) → Set (Fin n)) (ha : Monotone a) :
    FaceFamily K m where
  obj t := F.obj (a t)
  inK _ := F.inK _
  incl h := F.incl (ha h)
  incl_strong _ := F.incl_strong _
  incl_refl _ := F.incl_refl _
  incl_trans _ _ := F.incl_trans _ _

/-- An inclusion along an equality of vertices does not move an occurrence. -/
theorem sigma_incl_of_eq (F : FaceFamily K n) {s t : Set (Fin n)} (h : s = t)
    (x : (F.obj s).carrier) :
    (⟨t, F.incl h.subset x⟩ : Σ r : Set (Fin n), (F.obj r).carrier) = ⟨s, x⟩ := by
  subst h
  rw [F.incl_refl]
  rfl

theorem incl_eq_bijective (F : FaceFamily K n) {s t : Set (Fin n)} (h : s = t) :
    Function.Bijective (F.incl h.subset) := by
  subst h
  rw [F.incl_refl]
  exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

namespace FaceIso

/-- Composition of face isomorphisms. -/
def trans {F G H : FaceFamily K n} (e : F.FaceIso G) (e' : G.FaceIso H) : F.FaceIso H where
  on s := (e'.on s).comp (e.on s)
  strong s := K.strong_trans _ _ (e.strong s) (e'.strong s)
  bij s := (e'.bij s).comp (e.bij s)
  comm h := by
    rw [Language.Embedding.comp_assoc, e.comm h, ← Language.Embedding.comp_assoc, e'.comm h,
      Language.Embedding.comp_assoc]

/-- A face isomorphism restricts to the retained axes. -/
def restrict {F G : FaceFamily K n} (e : F.FaceIso G) (u : Fin m ↪o Fin n) :
    (F.restrict u).FaceIso (G.restrict u) where
  on t := e.on (u '' t)
  strong _ := e.strong _
  bij _ := e.bij _
  comm _ := e.comm _

end FaceIso

/-- Reading a face family along equal vertex maps gives isomorphic families, through the face
inclusions. -/
def reindexCongr (F : FaceFamily K n) {a b : Set (Fin m) → Set (Fin n)} (ha : Monotone a)
    (hb : Monotone b) (h : ∀ t, a t = b t) : (F.reindex a ha).FaceIso (F.reindex b hb) where
  on t := F.incl (h t).subset
  strong _ := F.incl_strong _
  bij t := F.incl_eq_bijective (h t)
  comm {s t} hst := by
    change (F.incl (h t).subset).comp (F.incl (ha hst)) =
      (F.incl (hb hst)).comp (F.incl (h s).subset)
    rw [← F.incl_trans, ← F.incl_trans]

end FaceFamily

namespace CubeScheme

variable {n : ℕ}

/-- An occurrence of a cube object, read in subset coordinates. -/
def occOf {C : CubeScheme K n} {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {X : C.W.Object μ hμ}
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ X)) :
    Σ s : Set (Fin n), ((C.faces hμ X).obj s).carrier :=
  ⟨o.1.down, o.2⟩

theorem occOf_injective {C : CubeScheme K n} {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    {X : C.W.Object μ hμ} : Function.Injective (occOf (C := C) (X := X)) := by
  rintro ⟨⟨s⟩, x⟩ ⟨⟨t⟩, y⟩ h
  have h' : (⟨s, x⟩ : Σ s : Set (Fin n), ((C.faces hμ X).obj s).carrier) = ⟨t, y⟩ := h
  cases h'
  rfl

/-- A reading of the marks of a cube scheme as kinds. -/
abbrev MarkKinds (C : CubeScheme K n) (κ : Type u) : Type (u + 1) :=
  ∀ {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} (X : C.W.Object μ hμ), C.markData.idx X → κ

/-- Kinds read off from labels: equal labels give equal kinds, also between levels. -/
def MarkKinds.LabelDetermined {C : CubeScheme K n} {κ : Type u} (kd : MarkKinds C κ) : Prop :=
  ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
    (X : C.W.Object μ hμ) (Y : C.W.Object ν hν) (i : C.markData.idx X) (j : C.markData.idx Y),
    C.markData.lab X i = C.markData.lab Y j → kd X i = kd Y j

namespace Increment

variable {C : CubeScheme K n} {D : CubeScheme K (n + 1)} {p : StationaryPrescription K _ C.W}

/-- The label of a successor mark, read through its three kinds. -/
theorem lab_eq (step : Increment C D p) {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ)
    (d : D.markData.idx A) :
    D.markData.lab A d = step.markLabel (Sum.map (C.markData.lab (step.lower.obj A))
      (Sum.map (C.markData.lab (step.upper.obj A)) (p.arity _ (step.lower.obj A)))
        (step.markIdx A d)) := by
  obtain ⟨i, rfl⟩ := (step.markIdx A).symm.surjective d
  simp only [Equiv.apply_symm_apply]
  rcases i with i | i | i
  · exact (step.mark_lower A i).2
  · exact (step.mark_upper A i).2
  · exact (step.mark_axis A i).2

theorem last_mem_upper (step : Increment C D p) (v : (cubeShape.{u} n).Vertex) :
    Fin.last n ∈ (step.upper.vmap v).down := by
  rw [show v = ⟨v.down⟩ from rfl, step.upper.face]
  exact Set.mem_insert _ _

end Increment

variable {C : CubeScheme K n} {D : CubeScheme K (n + 1)} {p : StationaryPrescription K _ C.W}
  {L : Type u}

/-- The kinds of the successor marks: a layer mark keeps its kind, and a component of the axis
mark has the kind of its position. -/
def kindSucc (step : Increment C D p) (kd : MarkKinds C (L ⊕ ULift.{u} ℕ)) :
    MarkKinds D (L ⊕ ULift.{u} ℕ) := fun A d =>
  Sum.elim (kd (step.lower.obj A))
    (Sum.elim (kd (step.upper.obj A)) (fun j => Sum.inr ⟨(p.arity _ (step.lower.obj A) j).val⟩))
    (step.markIdx A d)

section kindSucc

variable (step : Increment C D p) (kd : MarkKinds C (L ⊕ ULift.{u} ℕ))
  {μ : Cardinal.{u}} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ)

theorem kindSucc_lower (i) :
    kindSucc step kd A ((step.markIdx A).symm (.inl i)) = kd (step.lower.obj A) i := by
  simp [kindSucc]

theorem kindSucc_upper (i) :
    kindSucc step kd A ((step.markIdx A).symm (.inr (.inl i))) = kd (step.upper.obj A) i := by
  simp [kindSucc]

theorem kindSucc_axis (j) :
    kindSucc step kd A ((step.markIdx A).symm (.inr (.inr j))) =
      Sum.inr ⟨(p.arity _ (step.lower.obj A) j).val⟩ := by
  simp [kindSucc]

end kindSucc

/-- Successor kinds are read off from labels when the old ones are. -/
theorem kindSucc_labelDetermined (step : Increment C D p) {kd : MarkKinds C (L ⊕ ULift.{u} ℕ)}
    (h : kd.LabelDetermined) : MarkKinds.LabelDetermined (kindSucc step kd) := by
  intro μ ν hμ hν A B d d' hl
  rw [step.lab_eq A d, step.lab_eq B d'] at hl
  have hl := step.markLabel_injective hl
  obtain ⟨a, rfl⟩ := (step.markIdx A).symm.surjective d
  obtain ⟨b, rfl⟩ := (step.markIdx B).symm.surjective d'
  simp only [Equiv.apply_symm_apply] at hl
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hl <;>
    beta_reduce
  · rw [kindSucc_lower, kindSucc_lower]
    exact h _ _ a b hl
  · rw [kindSucc_upper, kindSucc_upper]
    exact h _ _ a b hl
  · rw [kindSucc_axis, kindSucc_axis, hl]

/-- **An elementary axis deletion** (Theorem 9.3): forgetting the axis `i` of an `(n+1)`-cube.
It is a scheme projection whose vertex `s` is the face `succAbove i '' s` of the source,
compatibly with the face inclusions. It satisfies the diagram comparison of Proposition 9.1,
carries the prescription `p` to `p'`, and carries the marks with their kinds: every mark of the
projection is the image of a mark of the same kind, and every mark in the retained face is one. -/
structure AxisDeletion (C : CubeScheme K (n + 1)) (C' : CubeScheme K n) (i : Fin (n + 1))
    (p : StationaryPrescription K _ C.W) (p' : StationaryPrescription K _ C'.W) {κ : Type u}
    (kd : MarkKinds C κ) (kd' : MarkKinds C' κ) extends SchemeProjection C.W C'.W where
  face : ∀ s : Set (Fin n), (vmap ⟨s⟩).down = Fin.succAbove i '' s
  edge : ∀ {μ} {hμ : μ ∈ C.W.eligible} (A : C.W.Object μ hμ) {s t : Set (Fin n)} (h : s ⊆ t) (x),
    iso A ⟨t⟩ ((C.faces hμ A).incl (show (vmap ⟨s⟩).down ⊆ (vmap ⟨t⟩).down by
      rw [face, face]; exact Set.image_mono h) x) =
      (C'.faces (levels hμ) (obj A)).incl h (iso A ⟨s⟩ x)
  comparison : toSchemeProjection.Comparison
  lifts : toSchemeProjection.LiftsPrescription p p'
  images : ∀ {μ} {hμ : μ ∈ C.W.eligible} (A : C.W.Object μ hμ) (j : C'.markData.idx (obj A)),
    ∃ d : C.markData.idx A, kd A d = kd' (obj A) j ∧
      C.markData.dat A d = ⟨vmap (C'.markData.dat (obj A) j).1,
        (iso A _).symm (C'.markData.dat (obj A) j).2⟩
  retained : ∀ {μ} {hμ : μ ∈ C.W.eligible} (A : C.W.Object μ hμ) (d : C.markData.idx A),
    (C.markData.dat A d).1.down ⊆ Set.range (Fin.succAbove i) →
      ∃ j : C'.markData.idx (obj A), kd' (obj A) j = kd A d ∧
        vmap (C'.markData.dat (obj A) j).1 = (C.markData.dat A d).1

/-- **Retained axes, object part** (Theorem 9.3, `P_s` for `s = u '' univ`). Every object of `C`
has an object of `C'` at the same level whose faces are the retained faces, and whose marks are
the marks located in the retained face, with the vertex read through `u` and the same kind. -/
def Retains {m : ℕ} (C : CubeScheme K n) (C' : CubeScheme K m) (u : Fin m ↪o Fin n)
    {κ : Type u} (kd : MarkKinds C κ) (kd' : MarkKinds C' κ) : Prop :=
  ∀ {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} (X : C.W.Object μ hμ),
    ∃ (hμ' : μ ∈ C'.W.eligible) (Y : C'.W.Object μ hμ')
      (ι : (C'.faces hμ' Y).FaceIso ((C.faces hμ X).restrict u)),
      (∀ i, ∃ j, kd X j = kd' Y i ∧
        occOf (C.markData.dat X j) =
          ⟨u '' (occOf (C'.markData.dat Y i)).1, ι.on _ (occOf (C'.markData.dat Y i)).2⟩) ∧
      (∀ j, (occOf (C.markData.dat X j)).1 ⊆ u '' Set.univ →
        ∃ i, kd' Y i = kd X j ∧
          u '' (occOf (C'.markData.dat Y i)).1 = (occOf (C.markData.dat X j)).1)

namespace Retains

/-- **Composing retained-axis projections.** -/
theorem comp {l m : ℕ} {C₂ : CubeScheme K n} {C₁ : CubeScheme K m} {C₀ : CubeScheme K l}
    {u : Fin m ↪o Fin n} {v : Fin l ↪o Fin m} {κ : Type u} {kd₂ : MarkKinds C₂ κ}
    {kd₁ : MarkKinds C₁ κ} {kd₀ : MarkKinds C₀ κ}
    (h₂ : Retains C₂ C₁ u kd₂ kd₁) (h₁ : Retains C₁ C₀ v kd₁ kd₀) :
    Retains C₂ C₀ (v.trans u) kd₂ kd₀ := by
  intro μ hμ X
  obtain ⟨hμ₁, Y₁, ι₁, im₁, ret₁⟩ := h₂ X
  obtain ⟨hμ₀, Y₀, ι₀, im₀, ret₀⟩ := h₁ Y₁
  have hvu : ∀ t : Set (Fin l), u '' (v '' t) = (v.trans u) '' t := fun t => by
    rw [Set.image_image]
    rfl
  let F := C₂.faces hμ X
  let ι : (C₀.faces hμ₀ Y₀).FaceIso (F.restrict (v.trans u)) :=
    ι₀.trans ((ι₁.restrict v).trans (F.reindexCongr (a := fun t => u '' (v '' t))
      (b := fun t => (v.trans u) '' t) (fun _ _ h => Set.image_mono (Set.image_mono h))
      (fun _ _ h => Set.image_mono h) hvu))
  refine ⟨hμ₀, Y₀, ι, fun i₀ => ?_, fun j₂ hj₂ => ?_⟩
  · obtain ⟨j₁, hk₁, ho₁⟩ := im₀ i₀
    obtain ⟨j₂, hk₂, ho₂⟩ := im₁ j₁
    refine ⟨j₂, hk₂.trans hk₁, ?_⟩
    rw [ho₂, ho₁]
    exact (F.sigma_incl_of_eq (hvu _) _).symm
  · have hsub : (v.trans u) '' Set.univ ⊆ u '' Set.univ := by
      rw [← hvu]
      exact Set.image_mono (Set.subset_univ _)
    obtain ⟨j₁, hk₁, hs₁⟩ := ret₁ j₂ (hj₂.trans hsub)
    have hj₁ : (occOf (C₁.markData.dat Y₁ j₁)).1 ⊆ v '' Set.univ := by
      rw [← Set.image_subset_image_iff u.injective, hs₁, hvu]
      exact hj₂
    obtain ⟨i₀, hk₀, hs₀⟩ := ret₀ j₁ hj₁
    exact ⟨i₀, hk₀.trans hk₁, by rw [← hvu, hs₀, hs₁]⟩

/-- An order embedding of `Fin n` into itself is the identity. -/
theorem _root_.Fin.orderEmbedding_self_apply {n : ℕ} (u : Fin n ↪o Fin n) (x : Fin n) :
    u x = x := by
  have h := Finset.card_fin n
  have hu := Finset.orderEmbOfFin_unique' h (f := u) fun _ => Finset.mem_univ _
  have hr := Finset.orderEmbOfFin_unique' h (f := (OrderIso.refl (Fin n)).toOrderEmbedding)
    fun _ => Finset.mem_univ _
  exact DFunLike.congr_fun (hu.trans hr.symm) x

/-- **Retaining every axis.** -/
theorem self {C : CubeScheme K n} {κ : Type u} (kd : MarkKinds C κ) (u : Fin n ↪o Fin n) :
    Retains C C u kd kd := by
  intro μ hμ X
  have hu : ∀ t : Set (Fin n), t = u '' t := fun t => by
    ext x
    simp [Fin.orderEmbedding_self_apply]
  let F := C.faces hμ X
  refine ⟨hμ, X, F.reindexCongr (a := fun t => t) (b := fun t => u '' t) (fun _ _ h => h)
    (fun _ _ h => Set.image_mono h) hu, fun i => ⟨i, rfl, ?_⟩, fun j _ => ⟨j, rfl, (hu _).symm⟩⟩
  exact (F.sigma_incl_of_eq (hu _) _).symm

end Retains

namespace AxisDeletion

variable {C : CubeScheme K (n + 1)} {C' : CubeScheme K n} {i : Fin (n + 1)}
  {p : StationaryPrescription K _ C.W} {p' : StationaryPrescription K _ C'.W} {κ : Type u}
  {kd : MarkKinds C κ} {kd' : MarkKinds C' κ}

theorem vmap_mono (P : AxisDeletion C C' i p p' kd kd') :
    Monotone fun t : Set (Fin n) => (P.vmap ⟨t⟩).down := by
  intro s t h
  simp only [P.face]
  exact Set.image_mono h

/-- The faces of the projected object are the corresponding faces of the object. -/
def faceIso (P : AxisDeletion C C' i p p' kd kd') {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    (X : C.W.Object μ hμ) :
    (C'.faces (P.levels hμ) (P.obj X)).FaceIso
      ((C.faces hμ X).reindex (fun t => (P.vmap ⟨t⟩).down) P.vmap_mono) where
  on t := (P.iso X ⟨t⟩).symm.toEmbedding
  strong t := strong_of_equiv K (P.iso X ⟨t⟩).symm ((C'.faces (P.levels hμ) (P.obj X)).inK t)
  bij t := (P.iso X ⟨t⟩).symm.bijective
  comm {s t} h := by
    ext y
    have e := P.edge X h ((P.iso X _).symm y)
    change (P.iso X _).symm ((C'.faces (P.levels hμ) (P.obj X)).incl h y) =
      (C.faces hμ X).incl _ ((P.iso X _).symm y)
    apply (P.iso X _).injective
    erw [Language.Equiv.apply_symm_apply, e, Language.Equiv.apply_symm_apply]

/-- **An axis deletion retains the other axes.** -/
theorem retains (P : AxisDeletion C C' i p p' kd kd') :
    Retains C C' (Fin.succAboveOrderEmb i) kd kd' := by
  intro μ hμ X
  let F := C.faces hμ X
  let ι : (C'.faces (P.levels hμ) (P.obj X)).FaceIso (F.restrict (Fin.succAboveOrderEmb i)) :=
    (P.faceIso X).trans (F.reindexCongr (a := fun t => (P.vmap ⟨t⟩).down)
      (b := fun t => (Fin.succAboveOrderEmb i) '' t) P.vmap_mono
      (fun _ _ h => Set.image_mono h) P.face)
  refine ⟨P.levels hμ, P.obj X, ι, fun j => ?_, fun d hd => ?_⟩
  · have key : ∀ o : Occurrence K _ (C'.W.asSystem (P.levels hμ) (P.obj X)),
        occOf (C := C) (X := X) ⟨P.vmap o.1, (P.iso X o.1).symm o.2⟩ =
          ⟨(Fin.succAboveOrderEmb i) '' (occOf o).1, ι.on _ (occOf o).2⟩ := by
      intro o
      exact (F.sigma_incl_of_eq (P.face o.1.down) _).symm
    obtain ⟨d, hk, hd⟩ := P.images X j
    exact ⟨d, hk, by rw [hd]; exact key _⟩
  · rw [Set.image_univ] at hd
    obtain ⟨j, hk, hv⟩ := P.retained X d hd
    refine ⟨j, hk, ?_⟩
    change Fin.succAbove i '' _ = _
    rw [← P.face]
    exact congrArg ULift.down hv

variable {C₀ : CubeScheme K n} {C₁ : CubeScheme K (n + 1)} {p₀ : StationaryPrescription K _ C₀.W}
  {p₁ : StationaryPrescription K _ C₁.W}

/-- **Forgetting the newest axis** is the lower layer of the increment. -/
def ofLayer (step : Increment C₀ C₁ p₀)
    (lift : step.lower.toSchemeProjection.LiftsPrescription p₁ p₀)
    (kd : MarkKinds C₀ (L ⊕ ULift.{u} ℕ)) :
    AxisDeletion C₁ C₀ (Fin.last n) p₁ p₀ (kindSucc step kd) kd where
  toSchemeProjection := step.lower.toSchemeProjection
  face s := by
    rw [step.lower.face, Fin.succAbove_last]
    rfl
  edge := step.lower.edge
  comparison := step.lower_comparison
  lifts := lift
  images A j := ⟨(step.markIdx A).symm (.inl j), kindSucc_lower step kd A j,
    (step.mark_lower A j).1⟩
  retained A d hd := by
    have hlast : Fin.last n ∉ Set.range (Fin.succAbove (Fin.last n)) := by simp
    obtain ⟨a, rfl⟩ := (step.markIdx A).symm.surjective d
    rcases a with a | a | a
    · refine ⟨a, (kindSucc_lower step kd A a).symm, ?_⟩
      rw [(step.mark_lower A a).1]
      rfl
    · rw [(step.mark_upper A a).1] at hd
      exact (hlast (hd (step.last_mem_upper _))).elim
    · rw [(step.mark_axis A a).1] at hd
      exact (hlast (hd (step.last_mem_upper _))).elim

end AxisDeletion

end CubeScheme

end
end AEC
