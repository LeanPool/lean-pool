/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.BoundaryMarks
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section2.ChainLift
public import LeanPool.AbstractElementaryCategoricity.Section6.GeneralLemma6Part1Scheme

/-!
# The local return-tree construction for Lemma 9.5

The split uses completion only for the predecessor cube, followed by same-level amalgamation
(Section 9, text.md:126-136). Only the minus child's boundary is installed in the accumulator.
Boundary maps pass to covering unions at the same level. The final orbit bound applies once
the leaves and their separating split tests have been constructed. The generic reduction from
first divergence to pairwise leaf separation is proved below. The tree itself is built in
`ReturnTreeSkeleton.lean`, `ReturnTreeNode.lean` and `ReturnTreeBuild.lean`.
-/

@[expose] public section

namespace AEC.CubeScheme

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} (C : CubeScheme K n)

/-- The fixed-level assertion used as the lower-dimensional induction hypothesis in the
return tree. This is exactly the conclusion of Theorem 9.6 at one level. -/
def BoundaryCompletionAt {μ : Cardinal.{u}} (hμ : μ ∈ C.W.eligible) : Prop :=
  ∀ (X Y : C.W.Object μ hμ)
    (q : BoundaryMap K (C.faces hμ X) (C.faces hμ Y)), q.PreservesMarks C →
    ∃ (Z : C.W.Object μ hμ)
      (f : SystemArrow K _ (C.W.asSystem hμ X) (C.W.asSystem hμ Z))
      (g : SystemArrow K _ (C.W.asSystem hμ Y) (C.W.asSystem hμ Z)),
      C.W.permitted (X := X) (Y := Z) f ∧ C.W.permitted (X := Y) (Y := Z) g ∧
      ∀ s (hs : IsProper s) x, f.onVertex ⟨s⟩ x = g.onVertex ⟨s⟩ (q.onFace hs x)

/-- One return split. The two child maps have the same boundary image of every test matched
by `h`. No full map of the minus child into the accumulator is asserted. -/
theorem returnSplit (working : C.IsMarked) {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    (complete : C.BoundaryCompletionAt hμ) (amalgam : General.AmalgamationAt C.W hμ)
    (W W0 W1 A : C.W.Object μ hμ)
    (j0 : SystemArrow K _ (C.W.asSystem hμ W) (C.W.asSystem hμ W0))
    (j1 : SystemArrow K _ (C.W.asSystem hμ W) (C.W.asSystem hμ W1))
    (hj1 : C.W.permitted (X := W) (Y := W1) j1)
    (h : BoundaryMap K (C.faces hμ W0) (C.faces hμ W1))
    (hm : h.PreservesMarks C)
    (hover : ∀ s (hs : IsProper s) x, h.onFace hs (j0.onVertex ⟨s⟩ x) = j1.onVertex ⟨s⟩ x)
    (q : BoundaryMap K (C.faces hμ W) (C.faces hμ A)) (hq : q.PreservesMarks C) :
    ∃ (A1 : C.W.Object μ hμ)
      (a : SystemArrow K _ (C.W.asSystem hμ A) (C.W.asSystem hμ A1))
      (g1 : SystemArrow K _ (C.W.asSystem hμ W1) (C.W.asSystem hμ A1))
      (q0 : BoundaryMap K (C.faces hμ W0) (C.faces hμ A1)),
      C.W.permitted (X := A) (Y := A1) a ∧
      C.W.permitted (X := W1) (Y := A1) g1 ∧
      q0.PreservesMarks C ∧ (C.boundaryMap g1).PreservesMarks C ∧
      (∀ s (hs : IsProper s) x,
        q0.onFace hs (j0.onVertex ⟨s⟩ x) = a.onVertex ⟨s⟩ (q.onFace hs x)) ∧
      (∀ s (hs : IsProper s) x,
        g1.onVertex ⟨s⟩ (j1.onVertex ⟨s⟩ x) = a.onVertex ⟨s⟩ (q.onFace hs x)) ∧
      ∀ s (hs : IsProper s) x, q0.onFace hs x = g1.onVertex ⟨s⟩ (h.onFace hs x) := by
  obtain ⟨A0, f, a0, hf, ha0, hc⟩ := complete W A q hq
  obtain ⟨A1, b, g1, hb, hg1, ham⟩ := amalgam W A0 W1 f j1 hf hj1
  let a := a0.comp b
  have hp1 : (C.boundaryMap g1).PreservesMarks C :=
    C.boundaryMap_preservesMarks g1 ((working.arrows _ _ _).1 hg1).2
  have plus : ∀ s (hs : IsProper s) x,
      g1.onVertex ⟨s⟩ (j1.onVertex ⟨s⟩ x) = a.onVertex ⟨s⟩ (q.onFace hs x) := by
    intro s hs x
    exact (DFunLike.congr_fun (congrArg (fun z => z.onVertex ⟨s⟩) ham) x).symm.trans
      (congrArg (b.onVertex ⟨s⟩) (hc s hs x))
  refine ⟨A1, a, g1, h.comp (C.boundaryMap g1), C.W.comp _ _ ha0 hb, hg1,
    hm.comp hp1, hp1, ?_, plus, fun _ _ _ => rfl⟩
  intro s hs x
  exact (congrArg (g1.onVertex ⟨s⟩) (hover s hs x)).trans (plus s hs x)

/-- Compatible boundary maps pass to a covering chain union. The common-upper-bound
property is applied separately at each proper vertex, not to nonexistent full maps into `A`. -/
theorem boundaryMap_chain_lift (working : C.IsMarked)
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    {I : Type u} [LinearOrder I] [Nonempty I] (X : I → C.W.Object μ hμ)
    (le : ∀ i j : I, i ≤ j →
      SystemArrow K _ (C.W.asSystem hμ (X i)) (C.W.asSystem hμ (X j)))
    (hid : ∀ i, le i i le_rfl = SystemArrow.refl _)
    (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      (le i j hij).comp (le j k hjk) = le i k (hij.trans hjk))
    (U A : C.W.Object μ hμ)
    (incl : ∀ i, SystemArrow K _ (C.W.asSystem hμ (X i)) (C.W.asSystem hμ U))
    (hi : ∀ i, C.W.permitted (X := X i) (Y := U) (incl i))
    (hc : ∀ i j (hij : i ≤ j), (le i j hij).comp (incl j) = incl i)
    (hcov : ∀ v x, ∃ i y, (incl i).onVertex v y = x)
    (q : ∀ i, BoundaryMap K (C.faces hμ (X i)) (C.faces hμ A))
    (hm : ∀ i, (q i).PreservesMarks C)
    (hq : ∀ i j (hij : i ≤ j) s (hs : IsProper s) x,
      (q j).onFace hs ((le i j hij).onVertex ⟨s⟩ x) = (q i).onFace hs x) :
    ∃ Q : BoundaryMap K (C.faces hμ U) (C.faces hμ A), Q.PreservesMarks C ∧
      ∀ i s (hs : IsProper s) x, Q.onFace hs ((incl i).onVertex ⟨s⟩ x) = (q i).onFace hs x := by
  classical
  have face (s : Set (Fin n)) (hs : IsProper s) :=
    chain_lift K (fun i => (C.faces hμ (X i)).obj s)
      (fun {i j} hij => (le i j hij).onVertex ⟨s⟩)
      (fun i x => DFunLike.congr_fun (congrArg (fun f => f.onVertex ⟨s⟩) (hid i)) x)
      (fun {i j k} hij hjk =>
        (congrArg (fun f => f.onVertex ⟨s⟩) (hcomp i j k hij hjk)).symm)
      (fun i => (C.faces hμ (X i)).inK s) (fun hij => (le _ _ hij).onVertex_strong ⟨s⟩)
      ((C.faces hμ U).obj s) ((C.faces hμ U).inK s) (fun i => (incl i).onVertex ⟨s⟩)
      (fun i => (incl i).onVertex_strong ⟨s⟩)
      (fun {i j} hij => congrArg (fun f => f.onVertex ⟨s⟩) (hc i j hij))
      (hcov ⟨s⟩) ((C.faces hμ A).obj s) ((C.faces hμ A).inK s)
      (fun i => (q i).onFace hs) (fun i => (q i).onFace_strong hs)
      (fun {i j} hij => Language.Embedding.ext (hq i j hij s hs))
  choose f hf hfc using face
  let Q : BoundaryMap K (C.faces hμ U) (C.faces hμ A) :=
    { onFace := fun {s} hs => f s hs
      onFace_strong := fun {s} hs => hf s hs
      compat := by
        intro s t hs ht hst
        ext x
        obtain ⟨i, y, rfl⟩ := hcov ⟨s⟩ x
        have e := DFunLike.congr_fun ((incl i).comm hst) y
        have es := DFunLike.congr_fun (hfc s hs i) y
        have et := DFunLike.congr_fun (hfc t ht i) ((C.faces hμ (X i)).incl hst y)
        change f t ht ((C.faces hμ U).incl hst ((incl i).onVertex ⟨s⟩ y)) =
          (C.faces hμ A).incl hst (f s hs ((incl i).onVertex ⟨s⟩ y))
        exact (congrArg (f t ht) e.symm).trans
          (et.trans ((DFunLike.congr_fun ((q i).compat hs ht hst) y).trans
            (congrArg ((C.faces hμ A).incl hst) es.symm))) }
  have agrees : ∀ i s (hs : IsProper s) x,
      Q.onFace hs ((incl i).onVertex ⟨s⟩ x) = (q i).onFace hs x :=
    fun i s hs x => DFunLike.congr_fun (hfc s hs i) x
  refine ⟨Q, ?_, agrees⟩
  let i := Classical.arbitrary I
  obtain ⟨σ, hσ⟩ := C.boundaryMap_preservesMarks (incl i)
    ((working.arrows _ _ _).1 (hi i)).2
  obtain ⟨τ, hτ⟩ := hm i
  have key (j : C.ProperMarkIdx (X i)) :
      C.boundaryOcc A _ (Q.onFace (σ j).property (C.markData.dat U (σ j).val).2) =
        C.markData.dat A (τ j).val := by
    have move : ∀ (o : Occurrence K _ (C.W.asSystem hμ U)) (hp : IsProper o.1.down),
        (incl i).mapOcc (C.markData.dat (X i) j.val) = o →
        C.boundaryOcc A _ (Q.onFace hp o.2) =
          C.boundaryOcc A _ ((q i).onFace j.property (C.markData.dat (X i) j.val).2) := by
      rintro o hp rfl
      exact congrArg (Sigma.mk _) (agrees i _ j.property _)
    exact (move _ (σ j).property (hσ j).2).trans (hτ j).2
  refine ⟨σ.symm.trans τ, fun j => ⟨?_, ?_⟩⟩
  · exact (hτ (σ.symm j)).1.trans
      (by simpa only [Equiv.apply_symm_apply] using (hσ (σ.symm j)).1.symm)
  · obtain ⟨k, rfl⟩ := σ.surjective j
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using key k


/-- The return-tree orbit bound. Once all leaves are installed in a common accumulator,
a family separated pairwise by the retained split tests has at most `χ` members. -/
theorem returnTree_orbit_bound (pd : TermPresentationData C.W)
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    (σ χ b : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) (hpow : χ ^ σ = χ) (hb : b + σ < χ)
    (hlab : #(Σ v, pd.fs.Lab v) ≤ b) (hχ : χ < μ)
    (A : C.W.Object μ hμ) {Nodes Leaves α β : Type u}
    (hα : #α ≤ σ) (hpar : #(Nodes × β) ≤ χ)
    (xs : Leaves → α → Occurrence K _ (C.W.asSystem hμ A))
    (tests : Nodes → β → Occurrence K _ (C.W.asSystem hμ A))
    (sep : ∀ η θ, η ≠ θ → ∃ s,
      ¬ C.W.DiagramEq (X := A) (Y := A)
        (Sum.elim (xs η) (tests s)) (Sum.elim (xs θ) (tests s))) :
    #Leaves ≤ χ := by
  classical
  let params : Nodes × β → Occurrence K _ (C.W.asSystem hμ A) := fun p => tests p.1 p.2
  obtain ⟨R, hR, hits⟩ :=
    general_lemma_6_1_scheme C.W pd σ χ b hσ hpow hb hlab μ hμ hχ A hα hpar params
  choose rep mem diag using fun η => hits (xs η)
  have inj : Function.Injective (fun η => (⟨rep η, mem η⟩ : R)) := by
    intro η θ same
    by_contra ne
    obtain ⟨s, hs⟩ := sep η θ ne
    have heq : rep η = rep θ := congrArg Subtype.val same
    have hd := diag η
    rw [heq] at hd
    have joint := C.W.diagram_trans _ _ _ _ _ _ hd (C.W.diagram_symm _ _ _ _ (diag θ))
    let sel : α ⊕ β → α ⊕ (Nodes × β) := Sum.map id (fun j => (s, j))
    have hsel : Function.Injective sel := by
      rintro (i | i) (j | j) he <;> simp_all [sel]
    have select (z : α → Occurrence K _ (C.W.asSystem hμ A)) :
        (fun j => Sum.elim z params (sel j)) = Sum.elim z (tests s) := by
      funext j
      cases j <;> rfl
    have sliced := WorkingScheme.diagramEq_precomp _ _ _ _ sel hsel joint
    rw [select, select] at sliced
    exact hs sliced
  exact (Cardinal.mk_le_of_injective inj).trans hR

/-- Distinct binary branches have a first split; if that split separates the corresponding
tuples over its test, the family is pairwise separated by the node tests. -/
theorem returnTree_first_divergence
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} (A : C.W.Object μ hμ)
    {ε α β : Type u} [LinearOrder ε] [WellFoundedLT ε]
    (xs : (ε → Bool) → α → Occurrence K _ (C.W.asSystem hμ A))
    (tests : (Σ i : ε, Set.Iio i → Bool) → β → Occurrence K _ (C.W.asSystem hμ A))
    (splitSep : ∀ (i : ε) (p : Set.Iio i → Bool) (η θ : ε → Bool),
      (∀ j, p j = η j.val) → (∀ j, p j = θ j.val) →
      η i = false → θ i = true →
      ¬ C.W.DiagramEq (X := A) (Y := A)
        (Sum.elim (xs η) (tests ⟨i, p⟩)) (Sum.elim (xs θ) (tests ⟨i, p⟩))) :
    ∀ η θ : ε → Bool, η ≠ θ →
      ∃ s : Σ i : ε, Set.Iio i → Bool,
        ¬ C.W.DiagramEq (X := A) (Y := A)
          (Sum.elim (xs η) (tests s)) (Sum.elim (xs θ) (tests s)) := by
  classical
  intro η θ hne
  have hex : ∃ i : ε, η i ≠ θ i := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  let D : Set ε := {i | η i ≠ θ i}
  have hD : D.Nonempty := ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let i : ε := wellFounded_lt.min D hD
  have hdiff : η i ≠ θ i := wellFounded_lt.min_mem D hD
  have hprefix : ∀ j, j < i → η j = θ j := by
    intro j hji
    by_contra hneq
    exact wellFounded_lt.not_lt_min D hneq hji
  let p : Set.Iio i → Bool := fun j => η j.val
  have hηp : ∀ j, p j = η j.val := fun _ => rfl
  have hθp : ∀ j, p j = θ j.val := fun j => hprefix j.val j.property
  by_cases hη : η i = false
  · cases hθ : θ i with
    | false => exact (hdiff (hη.trans hθ.symm)).elim
    | true => exact ⟨⟨i, p⟩, splitSep i p η θ hηp hθp hη hθ⟩
  · have hη' : η i = true := by
      cases h : η i <;> simp_all
    cases hθ : θ i with
    | false =>
      refine ⟨⟨i, p⟩, ?_⟩
      intro hdiag
      exact (splitSep i p θ η hθp hηp hθ hη')
        (C.W.diagram_symm _ _ _ _ hdiag)
    | true => exact (hdiff (hη'.trans hθ.symm)).elim

/-- Once a binary return tree has been built and every split separates its two descendant
branches, the orbit bound applies to all leaves. -/
theorem returnTree_orbit_bound_of_splits (pd : TermPresentationData C.W)
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    (σ χ b : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) (hpow : χ ^ σ = χ) (hb : b + σ < χ)
    (hlab : #(Σ v, pd.fs.Lab v) ≤ b) (hχ : χ < μ)
    (A : C.W.Object μ hμ) {ε α β : Type u} [LinearOrder ε] [WellFoundedLT ε]
    (hα : #α ≤ σ) (hpar : #((Σ i : ε, Set.Iio i → Bool) × β) ≤ χ)
    (xs : (ε → Bool) → α → Occurrence K _ (C.W.asSystem hμ A))
    (tests : (Σ i : ε, Set.Iio i → Bool) → β → Occurrence K _ (C.W.asSystem hμ A))
    (splitSep : ∀ (i : ε) (p : Set.Iio i → Bool) (η θ : ε → Bool),
      (∀ j, p j = η j.val) → (∀ j, p j = θ j.val) →
      η i = false → θ i = true →
      ¬ C.W.DiagramEq (X := A) (Y := A)
        (Sum.elim (xs η) (tests ⟨i, p⟩)) (Sum.elim (xs θ) (tests ⟨i, p⟩))) :
    #(ε → Bool) ≤ χ := by
  apply C.returnTree_orbit_bound pd σ χ b hσ hpow hb hlab hχ A hα hpar xs tests
  intro η θ hne
  exact C.returnTree_first_divergence A xs tests splitSep η θ hne

end AEC.CubeScheme
