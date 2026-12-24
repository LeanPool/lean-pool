/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Geometry

/-!
# Simultaneous collapse of a finite disjoint family

Only the union of the closed pieces has to be a CW subcomplex. The
contractions on the pieces glue, extend to the ambient CW complex and
descend to the quotient. The empty family is allowed.
-/

@[expose] public section

open Topology Set
open scoped unitInterval
namespace WhiteheadDirect

variable {Y Y' ι : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

/-- The nontrivial fibres are exactly the nonsingleton members of the family. -/
structure CollapsesFamily (q : C(Y, Y')) (D : Set Y) (P : ι → Set Y) : Prop where
  surj : Function.Surjective q
  fibres : ∀ x y, q x = q y ↔ x = y ∨ ∃ i, x ∈ P i ∧ y ∈ P i
  closed : ∀ i, IsClosed (P i)
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (P i) (P j)
  cover : D = ⋃ i, P i
  ctr : ∀ i, ContractibleSpace (P i)

namespace CollapsesFamily

variable {q : C(Y, Y')} {D : Set Y} {P : ι → Set Y} (h : CollapsesFamily q D P)
include h

theorem subset (i : ι) : P i ⊆ D :=
  h.cover.symm ▸ subset_iUnion P i

/-- Descend from the disjoint union of the cylinders on the closed pieces. -/
theorem merge [Finite ι] [CompactSpace Y] [T2Space Y] (k : ∀ i, C(I × P i, Y)) :
    ∃ K : C(I × D,Y), ∀ i (t : I) (x : P i),
      K (t,⟨x.val,h.subset i x.property⟩) = k i (t,x) := by
  let : ∀ i, CompactSpace (P i) :=
    fun i => isCompact_iff_compactSpace.mp (h.closed i).isCompact
  let r : C((Σ i, I × P i), I × D) :=
    ⟨fun z => (z.2.1,⟨z.2.2.val,h.subset z.1 z.2.2.property⟩),
      continuous_sigma fun i => continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk
          (fun z => h.subset i z.2.property))⟩
  have hr : IsQuotientMap r := by
    apply IsQuotientMap.of_surjective_continuous _ r.continuous
    rintro ⟨t,x,hx⟩
    rw [h.cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨⟨i,t,x,hi⟩,rfl⟩
  let f : C((Σ i, I × P i),Y) :=
    ⟨fun z => k z.1 z.2,continuous_sigma fun i => (k i).continuous⟩
  have hf : Function.FactorsThrough f r := by
    rintro ⟨i,t,x⟩ ⟨j,s,y⟩ he
    have ht : t = s := congrArg Prod.fst he
    have hx : x.val = y.val := congrArg (fun z : I × D => z.2.val) he
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.mp (h.disjoint hne) x.property (hx.symm ▸ y.property)
    subst j
    exact congrArg (k i) (Prod.ext ht (Subtype.ext hx))
  exact ⟨hr.lift f hf,fun i t x => DFunLike.congr_fun (hr.lift_comp f hf) ⟨i,t,x⟩⟩

end CollapsesFamily

variable [CWComplex (Set.univ : Set Y)]

theorem collapse_family_equiv [Finite ι] [T2Space Y] [T2Space Y']
    [CWComplex.Finite (Set.univ : Set Y)]
    (D : CWComplex.Subcomplex (Set.univ : Set Y)) (P : ι → Set Y) (q : C(Y, Y'))
    (h : CollapsesFamily q D P) :
    ∃ e : ContinuousMap.HomotopyEquiv Y Y', e.toFun = q := by
  let : CompactSpace Y := ⟨CyclicTowers.CWStage.finite_compact Set.univ⟩
  have contract (i : ι) : ∃ a : P i,
      Nonempty ((ContinuousMap.id (P i)).Homotopy (ContinuousMap.const (P i) a)) :=
    (contractible_iff_id_nullhomotopic _).mp (h.ctr i)
  choose a ha using contract
  let c (i : ι) := (ha i).some
  let k (i : ι) : C(I × P i,Y) :=
    ⟨fun z => (c i z).val,continuous_subtype_val.comp (c i).continuous⟩
  obtain ⟨K,hK⟩ := h.merge k
  have zero : ∀ d : D, K (0,d) = (ContinuousMap.id Y) d.val := by
    rintro ⟨x,hx⟩
    change x ∈ (D : Set Y) at hx
    rw [h.cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (hK i 0 ⟨x,hi⟩).trans (congrArg Subtype.val ((c i).apply_zero ⟨x,hi⟩))
  obtain ⟨H,z,restrict⟩ := CyclicTowers.CWStage.subcomplex_extension D
    (ContinuousMap.id Y) K zero
  have on_piece (i : ι) (t : I) (x : P i) : H (t,x.val) = (c i (t,x)).val :=
    (restrict t ⟨x.val,h.subset i x.property⟩).trans (hK i t x)
  have last (i : ι) (x : P i) : H (1,x.val) = (a i).val :=
    (on_piece i 1 x).trans (congrArg Subtype.val ((c i).apply_one x))
  have inside (i : ι) (t : I) (x : P i) : H (t,x.val) ∈ P i :=
    (on_piece i t x).symm ▸ (c i (t,x)).property
  apply CyclicTowers.Pullback.descent q h.surj H z
  · intro x y he
    rcases (h.fibres x y).mp he with rfl | ⟨i,hx,hy⟩
    · rfl
    · exact (last i ⟨x,hx⟩).trans (last i ⟨y,hy⟩).symm
  · intro t x y he
    rcases (h.fibres x y).mp he with rfl | ⟨i,hx,hy⟩
    · rfl
    · exact (h.fibres _ _).mpr (.inr ⟨i,inside i t ⟨x,hx⟩,inside i t ⟨y,hy⟩⟩)

/-- An unlabelled finite family of contractible fibres with subcomplex union. -/
def ForestCollapse (q : C(Y, Y')) : Prop :=
  ∃ (D : CWComplex.Subcomplex (Set.univ : Set Y)) (ι : Type) (_ : Finite ι)
    (P : ι → Set Y), CollapsesFamily q D P

theorem ForestCollapse.mk [Finite ι] (D : CWComplex.Subcomplex (Set.univ : Set Y))
    (P : ι → Set Y) (q : C(Y, Y')) (h : CollapsesFamily q D P) : ForestCollapse q := by
  let e := (Finite.equivFin ι).symm
  refine ⟨D,Fin (Nat.card ι),inferInstance,P ∘ e,h.surj,?_,fun i => h.closed (e i),
    fun _ _ hne => h.disjoint (e.injective.ne hne),h.cover.trans (e.surjective.iUnion_comp P).symm,
    fun i => h.ctr (e i)⟩
  intro x y
  rw [h.fibres]
  refine or_congr_right ?_
  exact ⟨fun ⟨i,hi⟩ => by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,hi⟩,fun ⟨j,hj⟩ => ⟨e j,hj⟩⟩

theorem ForestCollapse.equiv [T2Space Y] [T2Space Y'] [CWComplex.Finite (Set.univ : Set Y)]
    {q : C(Y, Y')} (h : ForestCollapse q) :
    ∃ e : ContinuousMap.HomotopyEquiv Y Y', e.toFun = q := by
  obtain ⟨D,ι,hi,P,hP⟩ := h
  exact collapse_family_equiv D P q hP

end WhiteheadDirect
