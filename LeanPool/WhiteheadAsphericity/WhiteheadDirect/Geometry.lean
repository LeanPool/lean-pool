/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWPair
public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWLocal
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Euler

/-!
On the source we collapse path components. On the target, collapsing
a contractible subcomplex gives a homotopy equivalence by the extension
property and quotient descent.
-/

@[expose] public section

open Topology CyclicTowers.Topology
open scoped unitInterval
namespace WhiteheadDirect
universe u

section Continuous
variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y']

/-- Passing to a new map preserves essentiality when the old map factors
up to homotopy. The domain arrow need not be an equivalence. -/
theorem essential_of_factor {f : C(X, Y)} {g : C(X', Y')}
    (p : C(X, X')) (r : C(Y', Y)) (comm : f.Homotopic (r.comp (g.comp p)))
    (essential : ¬ f.Nullhomotopic) : ¬ g.Nullhomotopic := by
  intro trivial
  obtain ⟨y,h⟩ := (trivial.comp_left p).comp_right r
  exact essential ⟨y,comm.trans h⟩

/-- This covers in particular the source and target projections along
parallel bigons. On the target even the projection of a subcomplex works. -/
theorem essential_of_projection {f : C(X, Y)} {g : C(X', Y')}
    (e : ContinuousMap.HomotopyEquiv X' X) (r : C(Y', Y))
    (comm : (f.comp e.toFun).Homotopic (r.comp g))
    (essential : ¬ f.Nullhomotopic) : ¬ g.Nullhomotopic := by
  apply essential_of_factor e.invFun r _ essential
  exact ((ContinuousMap.Homotopic.refl f).comp e.right_inv.symm).trans
    (comm.comp (ContinuousMap.Homotopic.refl e.invFun))

/-- The quotient on the source can identify arbitrary subsets. -/
theorem essential_of_square {f : C(X, Y)} {g : C(X', Y')}
    (p : C(X, X')) (e : ContinuousMap.HomotopyEquiv Y Y')
    (comm : (e.toFun.comp f).Homotopic (g.comp p))
    (essential : ¬ f.Nullhomotopic) : ¬ g.Nullhomotopic := by
  apply essential_of_factor p e.invFun _ essential
  exact (e.left_inv.symm.comp (ContinuousMap.Homotopic.refl f)).trans
    ((ContinuousMap.Homotopic.refl e.invFun).comp comm)

/-- The only nonsingleton fibre allowed is the specified subcomplex.
This description does not presuppose a homotopy equivalence. -/
def Collapses (q : C(Y, Y')) (D : Set Y) : Prop :=
  Function.Surjective q ∧ ∀ x y, q x = q y ↔ x = y ∨ x ∈ D ∧ y ∈ D

theorem collapse_equiv [T2Space Y] [T2Space Y']
    [CWComplex (Set.univ : Set Y)] [CWComplex.Finite (Set.univ : Set Y)]
    (D : CWComplex.Subcomplex (Set.univ : Set Y)) (q : C(Y, Y'))
    (sq : Collapses q D) (ctr : ContractibleSpace (D : Set Y)) :
    ∃ e : ContinuousMap.HomotopyEquiv Y Y', e.toFun = q := by
  let : CompactSpace Y := ⟨CyclicTowers.CWStage.finite_compact Set.univ⟩
  obtain ⟨a,⟨K⟩⟩ := (contractible_iff_id_nullhomotopic _).mp ctr
  let k : C(I × D,Y) := ⟨fun z => (K z).val, continuous_subtype_val.comp K.continuous⟩
  obtain ⟨H,z,restrict⟩ := CyclicTowers.CWStage.subcomplex_extension D
    (ContinuousMap.id Y) k (fun x => congrArg Subtype.val (K.apply_zero x))
  have final (y : Y) (hy : y ∈ (D : Set Y)) : H (1,y) = a.val :=
    (restrict 1 ⟨y,hy⟩).trans (congrArg Subtype.val (K.apply_one ⟨y,hy⟩))
  have inside (t : I) (y : Y) (hy : y ∈ (D : Set Y)) : H (t,y) ∈ (D : Set Y) := by
    rw [restrict t ⟨y,hy⟩]
    exact (K (t,⟨y,hy⟩)).property
  apply CyclicTowers.Pullback.descent q sq.1 H z
  · intro x y he
    rcases (sq.2 _ _).mp he with rfl | ⟨hx,hy⟩
    · rfl
    · exact (final _ hx).trans (final _ hy).symm
  · intro t x y he
    rcases (sq.2 _ _).mp he with rfl | ⟨hx,hy⟩
    · rfl
    · exact (sq.2 _ _).mpr (.inr ⟨inside t _ hx,inside t _ hy⟩)

/-- The direct balanced-support collapse, with a genuine CW subcomplex. -/
theorem essential_of_collapse [T2Space Y] [T2Space Y']
    [CWComplex (Set.univ : Set Y)] [CWComplex.Finite (Set.univ : Set Y)]
    {f : C(X, Y)} {g : C(X', Y')} (D : CWComplex.Subcomplex (Set.univ : Set Y))
    (p : C(X, X')) (q : C(Y, Y')) (sq : Collapses q D)
    (comm : q.comp f = g.comp p) (ctr : ContractibleSpace (D : Set Y))
    (essential : ¬ f.Nullhomotopic) : ¬ g.Nullhomotopic := by
  obtain ⟨e,rfl⟩ := collapse_equiv D q sq ctr
  exact essential_of_square p e (comm ▸ ContinuousMap.Homotopic.refl _) essential

/-- Any two points in one fibre can be joined inside that fibre. -/
def PathConnectedFibres (q : C(X, Y)) : Prop :=
  ∀ x y, q x = q y → JoinedIn {z | q z = q x} x y

/-- Every lift through a covering is constant along each fibre. -/
theorem PathConnectedFibres.factors {q : C(X, Y)} (h : PathConnectedFibres q)
    {p : C(X', Y)} (hp : IsCoveringMap p) (g : C(X, X')) (hg : p ∘ g = q) :
    Function.FactorsThrough g q := by
  intro x y eq
  obtain ⟨a,ha⟩ := h x y eq
  have he : (g ∘ a : I → X') = fun _ => g x := by
    apply hp.eq_of_comp_eq (g.continuous.comp a.continuous) continuous_const _ 0
    · simp
    · exact funext fun t => (congrFun hg (a t)).trans (Eq.trans (ha t) (congrFun hg x).symm)
  simpa using (congrFun he 1).symm

end Continuous

/-- Source quotients with path-connected fibres preserve the absence of
an infinite cyclic quotient.
A hypothetical character gives a connected cyclic cover. Lift the map,
descend the lift through the quotient, then contradict the no-section lemma. -/
theorem quotient_no_cyclic {A B : Stage.{u}} (q : C(A.carrier, B.carrier))
    (hf : CWComplex.Finite A.carrier) (hc : ConnectedSpace A.carrier)
    (onto : Function.Surjective q) (paths : PathConnectedFibres q) (x : A.carrier)
    (none : ¬ MapsOntoZ (FundamentalGroup A.carrier x)) :
    ¬ MapsOntoZ (FundamentalGroup B.carrier (q x)) := by
  let : CompactSpace A.carrier := isCompact_iff_compactSpace.mp
    (CyclicTowers.CWStage.finite_compact A.carrier)
  let : LocallyPathConnectedSpace A.carrier := A.localPathConnected
  let : PathConnectedSpace A.carrier := .of_locallyPathConnectedSpace
  let : ConnectedSpace B.carrier := onto.connectedSpace q.continuous
  rintro ⟨χ,hχ⟩
  obtain ⟨E,t,p,hp,e,he,hker⟩ := topologicalCovers B (q x) χ hχ
  have hr : (FundamentalGroup.map q x).range ≤ (FundamentalGroup.mapOfEq p he).range := by
    rw [← hker]
    rintro _ ⟨w,rfl⟩
    exact character_trivial none (χ.comp (FundamentalGroup.map q x)) w
  obtain ⟨g,⟨-,hg⟩,-⟩ := hp.1.existsUnique_continuousMap_lifts_of_range_le (f := q) he hr
  have hq := q.continuous.isClosedMap.isQuotientMap q.continuous onto
  have fact := paths.factors (p := p) hp.1 g hg
  apply hp.no_section (hq.lift g fact)
  intro y
  obtain ⟨w,rfl⟩ := onto y
  exact (congrArg p (DFunLike.congr_fun (hq.lift_comp g fact) w)).trans (congrFun hg w)

end WhiteheadDirect
