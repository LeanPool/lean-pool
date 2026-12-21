/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Countable

/-! # Indexing proper initial segments in Lemma 8.5 -/

@[expose] public section

namespace AEC.MarkedChain85

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
  {C : MarkedChain85 W P μ I}

/-- A spanning tuple supplies a cofinal set of stages of size at most its
arity. We do not need to bound the cardinality of the original index order. -/
theorem RawUnion.cof_le_of_spans (U : C.RawUnion) {α : Type u}
    (d : α → Occurrence K S (W.asSystem C.eligible U.Y)) (h : ¬ U.InOneStage d) :
    Order.cof I ≤ #α := by
  choose i y hy using fun a => U.coversY (d a).1 (d a).2
  apply (Order.cof_le (s := Set.range i) ?_).trans mk_range_le
  by_contra hn
  obtain ⟨k, hk⟩ := not_isCofinal_iff.mp hn
  apply h
  have hr a : d a ∈ Set.range (U.legY k).mapOcc :=
    U.range_legY_mono (hk _ (Set.mem_range_self a)).le
      ⟨⟨_, y a⟩, congrArg (Sigma.mk (d a).1) (hy a)⟩
  choose t ht using hr
  exact ⟨k, t, ht⟩

/-- A well-ordered cofinal subchain with strictly smaller cardinality at *each*
proper initial segment, suitable for induction on cofinality. -/
theorem regular_cofinal_subchain (I : Type u) [LinearOrder I] [Nonempty I] :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : Nonempty J)
      (s : J → I), StrictMono s ∧ IsCofinal (Set.range s) ∧ #J = Order.cof I ∧
      ∀ j : J, #(Set.Iio j) < Order.cof I := by
  classical
  let r := WellOrderingRel (α := I)
  let A : Set I := {a | ∀ b, r b a → b < a}
  have hc : IsCofinal A := isCofinal_setOfPred_imp_lt r
  let : WellFoundedLT A := (InvImage.wf (fun x : A => x.val) (IsWellOrder.wf (r := r))).mono
    (fun (x y : A) (h : x < y) => by
      rcases trichotomous_of r x.val y.val with h' | h' | h'
      · exact h'
      · exact False.elim (ne_of_lt h (Subtype.ext h'))
      · exact False.elim ((x.property _ h').asymm h))
  obtain ⟨J, hJ, htype⟩ := Ordinal.exists_ord_cof_eq A
  rw [Order.cof_eq_of_isCofinal hc] at htype
  have hcard : #J = Order.cof I := by simpa using congrArg Ordinal.card htype
  have : Nonempty A := hc.nonempty.to_subtype
  have : Nonempty J := hJ.nonempty.to_subtype
  refine ⟨J, inferInstance, inferInstance, inferInstance, fun x => x.val.val,
    fun _ _ h => h, ?_, hcard, fun j => ?_⟩
  · intro i
    obtain ⟨a, ha, hia⟩ := hc i
    obtain ⟨a', ha', haa⟩ := hJ ⟨a, ha⟩
    exact ⟨_, ⟨⟨a', ha'⟩, rfl⟩, hia.trans haa⟩
  · exact (Cardinal.mk_Iio_lt j (hcard ▸ htype.symm)).trans_eq hcard

/-- A small selection of stages is a chain in its own right; the ambient union
need not be its union. This applies in particular to open initial segments. -/
def subchain (C : MarkedChain85 W P μ I) {J : Type u} [LinearOrder J]
    (s : J → I) (hs : Monotone s) (hJ : #J ≤ μ) : MarkedChain85 W P μ J where
  pair i := C.pair (s i)
  level i := C.level (s i)
  step i j hij := C.step (s i) (s j) (hs hij)
  id i := C.id (s i)
  comp i j k hij hjk := C.comp (s i) (s j) (s k) (hs hij) (hs hjk)
  sizeX v := by
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, Set.mem_univ _, i, le_rfl, le_rfl, rfl⟩⟩
    have hcard (i : J) : #((W.asSystem _ (C.pair (s i)).X).obj v).carrier = μ :=
      (W.vertex_card _ (C.pair (s i)).X v).trans (C.level _)
    rw [mk_univ, mk_sigma, funext hcard, sum_const]
    simpa only [lift_id] using mul_le_of_le (W.eligible_infinite _ C.eligible) hJ (le_refl μ)
  sizeY v := by
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, Set.mem_univ _, i, le_rfl, le_rfl, rfl⟩⟩
    have hcard (i : J) : #((W.asSystem _ (C.pair (s i)).Y).obj v).carrier = μ :=
      (W.vertex_card _ (C.pair (s i)).Y v).trans (C.level _)
    rw [mk_univ, mk_sigma, funext hcard, sum_const]
    simpa only [lift_id] using mul_le_of_le (W.eligible_infinite _ C.eligible) hJ (le_refl μ)

/-- The two unions of a selected subchain embed in the original ambients.
Their images are exactly the unions of the selected stage images, even for an
open prefix that is not cofinal. -/
theorem RawUnion.subchain_legs (U : C.RawUnion) {J : Type u} [LinearOrder J] [Nonempty J]
    (s : J → I) (hs : Monotone s) (hJ : #J ≤ μ) (V : (C.subchain s hs hJ).RawUnion) :
    ∃ (x : General.ObjectArrow V.X U.X) (y : General.ObjectArrow V.Y U.Y),
      W.permitted V.X U.X x ∧ W.permitted V.Y U.Y y ∧
      V.incl.comp y = x.comp U.incl ∧
      (∀ k, (V.legX k).comp x = U.legX (s k)) ∧ (∀ k, (V.legY k).comp y = U.legY (s k)) ∧
      Set.range x.mapOcc = ⋃ k, Set.range (U.legX (s k)).mapOcc ∧
      Set.range y.mapOcc = ⋃ k, Set.range (U.legY (s k)).mapOcc ∧
      ∀ k, y.mapOcc (V.mark k) = U.mark (C.markEquiv (s (C.subchain s hs hJ).origin) k) := by
  obtain ⟨x, hx, hxc⟩ := V.factorX C.eligible U.X (fun k => U.legX (s k))
    (fun k => U.legX_arrow (s k)) (fun k l h => U.compatX _ _ (hs h)) le_rfl
  obtain ⟨y, hy, hyc⟩ := V.factorY C.eligible U.Y (fun k => U.legY (s k))
    (fun k => U.legY_arrow (s k)) (fun k l h => U.compatY _ _ (hs h)) le_rfl
  refine ⟨x, y, hx, hy, ?_, hxc, hyc, ?_, ?_, ?_⟩
  · apply infra_85_arrow_ext
    rintro ⟨v, z⟩
    obtain ⟨k, a, rfl⟩ := V.coversX v z
    have h : (V.legX k).comp (V.incl.comp y) = (V.legX k).comp (x.comp U.incl) := by
      rw [← SystemArrow.comp_assoc, ← V.square, SystemArrow.comp_assoc, hyc]
      exact (U.square (s k)).trans ((congrArg (fun f => f.comp U.incl) (hxc k)).symm.trans
        (SystemArrow.comp_assoc _ _ _))
    exact congrArg (fun f => f.mapOcc ⟨v, a⟩) h
  · ext o
    constructor
    · rintro ⟨⟨v, z⟩, rfl⟩
      obtain ⟨k, a, rfl⟩ := V.coversX v z
      exact Set.mem_iUnion.mpr ⟨k, ⟨⟨v, a⟩, (congrArg (fun f => f.mapOcc ⟨v, a⟩) (hxc k)).symm⟩⟩
    · intro h
      obtain ⟨k, a, rfl⟩ := Set.mem_iUnion.mp h
      exact ⟨(V.legX k).mapOcc a, congrArg (fun f => f.mapOcc a) (hxc k)⟩
  · ext o
    constructor
    · rintro ⟨⟨v, z⟩, rfl⟩
      obtain ⟨k, a, rfl⟩ := V.coversY v z
      exact Set.mem_iUnion.mpr ⟨k, ⟨⟨v, a⟩, (congrArg (fun f => f.mapOcc ⟨v, a⟩) (hyc k)).symm⟩⟩
    · intro h
      obtain ⟨k, a, rfl⟩ := Set.mem_iUnion.mp h
      exact ⟨(V.legY k).mapOcc a, congrArg (fun f => f.mapOcc a) (hyc k)⟩
  · intro k
    let k0 := (C.subchain s hs hJ).origin
    exact (congrArg (fun f => f.mapOcc ((C.pair (s k0)).b k)) (hyc k0)).trans
      (U.preserves_mark _ _)

end AEC.MarkedChain85
