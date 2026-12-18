/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Moves

/-!
# Collapsing a subcomplex and the components of its preimage
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval

namespace WhiteheadDirect
noncomputable section
universe u v

namespace QuotientMoves

/-- A compact Hausdorff quotient, including its precise fibers. -/
structure Projection (X : Type u) [TopologicalSpace X] (R : X → X → Prop) where
  /-- The topological quotient space of the specified relation. -/
  space : Type u
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [hausdorff : T2Space space]
  /-- The continuous quotient projection. -/
  proj : C(X, space)
  quotient : IsQuotientMap proj
  fibers : ∀ x y, proj x = proj y ↔ R x y

attribute [instance] Projection.top Projection.compact Projection.hausdorff

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed equivalence relation makes the projection closed. Disjoint
fibers can then be separated by saturated open neighborhoods. -/
theorem quotient_t2 [CompactSpace X] [T2Space X] {q : C(X, Y)}
    (hq : IsQuotientMap q) (rel : IsClosed {z : X × X | q z.1 = q z.2}) :
    T2Space Y := by
  have closed : IsClosedMap q := by
    intro S hS
    apply ((isQuotientMap_iff_isClosed.mp hq).2 _).mpr
    have eq : q ⁻¹' (q '' S) = Prod.snd '' ({z : X × X | q z.1 = q z.2} ∩ Prod.fst ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨x, hx, he⟩
        exact ⟨(x, y), ⟨he, hx⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨he, hx⟩, rfl⟩
        exact ⟨x, hx, he⟩
    rw [eq]
    exact ((rel.inter (hS.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
  have fibers (y : Y) : IsClosed {x | q x = y} := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact rel.preimage (continuous_id.prodMk (continuous_const (y := x)))
  apply (t2Space_iff Y).mpr
  intro y z ne
  have dis : Disjoint {x | q x = y} {x | q x = z} :=
    Set.disjoint_left.mpr fun _ hy hz => ne (Eq.trans (Eq.symm hy) hz)
  obtain ⟨U, V, hu, hv, sy, sz, d⟩ := normal_separation (fibers y) (fibers z) dis
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (closed _ hu.isClosed_compl).isOpen_compl,
    (closed _ hv.isClosed_compl).isOpen_compl, ?_, ?_, Set.disjoint_left.mpr ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx (sy he)
  · rintro ⟨x, hx, he⟩
    exact hx (sz he)
  · intro w hw hw'
    obtain ⟨x, rfl⟩ := hq.surjective w
    exact Set.disjoint_left.mp d
      (show x ∈ U from Classical.byContradiction fun hn => hw ⟨x, hn, rfl⟩)
      (show x ∈ V from Classical.byContradiction fun hn => hw' ⟨x, hn, rfl⟩)

/-- The setoid quotient with its quotient topology. -/
def projectionOfClosed [CompactSpace X] [T2Space X] (R : X → X → Prop)
    (equiv : Equivalence R) (closed : IsClosed {z : X × X | R z.1 z.2}) :
    Projection X R := by
  let s : Setoid X := ⟨R, equiv⟩
  let q : C(X, Quotient s) := ⟨Quotient.mk s, continuous_quotient_mk'⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have eq (x y : X) : q x = q y ↔ R x y := Quotient.eq
  letI : CompactSpace (Quotient s) := hq.surjective.compactSpace q.continuous
  letI : T2Space (Quotient s) := quotient_t2 hq (by simpa only [eq] using closed)
  exact { space := Quotient s, proj := q, quotient := hq, fibers := eq }

namespace Projection
variable {R : X → X → Prop} (p : Projection X R)

/-- Factor a continuous map that is constant on the fibers through the quotient projection. -/
def descend (f : C(X, Y)) (h : ∀ x y, R x y → f x = f y) : C(p.space, Y) :=
  p.quotient.lift f fun x y he => h x y ((p.fibers x y).mp he)

theorem descend_comp (f : C(X, Y)) (h : ∀ x y, R x y → f x = f y) :
    (p.descend f h).comp p.proj = f :=
  p.quotient.lift_comp f _

theorem descend_unique (f : C(X, Y)) (h : ∀ x y, R x y → f x = f y)
    (g : C(p.space, Y)) (he : g.comp p.proj = f) : g = p.descend f h := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨x, rfl⟩ := p.quotient.surjective y
  exact DFunLike.congr_fun (he.trans (p.descend_comp f h).symm) x

end Projection

section Collapse

private def initial (a : C(I, X)) (s : I) : Path (a 0) (a s) :=
  ⟨⟨fun t => a (min t s), a.continuous.comp (continuous_id.min continuous_const)⟩,
    congrArg a (min_eq_left s.property.1), congrArg a (min_eq_right s.property.2)⟩

/-- Identify all points of the distinguished subset with one another. -/
def singleRelation (D : Set Y) (x y : Y) : Prop :=
  x = y ∨ x ∈ D ∧ y ∈ D

/-- Identify points joined by a path in the distinguished subset. -/
def componentRelation (S : Set X) (x y : X) : Prop :=
  x = y ∨ JoinedIn S x y

omit [TopologicalSpace Y] in
theorem single_equiv (D : Set Y) : Equivalence (singleRelation D) := by
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro x y (rfl|⟨hx, hy⟩)
    · exact .inl rfl
    · exact .inr ⟨hy, hx⟩
  · rintro x y z (rfl|⟨hx, hy⟩) h
    · exact h
    rcases h with rfl|⟨_, hz⟩
    · exact .inr ⟨hx, hy⟩
    · exact .inr ⟨hx, hz⟩

theorem component_equiv (S : Set X) : Equivalence (componentRelation S) := by
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro x y (rfl|h)
    · exact .inl rfl
    · exact .inr h.symm
  · rintro x y z (rfl|h) h'
    · exact h'
    rcases h' with rfl|h'
    · exact .inr h
    · exact .inr (h.trans h')

/-- Distinct path components have disjoint open neighborhoods in the
subspace. This suffices even without enumerating the components. -/
private theorem joined_closed [LocallyPathConnectedSpace X] :
    IsClosed {z : X × X | Joined z.1 z.2} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x, y⟩ hxy
  apply Filter.mem_of_superset
    (prod_mem_nhds ((IsOpen.pathComponent x).mem_nhds (Joined.refl x))
      ((IsOpen.pathComponent y).mem_nhds (Joined.refl y)))
  rintro ⟨a, b⟩ ⟨ha, hb⟩ hab
  exact hxy ((show Joined x a from ha).trans
    ((show Joined a b from hab).trans (show Joined y b from hb).symm))

theorem component_closed [CompactSpace X] [T2Space X]
    {S : Set X} [LocallyPathConnectedSpace S] (hs : IsClosed S) :
    IsClosed {z : X × X | componentRelation S z.1 z.2} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  let i : S × S → X × X := fun z => (z.1.val, z.2.val)
  have cont : Continuous i :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have eq : {z : X × X | componentRelation S z.1 z.2} =
      diagonal X ∪ i '' {z : S × S | Joined z.1 z.2} := by
    ext ⟨x, y⟩
    constructor
    · rintro (he|h)
      · exact .inl he
      · exact .inr ⟨(⟨x, h.source_mem⟩, ⟨y, h.target_mem⟩), h.joined_subtype, rfl⟩
    · rintro (he|⟨⟨a, b⟩, h, he⟩)
      · exact .inl he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact .inr ((joinedIn_iff_joined a.property b.property).mpr h)
  rw [eq]
  exact isClosed_diagonal.union (joined_closed.isCompact.image cont).isClosed

variable {D : Set Y} (f : C(X, Y)) (hd : IsClosed D)

/-- The Hausdorff quotient obtained by collapsing the chosen target subset. -/
def target [CompactSpace Y] [T2Space Y] : Projection Y (singleRelation D) :=
  projectionOfClosed _ (single_equiv D) (isClosed_diagonal.union (hd.prod hd))

theorem target_collapses [CompactSpace Y] [T2Space Y] :
    Collapses (target hd).proj D :=
  ⟨(target hd).quotient.surjective, (target hd).fibers⟩

variable [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace (f ⁻¹' D : Set X)]

/-- Collapse each path component of the inverse image of the chosen target subset. -/
def source : Projection X (componentRelation (f ⁻¹' D)) :=
  projectionOfClosed _ (component_equiv _) (component_closed (hd.preimage f.continuous))

/-- Between any two identified points take a path in the preimage.
Every initial segment stays in the same component. -/
theorem source_paths : PathConnectedFibres (source f hd).proj := by
  intro x y he
  rcases ((source f hd).fibers x y).mp he with rfl|h
  · exact ⟨Path.refl x, fun _ => rfl⟩
  refine ⟨h.somePath, fun t => Eq.symm (((source f hd).fibers _ _).mpr (.inr ?_))⟩
  let p := initial h.somePath.toContinuousMap t
  exact ⟨p.cast h.somePath.source.symm rfl, fun s => h.somePath_mem (min s t)⟩

variable [CompactSpace Y] [T2Space Y]

omit [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace (f ⁻¹' D : Set X)] in
theorem collapse_factors : ∀ x y, componentRelation (f ⁻¹' D) x y →
    ((target hd).proj.comp f) x = ((target hd).proj.comp f) y := by
  rintro x y (rfl|h)
  · rfl
  · exact ((target hd).fibers _ _).mpr (.inr ⟨h.source_mem, h.target_mem⟩)

/-- The map induced between the source and target quotients. -/
def collapsed : C((source f hd).space, (target hd).space) :=
  (source f hd).descend ((target hd).proj.comp f) (collapse_factors f hd)

theorem collapse_square :
    (target hd).proj.comp f = (collapsed f hd).comp (source f hd).proj :=
  ((source f hd).descend_comp _ (collapse_factors f hd)).symm

theorem collapse_onto (hf : Function.Surjective f) : Function.Surjective (collapsed f hd) := by
  intro y
  obtain ⟨x, rfl⟩ := ((target hd).quotient.surjective.comp hf) y
  exact ⟨(source f hd).proj x, (DFunLike.congr_fun (collapse_square f hd) x).symm⟩

end Collapse

end QuotientMoves

namespace QuotientMoves.Projection

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {R : X → X → Prop}
    (P : Projection X R) (e : P.space ≃ₜ Y)

/-- Transport the projection to a chosen homeomorphic model. -/
def transport : C(X, Y) := ⟨e ∘ P.proj, e.continuous.comp P.proj.continuous⟩

theorem transport_onto : Function.Surjective (P.transport e) :=
  e.surjective.comp P.quotient.surjective

theorem transport_fibers (x y : X) : P.transport e x = P.transport e y ↔ R x y :=
  e.injective.eq_iff.trans (P.fibers x y)

theorem transport_paths (h : PathConnectedFibres P.proj) : PathConnectedFibres (P.transport e) := by
  intro x y he
  obtain ⟨a, same⟩ := h x y (e.injective he)
  exact ⟨a, fun t => congrArg e (same t)⟩

end QuotientMoves.Projection

namespace Model

open QuotientMoves

theorem carrier_compact (A : Stage.{u}) (hf : CWComplex.Finite A.carrier) :
    CompactSpace A.carrier :=
  isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact A.carrier)

/-- The local connectivity needed for a component collapse follows
when the preimage is a subcomplex of the source. -/
theorem preimage_local (m : Model.{u}) (D : Set m.tgt.carrier)
    (sub : letI := m.src.internal
           ∃ T : CWComplex.Subcomplex (Set.univ : Set m.src.carrier),
             (T : Set m.src.carrier) = m.f ⁻¹' D) :
    LocallyPathConnectedSpace (m.f ⁻¹' D : Set m.src.carrier) := by
  let := m.src.internal
  obtain ⟨T, eq⟩ := sub
  rw [← eq]
  exact (subspaceStage (E := m.src.carrier) m.src.dim T).localPathConnected

/-- The selected model is a reparametrization of the induced map
between the two quotient spaces. The preimage may be disconnected. -/
def ComponentModel (m n : Model.{u}) {D : Set m.tgt.carrier} (hd : IsClosed D) : Prop :=
  letI : CompactSpace m.src.carrier := carrier_compact _ m.sf
  letI : CompactSpace m.tgt.carrier := carrier_compact _ m.tf
  ∃ pc : LocallyPathConnectedSpace (m.f ⁻¹' D : Set m.src.carrier),
    letI := pc
    ∃ (e : (source m.f hd).space ≃ₜ n.src.carrier)
      (r : (QuotientMoves.target hd).space ≃ₜ n.tgt.carrier),
      ∀ x, r (collapsed m.f hd x) = n.f (e x)

theorem ComponentModel.square {m n : Model.{u}} {D : Set m.tgt.carrier}
    {hd : IsClosed D} (w : ComponentModel m n hd) :
    ∃ (p : C(m.src.carrier, n.src.carrier)) (q : C(m.tgt.carrier, n.tgt.carrier)),
      Function.Surjective p ∧ PathConnectedFibres p ∧ Collapses q D ∧ q.comp m.f = n.f.comp p := by
  let : CompactSpace m.src.carrier := carrier_compact _ m.sf
  let : CompactSpace m.tgt.carrier := carrier_compact _ m.tf
  obtain ⟨pc, e, r, comm⟩ := w
  let : LocallyPathConnectedSpace (m.f ⁻¹' D : Set m.src.carrier) := pc
  refine ⟨(source m.f hd).transport e, (QuotientMoves.target hd).transport r,
    (source m.f hd).transport_onto e, (source m.f hd).transport_paths e (source_paths m.f hd),
    ⟨(QuotientMoves.target hd).transport_onto r, (QuotientMoves.target hd).transport_fibers r⟩, ?_⟩
  apply ContinuousMap.ext
  intro x
  exact (congrArg r (DFunLike.congr_fun (collapse_square m.f hd) x)).trans
    (comm ((source m.f hd).proj x))

end Model
end
end WhiteheadDirect
