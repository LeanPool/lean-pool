/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85SmallPair
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Subchain
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85SuccessorArrow

/-! # Unions and marked descent at limits of the small comparison pairs -/

@[expose] public section

namespace AEC

universe u

open Cardinal General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-- The small square before adding a mark or imposing retraction closure.
All images are in the fixed ambient objects, so nesting is literal inclusion. -/
structure ComparisonSquare85 {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hν : ν ∈ W.eligible)
    {C T B : W.Object μ hμ} (t : ObjectArrow C T) (b : ObjectArrow C B) where
  /-- The subobject selected on the base side of the comparison square. -/
  A : LevelSubobject hν C
  /-- The subobject selected on the upper side of the comparison square. -/
  V : LevelSubobject hν T
  /-- The arrow between the selected base and upper subobjects. -/
  g : ObjectArrow A.obj V.obj
  hg : W.permitted A.obj V.obj g
  /-- The arrow comparing the selected upper subobject with the target. -/
  f : ObjectArrow V.obj B
  hf : W.permitted V.obj B f
  squareT : g.comp V.into = A.into.comp t
  squareB : g.comp f = A.into.comp b

namespace ComparisonSquare85

variable {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
  {C T B : W.Object μ hμ} {t : ObjectArrow C T} {b : ObjectArrow C B}

/-- Compatibility of the two comparison squares under the chosen subobject extension. -/
def Extends (p q : ComparisonSquare85 hν t b) : Prop :=
  p.A.image ⊆ q.A.image ∧ p.V.image ⊆ q.V.image ∧
    ∀ x y, p.V.into.mapOcc x = q.V.into.mapOcc y → p.f.mapOcc x = q.f.mapOcc y

theorem Extends.trans {p q l : ComparisonSquare85 hν t b} (hp : p.Extends q)
    (hq : q.Extends l) : p.Extends l := by
  refine ⟨hp.1.trans hq.1, hp.2.1.trans hq.2.1, fun x z hx => ?_⟩
  obtain ⟨y, hy⟩ := hp.2.1 (Set.mem_range_self x)
  exact (hp.2.2 _ _ hy.symm).trans (hq.2.2 _ _ (hy.trans hx))

/-- Glue the arrows, not just their ranges. The factorization law on each
old top gives the second commuting square even for a base element first seen
at a different stage. No marked-chain closure is invoked. -/
theorem exists_union (hpack : IsWorkingPackage W) (hνμ : ν ≤ μ) (ht : W.permitted C T t)
    {J : Type u} [LinearOrder J] [Nonempty J] (hJ : #J ≤ ν)
    (p : J → ComparisonSquare85 hν t b) (hp : ∀ i j, i ≤ j → (p i).Extends (p j)) :
    ∃ q : ComparisonSquare85 hν t b, (∀ i, (p i).Extends q) ∧
      q.A.image = ⋃ i, (p i).A.image ∧ q.V.image = ⋃ i, (p i).V.image ∧
      Set.range q.f.mapOcc = ⋃ i, Set.range (p i).f.mapOcc := by
  obtain ⟨A, hA, -⟩ := infra_85_image_union hpack.1 hνμ hJ (fun i => (p i).A)
    (fun i j h => (hp i j h).1)
  obtain ⟨V, hV, hfac⟩ := infra_85_image_union hpack.1 hνμ hJ (fun i => (p i).V)
    (fun i j h => (hp i j h).2.1)
  obtain ⟨f, hf, hv⟩ := hfac hμ B (fun i => (p i).f) (fun i => (p i).hf)
    (fun i j h => (hp i j h).2.2) hνμ
  have ha (a) : ∃ i x, (p i).A.into.mapOcc x = A.into.mapOcc a := by
    have h : A.into.mapOcc a ∈ ⋃ i, (p i).A.image := hA ▸ Set.mem_range_self a
    exact Set.mem_iUnion.mp h
  have hVin (i) : (p i).V.image ⊆ V.image := hV ▸ Set.subset_iUnion (fun j => (p j).V.image) i
  obtain ⟨g, hg, hs⟩ := General.factorImage (A.into.comp t) V.into
    (W.comp _ _ A.permitted ht) V.permitted (fun a => by
      obtain ⟨i, x, hx⟩ := ha a
      obtain ⟨v, hv⟩ := hVin i (Set.mem_range_self ((p i).g.mapOcc x))
      exact ⟨v, (congrArg t.mapOcc hx).symm.trans
        ((congrArg (fun z => z.mapOcc x) (p i).squareT).symm.trans hv.symm)⟩)
  have hb : g.comp f = A.into.comp b := by
    apply infra_85_arrow_ext
    intro a
    obtain ⟨i, x, hx⟩ := ha a
    have hvx : V.into.mapOcc (g.mapOcc a) = (p i).V.into.mapOcc ((p i).g.mapOcc x) :=
      (congrArg (fun z => z.mapOcc a) hs).trans ((congrArg t.mapOcc hx).symm.trans
        (congrArg (fun z => z.mapOcc x) (p i).squareT).symm)
    exact (hv i _ _ hvx).trans ((congrArg (fun z => z.mapOcc x) (p i).squareB).trans
      (congrArg b.mapOcc hx))
  refine ⟨⟨A, V, g, hg, f, hf, hs, hb⟩, fun i => ⟨hA ▸ Set.subset_iUnion (fun j =>
    (p j).A.image) i, hVin i,
    fun x y h => (hv i x y h.symm).symm⟩, hA, hV, ?_⟩
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have h : V.into.mapOcc v ∈ ⋃ i, (p i).V.image := hV ▸ Set.mem_range_self v
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i, ⟨y, (hv i y v hy.symm).symm⟩⟩
  · intro hx
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v, hv'⟩ := hVin i (Set.mem_range_self y)
    exact ⟨v, hv i y v hv'⟩

end ComparisonSquare85

namespace MarkedChain85

namespace RawUnion

variable {P : StationaryPrescription K S W} {μ ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
  {I : Type u} [LinearOrder I] [Nonempty I] {C : MarkedChain85 W P μ I}
  {U : C.RawUnion} {B : W.Object μ C.eligible} {j : ObjectArrow U.X B}
  {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}

/-- Every comparison square in the recursion carries the same marked entries,
in the coordinates of the original union (not those of a prefix). -/
def CarriesMark (U : C.RawUnion) {j : ObjectArrow U.X B} (p : ComparisonSquare85 hν U.incl j)
    (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)) : Prop :=
  ∀ i, ∃ y, p.V.into.mapOcc y = U.mark i ∧ p.f.mapOcc y = b i

theorem CarriesMark.mono {p q : ComparisonSquare85 hν U.incl j} (h : U.CarriesMark p b)
    (he : p.Extends q) : U.CarriesMark q b := by
  intro i
  obtain ⟨x, hx, hx'⟩ := h i
  obtain ⟨y, hy⟩ := he.2.1 (Set.mem_range_self x)
  exact ⟨y, hy.trans hx, (he.2.2 _ _ hy.symm).symm.trans hx'⟩

/-- A large marked prefix with the two arrows into the actual ambient union. -/
structure MarkedPrefix (U : C.RawUnion) where
  /-- The marked pair representing the chosen prefix of the chain. -/
  M : MarkedPair K S W P
  level : M.μ = μ
  /-- The arrow from the prefix's base to the union's base. -/
  x : ObjectArrow M.X U.X
  /-- The arrow from the prefix's upper object to the union's upper object. -/
  y : ObjectArrow M.Y U.Y
  hx : W.permitted M.X U.X x
  hy : W.permitted M.Y U.Y y
  square : M.incl.comp y = x.comp U.incl
  /-- The identification of the prefix's mark indices with those at the origin. -/
  e : M.bIdx ≃ (C.pair C.origin).bIdx
  mark : ∀ i, y.mapOcc (M.b i) = U.mark (e i)

/-- Regard one of the chain stages as a marked prefix of its union. -/
noncomputable def stagePrefix (U : C.RawUnion) (i : I) : U.MarkedPrefix :=
  ⟨_, C.level i, U.legX i, U.legY i, U.legX_arrow i, U.legY_arrow i, U.square i,
    C.markEquiv i, U.preserves_mark i⟩

/-- Convert a limit square to the old marked comparison required at the next
successor. Only the *source* retractions are needed at a proper limit: the
target mark is already retained, and the completed square gives equation (9). -/
theorem infra_85_mark_limit_square [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ {μ ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {I : Type u} [LinearOrder I] [Nonempty I]
        {C : MarkedChain85 W P μ I} (U : C.RawUnion)
        {B : W.Object μ C.eligible} {j : ObjectArrow U.X B}
        {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}
        (p : ComparisonSquare85 hν U.incl j) (D : U.MarkedPrefix), ν ∈ R → μ ∈ R → ν ≤ μ →
        U.CarriesMark p b → p.A.image ⊆ Set.range D.x.mapOcc → p.V.image ⊆ Set.range D.y.mapOcc →
        ∀ {ι : Type u} (r : ι → ObjectArrow U.Y D.M.X), #ι = ν →
          (∀ i, W.permitted U.Y D.M.X (r i)) →
          (∀ a : Occurrence K S (W.asSystem D.M.hμ D.M.X),
            Finite {i : ι // (r i).mapOcc (U.incl.mapOcc (D.x.mapOcc a)) ≠ a}) →
          (∀ i, D.x.mapOcc '' ((r i).mapOcc '' p.V.image) ⊆ p.A.image) →
          ∃ L : U.OldComparison B j b, L.M.μ = ν ∧
            Set.range L.a.mapOcc = p.A.image ∧ Set.range L.t.mapOcc = p.V.image ∧
            ∀ z y, L.t.mapOcc z = p.V.into.mapOcc y → L.f.mapOcc z = p.f.mapOcc y := by
  obtain ⟨R1, h1, descend⟩ := infra_79s_descent W hW T5 hT5
  obtain ⟨R2, h2, amalg⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨_, h1.inter h2, ?_⟩
  rintro μ ν hν I _ _ C U B j b p D ⟨hν1, -⟩ ⟨hμ1, hμ2⟩ hle hm hA hV ι r hι hr hfix hreq
  obtain ⟨a, ha, hac⟩ := infra_85_factorImage_mixed p.A.into D.x p.A.permitted D.hx
    (fun z => let ⟨x, hx⟩ := hA (Set.mem_range_self z); ⟨x, hx.symm⟩)
  obtain ⟨t, ht, htc⟩ := infra_85_factorImage_mixed p.V.into D.y p.V.permitted D.hy
    (fun z => let ⟨x, hx⟩ := hV (Set.mem_range_self z); ⟨x, hx.symm⟩)
  have hs : p.g.comp t = a.comp D.M.incl := by
    apply infra_85_arrow_ext
    intro o
    apply D.y.mapOcc_injective
    have h : (p.g.comp t).comp D.y = (a.comp D.M.incl).comp D.y := by
      rw [SystemArrow.comp_assoc, htc, p.squareT, SystemArrow.comp_assoc, D.square,
        ← SystemArrow.comp_assoc, hac]
    exact congrArg (fun z => z.mapOcc o) h
  choose mark hmT hmB using fun i => hm (D.e i)
  have hmk i : t.mapOcc (mark i) = D.M.b i := D.y.mapOcc_injective
    ((congrArg (fun z => z.mapOcc (mark i)) htc).trans ((hmT i).trans (D.mark i).symm))
  have hle' := hle.trans_eq D.level.symm
  have hD1 : D.M.μ ∈ R1 := D.level.symm ▸ hμ1
  have hD2 : D.M.μ ∈ R2 := D.level.symm ▸ hμ2
  obtain ⟨e, he⟩ := realizes_of_square hW hTA (amalg _ hD2 _) hle'
    a t p.g ha ht p.hg hs mark hmk
  have : Finite D.M.bIdx := Finite.of_equiv _ (D.M.realEq.trans (P.arity _ _)).symm
  let r' i := D.y.comp (r i)
  have hr' (a0 : Occurrence K S (W.asSystem D.M.hμ D.M.X)) : ∀ i,
    (r' i).mapOcc (D.M.incl.mapOcc a0) =
      (r i).mapOcc (U.incl.mapOcc (D.x.mapOcc a0)) :=
    fun i => congrArg (r i).mapOcc (congrArg (fun (z : ObjectArrow D.M.X U.Y) =>
      z.mapOcc a0) D.square)
  have hi := descend ν D.M.μ hν1 hD1 hν D.M.hμ hle' D.M.X D.M.Y
    p.A.obj p.V.obj a t D.M.incl p.g ha ht D.M.incl_arrow p.hg
    (fun v => (congrArg (fun z => z.onVertex v) hs).symm) r' hι
    (fun i => W.comp _ _ D.hy (hr i)) (by
      intro o
      have := hfix o
      apply Finite.of_injective (fun i => (⟨i.val, fun hh => i.property
        (infra_75s_occ_snd ((hr' o i.val).trans hh))⟩ :
          {i : ι // (r i).mapOcc (U.incl.mapOcc (D.x.mapOcc o)) ≠ o}))
      intro x y heq
      exact Subtype.ext (show x.val = y.val from congrArg (fun z => z.val) heq)) (by
      intro v i z
      let o : Occurrence K S (W.asSystem hν p.V.obj) := ⟨v, z⟩
      obtain ⟨y, hy⟩ := hreq i ⟨_, ⟨_, Set.mem_range_self o, rfl⟩, rfl⟩
      have h : a.mapOcc y = (r i).mapOcc (p.V.into.mapOcc o) :=
        D.x.mapOcc_injective ((congrArg (fun l => l.mapOcc y) hac).trans hy)
      have h' : a.mapOcc y = (r' i).mapOcc (t.mapOcc o) :=
        h.trans (congrArg (r i).mapOcc (congrArg (fun l => l.mapOcc o) htc)).symm
      obtain ⟨w, y⟩ := y
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h'
      exact ⟨y, eq_of_heq h'⟩) mark D.M.b ((lt_aleph0_of_finite _).trans_le (W.eligible_infinite
        _ hν))
    (fun i => (hmk i).symm) (fun u hu => D.M.dominated _ u (hu.trans_le hle'))
  let M : MarkedPair K S W P := ⟨ν, hν, p.A.obj, p.V.obj, p.g, p.hg, D.M.bIdx, mark, e, he, hi⟩
  refine ⟨⟨M, p.A.into, p.V.into, p.f, p.A.permitted, p.V.permitted, p.hf,
    p.squareT, p.squareB, D.e, hmT, hmB⟩, rfl, rfl, rfl, fun z y h => ?_⟩
  exact congrArg p.f.mapOcc (p.V.into.mapOcc_injective h)

end RawUnion
end MarkedChain85
end AEC
