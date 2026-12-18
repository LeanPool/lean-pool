/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part3Zero

/-!
# The zero cube of a one-vertex scheme with distinguished data

Only the shape changes: the empty face carries the original model and its identity edge.
In particular there is no replacement of the objects, the names, or the prescribed types
by isomorphic representatives.
-/

@[expose] public section

namespace AEC.NamedZero

universe u

open FirstOrder Cardinal
open ZeroCube (u0 v0 liftSys liftArr dropArr liftOcc)

variable {K : AbstractElementaryClass.{u}}
  {X Y : SystemObject K oneVertexShape}

/-- Read an occurrence from the zero-cube shape as a single-vertex occurrence. -/
def dropOcc (x : Occurrence K (cubeShape 0) (liftSys X)) : Occurrence K oneVertexShape X :=
  ⟨u0, x.2⟩


@[simp] theorem lift_dropOcc (x : Occurrence K (cubeShape 0) (liftSys X)) :
    liftOcc (dropOcc x) = x := by
  apply Sigma.ext (Subsingleton.elim _ _)
  rfl

private theorem dropOcc_injective : Function.Injective (dropOcc (X := X)) :=
  Function.LeftInverse.injective lift_dropOcc

private theorem drop_mapOcc (f : SystemArrow K _ (liftSys X) (liftSys Y))
    (x : Occurrence K _ (liftSys X)) :
    dropOcc (f.mapOcc x) = (dropArr f).mapOcc (dropOcc x) := by
  exact congrArg (Sigma.mk u0) (DFunLike.congr_fun (ZeroCube.onVertex_eq f x.1 v0) x.2)

theorem bijective_iff (f : SystemArrow K _ (liftSys X) (liftSys Y)) :
    (∀ v, Function.Bijective ((dropArr f).onVertex v)) ↔ ∀ v, Function.Bijective (f.onVertex v) :=
  ⟨fun h v => (ZeroCube.onVertex_eq f v0 v) ▸ h u0, fun h _ => h v0⟩

/-- Transport the single-vertex term template to the zero-cube shape. -/
def template (F : TermTemplate K oneVertexShape) : TermTemplate K (cubeShape 0) where
  present I := liftSys (F.present I)
  onOrder f := liftArr (F.onOrder f)
  onOrder_id := fun {_} _ _ _ => F.onOrder_id u0
  onOrder_comp := fun {_ _ _} _ _ _ _ _ _ f g _ => F.onOrder_comp f g u0

variable (W : WorkingScheme K oneVertexShape)

/-- In cube coordinates the original diagram relation reads the underlying occurrences,
and the original arrow and isomorphism predicates read the component at the empty face. -/
def scheme : WorkingScheme K (cubeShape 0) where
  eligible := W.eligible
  eligible_unbounded := W.eligible_unbounded
  eligible_infinite := W.eligible_infinite
  Object := W.Object
  asSystem := fun hμ A => liftSys (W.asSystem hμ A)
  vertex_card := fun hμ A _ => W.vertex_card hμ A u0
  template := template W.template
  permitted := fun A B f => W.permitted A B (dropArr f)
  IsStructIso := fun A B f => W.IsStructIso A B (dropArr f)
  isStructIso_bijective A B f h := (bijective_iff f).mp (W.isStructIso_bijective A B _ h)
  isStructIso_refl A := W.isStructIso_refl A
  structural_iso A B f := W.structural_iso A B (dropArr f)
  comp f g := W.comp (dropArr f) (dropArr g)
  coherent xy xz yz hxz hyz hs :=
    W.coherent (dropArr xy) (dropArr xz) (dropArr yz) hxz hyz (fun _ => hs v0)
  DiagramEq A B xs ys := W.DiagramEq A B (fun i => dropOcc (xs i)) (fun i => dropOcc (ys i))
  diagram_refl A xs := W.diagram_refl A _
  diagram_symm A B xs ys := W.diagram_symm A B _ _
  diagram_trans A B C xs ys zs := W.diagram_trans A B C _ _ _
  diagram_empty A B := by
    convert W.diagram_empty A B using 1 <;> exact funext fun i => i.elim
  diagram_preserved := by
    intro α μ ν hμ hν A B f hf xs hα hβ
    exact (congrArg (W.DiagramEq A B _) (funext fun i => (drop_mapOcc f (xs i)).symm)).mp
      (W.diagram_preserved A B (dropArr f) hf _ hα hβ)
  diagram_reindex A B e xs ys := W.diagram_reindex A B e _ _
  diagram_restrict := by
    intro α β μ ν hμ hν A B xs ys us vs h
    apply W.diagram_restrict A B _ _ _ _
    convert h using 1 <;> (funext i; cases i <;> rfl)
  diagram_iso := by
    intro α μ hμ A B xs ys hb
    rw [W.diagram_iso _ _ _ _ hb]
    constructor
    · rintro ⟨g, hg, hm⟩
      exact ⟨liftArr g, hg, fun i => dropOcc_injective (hm i)⟩
    · rintro ⟨f, hf, hm⟩
      exact ⟨dropArr f, hf, fun i => (congrArg dropOcc (hm i)).trans (drop_mapOcc f _)⟩
  diagram_count_bound := by
    intro α
    obtain ⟨b, hb⟩ := W.diagram_count_bound α
    exact ⟨b, fun μ hμ A xs => hb μ hμ A (fun i j => dropOcc (xs i j))⟩

variable {W}

theorem permitted_lift {μ ν} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    {f : SystemArrow K _ (W.asSystem hμ A) (W.asSystem hν B)} (hf : W.permitted A B f) :
    (scheme W).permitted A B (liftArr f) := hf

private theorem core (hw : IsWorkingPackageCore W) : IsWorkingPackageCore (scheme W) := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro μ hμ I _ _ A le permitted id comp cov
    let g i j h := dropArr (le i j h)
    have hg i j k hij hjk : (g i j hij).comp (g j k hjk) = g i k (hij.trans hjk) :=
      congrArg dropArr (comp i j k hij hjk)
    obtain ⟨U, inc, hp, hc, onto, univ⟩ := hw.1.union hμ I A g permitted
      (fun i => congrArg dropArr (id i)) hg (fun _ => cov v0)
    refine ⟨U, fun i => liftArr (inc i), fun i => permitted_lift (hp i), ?_,
      fun _ => onto u0, ?_⟩
    · intro i j h
      rw [← ZeroCube.lift_drop (le i j h)]
      exact congrArg liftArr (hc i j h)
    · intro ν hν B z hz cocone hle
      obtain ⟨f, hf, he⟩ := univ hν B (fun i => dropArr (z i)) hz
        (fun i j h => congrArg dropArr (cocone i j h)) hle
      exact ⟨liftArr f, permitted_lift hf, fun i =>
        (congrArg liftArr (he i)).trans (ZeroCube.lift_drop _)⟩
  · intro μ ν hμ hν A ι xs hνμ hb
    obtain ⟨B, f, hf, cov⟩ := hw.2.1.downward hμ hν A ι (fun i => dropOcc (xs i)) hνμ hb
    refine ⟨B, liftArr f, permitted_lift hf, fun i => ?_⟩
    obtain ⟨y, hy⟩ := cov i
    exact ⟨liftOcc y, dropOcc_injective hy⟩
  · intro μ ν hμ hν α β A B xs base ext ha hb he hd
    obtain ⟨C, f, zs, hf, hz, hD⟩ := hw.2.2.1.saturated A B
      (fun i => dropOcc (xs i)) (fun i => dropOcc (base i)) (fun i => dropOcc (ext i))
      ha hb (fun i => congrArg dropOcc (he i)) hd
    exact ⟨C, liftArr f, fun i => liftOcc (zs i), permitted_lift hf,
      fun i => dropOcc_injective (hz i), hD⟩
  · intro μ hμ A B f α xs hb mono cover diag
    apply hw.2.2.2.exhaustion A B (dropArr f) (fun n i => dropOcc (xs n i)) hb
    · intro n
      obtain ⟨j, hj⟩ := mono n
      exact ⟨j, fun i => congrArg dropOcc (hj i)⟩
    · intro o
      obtain ⟨n, i, hi⟩ := cover (liftOcc o)
      exact ⟨n, i, congrArg dropOcc hi⟩
    · intro n
      exact (congrArg (W.DiagramEq A B _) (funext fun i => drop_mapOcc f (xs n i))).mp (diag n)

/-- Carry the finite-support realization to the transported zero-cube template. -/
def finiteSupport {F : TermTemplate K oneVertexShape} (fs : F.FiniteSupport) :
    (template F).FiniteSupport where
  Lab _ := fs.Lab u0
  arity _ := fs.arity u0
  realize _ := fs.realize u0
  realize_surjective _ := fs.realize_surjective u0
  realize_map f _ := fs.realize_map f u0
  pattern_vertex _ := fs.pattern_vertex u0
  pattern_edge := by
    intro I _ _ _ _ _ a b p p' q q' hp hp' hq hq' pat
    -- Across the added identity edge this is just the vertex equality pattern of two terms.
    let t : Fin 2 → SupportTerm (fs.Lab u0) (fs.arity u0) I :=
      fun i => if i = 0 then ⟨a, p, hp⟩ else ⟨b, q, hq⟩
    let s : Fin 2 → SupportTerm (fs.Lab u0) (fs.arity u0) I :=
      fun i => if i = 0 then ⟨a, p', hp'⟩ else ⟨b, q', hq'⟩
    have lab (i) : (t i).label = (s i).label := by fin_cases i <;> simp [t, s]
    have eq (i j) (x : Fin (fs.arity u0 (t i).label)) (y : Fin (fs.arity u0 (t j).label)) :
        (t i).pos x = (t j).pos y ↔
          (s i).pos (Fin.cast (congrArg _ (lab i)) x) = (s j).pos (Fin.cast (congrArg _ (lab j))
            y) := by
      fin_cases i <;> fin_cases j
      · simp [t, s, hp.injective.eq_iff, hp'.injective.eq_iff]
      · simpa [t, s] using (pat x y).1
      · simpa [t, s, eq_comm] using (pat y x).1
      · simp [t, s, hq.injective.eq_iff, hq'.injective.eq_iff]
    have lt (i j) (x : Fin (fs.arity u0 (t i).label)) (y : Fin (fs.arity u0 (t j).label)) :
        (t i).pos x < (t j).pos y ↔
          (s i).pos (Fin.cast (congrArg _ (lab i)) x) < (s j).pos (Fin.cast (congrArg _ (lab j))
            y) := by
      fin_cases i <;> fin_cases j
      · simp [t, s, hp.lt_iff_lt, hp'.lt_iff_lt]
      · simpa [t, s] using (pat x y).2.1
      · simpa [t, s] using (pat y x).2.2
      · simp [t, s, hq.lt_iff_lt, hq'.lt_iff_lt]
    change (fs.realize u0 ⟨a, p, hp⟩ = fs.realize u0 ⟨b, q, hq⟩ ↔
      fs.realize u0 ⟨a, p', hp'⟩ = fs.realize u0 ⟨b, q', hq'⟩)
    simpa [t, s] using (fs.pattern_vertex u0 t s lab eq lt).1 0 1

theorem package (hw : IsWorkingPackage W) : IsWorkingPackage (scheme W) := by
  obtain ⟨N⟩ := hw.presentations.exists_data
  apply isWorkingPackage_of_core (core hw.core)
  refine ⟨⟨finiteSupport N.fs⟩, finiteSupport N.fs, N.pres,
    fun hμ I _ _ _ hI _ => N.e hμ I hI u0, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ g
    obtain ⟨f, hf, he⟩ := N.arrow hμ hν I J hI hJ g
    exact ⟨liftArr f, permitted_lift hf, fun _ => he u0⟩
  · intro μ hμ A
    obtain ⟨I, lo, wf, ne, hI, f, hf⟩ := N.onto hμ A
    exact ⟨I, lo, wf, ne, hI, liftArr f, hf⟩
  · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ α ha hb v t U ht ρ
    exact N.natural hμ hν I J hI hJ ha hb (fun _ => u0) t U ht ρ

/-- Every input data position keeps its label and names the same element at `∅`. -/
def marks (DD : DistinguishedData W) : DistinguishedData (scheme W) where
  Label := DD.Label
  idx := DD.idx
  lab := DD.lab
  dat A i := liftOcc (DD.dat A i)

/-- Equip the zero cube with the chosen named distinguished occurrences. -/
def cube (DD : DistinguishedData W) : CubeScheme K 0 where
  W := scheme W
  markData := marks DD
  edge_refl := by intros; rfl
  edge_trans := by intros; rfl

theorem arrows {DD : DistinguishedData W} (ha : Section8Arrows W DD) :
    Section8Arrows (scheme W) (marks DD) := by
  intro μ ν hμ hν A B f
  have pres : DD.Preserves (dropArr f) ↔ (marks DD).Preserves f := by
    constructor <;> rintro ⟨e, he⟩ <;> refine ⟨e, fun i => ⟨(he i).1, ?_⟩⟩
    · exact dropOcc_injective ((drop_mapOcc f _).trans (he i).2)
    · exact (drop_mapOcc f _).symm.trans (congrArg dropOcc (he i).2)
  exact (ha A B (dropArr f)).trans
    ⟨fun h => ⟨f.onVertex_strong, pres.mp h.2⟩,
      fun h => ⟨(dropArr f).onVertex_strong, pres.mpr h.2⟩⟩

theorem componentwiseIso (hi : ComponentwiseIso W) : ComponentwiseIso (scheme W) := by
  intro μ hμ A B f
  exact (hi A B (dropArr f)).trans (and_congr_right fun _ => bijective_iff f)

/-- Transport the natural presentation from the one-vertex scheme to the zero cube. -/
def naturalPresentation {fs : W.template.FiniteSupport}
    {Adm : ∀ (I : Type u) [LinearOrder I], Prop} (N : General.NaturalPresentation W fs Adm) :
    General.NaturalPresentation (scheme W) (finiteSupport fs) Adm where
  adm_mono := N.adm_mono
  adm_padded := N.adm_padded
  pres := N.pres
  e hμ I _ _ _ hI _ := N.e hμ I hI u0
  e_edge := by intros; rfl
  arrow := by
    intro μ ν hμ hν I J _ _ _ _ _ _ g hI hJ
    obtain ⟨f, hf, he⟩ := N.arrow hμ hν I J g hI hJ
    exact ⟨liftArr f, permitted_lift hf, fun _ => he u0⟩
  natural := by
    intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ α ha hb v t U ht ρ
    exact N.natural hμ hν I J hI hJ ha hb (fun _ => u0) t U ht ρ

theorem ddFixed {DD : DistinguishedData W} (hd : DDFixedPres W DD) :
    DDFixedPres (scheme W) (marks DD) := by
  obtain ⟨fs, N, ft, l, hl, h⟩ := hd
  let ft' : FixedTerms (finiteSupport fs) := ⟨ft.ι, fun _ => v0, ft.lab0, ft.arity0⟩
  refine ⟨finiteSupport fs, naturalPresentation N, ft', l, hl, ?_⟩
  intro μ hμ I _ _ _ hI
  obtain ⟨σ, hσ⟩ := h hμ I hI
  exact ⟨σ, fun i => ⟨(hσ i).1, congrArg liftOcc (hσ i).2⟩⟩

theorem isMarked (DD : DistinguishedData W) (hw : IsWorkingPackage W)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (hwork : ∀ μ ∈ W.eligible, IsWorkingLevel μ) (ha : Section8Arrows W DD)
    (hi : ComponentwiseIso W) (hel : EligibleSubclass W.eligible W.eligible)
    (hd : DDFixedPres W DD) : (cube DD).IsMarked :=
  ⟨package hw, hne, hwork, arrows ha, componentwiseIso hi, hel, ddFixed hd⟩

variable {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
  {A : W.Object μ hμ} {B : W.Object ν hν}

/-- Read an actual tuple on the empty face, without changing its host or index. -/
def liftTuple (t : TupleOver K _ W hμ A) : TupleOver K _ (scheme W) hμ A where
  ν := t.ν
  hν := t.hν
  host := t.host
  incl := liftArr t.incl
  incl_arrow := permitted_lift t.incl_arrow
  idx := t.idx
  val i := liftOcc (t.val i)

theorem lift_same {t q : TupleOver K _ W hμ A} {ι : Type u}
    {e : t.idx ≃ ι} {d : q.idx ≃ ι} (h : SameGaloisType t q e d) :
    SameGaloisType (liftTuple t) (liftTuple q) e d := by
  obtain ⟨ρ, hρ, top, f, g, hf, hg, comm, val⟩ := h
  exact ⟨ρ, hρ, top, liftArr f, liftArr g, permitted_lift hf, permitted_lift hg,
    fun _ => comm u0, fun i => congrArg liftOcc (val i)⟩

private theorem drop_seq {α β : Type u} (xs : α → Occurrence K _ (liftSys X))
    (ys : β → Occurrence K _ (liftSys X)) :
    (fun k => dropOcc (seqJoint xs ys k)) = seqJoint (fun i => dropOcc (xs i))
      (fun j => dropOcc (ys j)) := by funext k; cases k <;> rfl

private theorem drop_type (t : TupleOver K _ W hμ A) {ι : Type u}
    (Z : ι → Occurrence K _ ((scheme W).asSystem hμ A)) :
    (fun k => dropOcc (typeJoint (p := liftTuple t) Z k)) =
      typeJoint (p := t) (fun j => dropOcc (Z j)) := by funext k; cases k <;> rfl

private theorem drop_anchored (q : TupleOver K _ W hν B) {α ι : Type u} (e : α ≃ q.idx)
    (Z : ι → Occurrence K _ ((scheme W).asSystem hν B)) :
    (fun k => dropOcc (General.infra612Anchored e (liftTuple q).incl (liftTuple q).val Z k)) =
      General.infra612Anchored e q.incl q.val (fun j => dropOcc (Z j)) := by
  funext k; cases k <;> rfl

private theorem approximation_iff (t : TupleOver K _ W hμ A) {ι : Type u}
    (xs : t.idx → Occurrence K _ ((scheme W).asSystem hμ A))
    (Z : ι → Occurrence K _ ((scheme W).asSystem hμ A)) :
    (scheme W).DiagramEq t.host A (typeJoint (p := liftTuple t) Z) (seqJoint xs Z) ↔
      W.DiagramEq t.host A (typeJoint (p := t) (fun j => dropOcc (Z j)))
        (seqJoint (fun i => dropOcc (xs i)) (fun j => dropOcc (Z j))) :=
  (congrArg₂ (W.DiagramEq t.host A) (drop_type t Z) (drop_seq xs Z)).to_iff

private theorem lift_free {p : TupleOver K _ W hμ A} {q : TupleOver K _ W hν B}
    {f : SystemArrow K _ (W.asSystem hμ A) (W.asSystem hν B)} {hf : W.permitted A B f}
    {e : p.idx ≃ q.idx} (h : IsFreeLift p q f hf e) :
    IsFreeLift (liftTuple p) (liftTuple q) (liftArr f) (permitted_lift hf) e := by
  obtain ⟨hs, I, maj⟩ := h
  refine ⟨lift_same hs, ⟨I.τ, I.κIndex, fun i j => liftOcc (I.family i j), I.concat_bounded,
    ?_⟩, ?_⟩
  · intro ι Z hι
    apply le_trans _ (I.few_exceptions (fun j => dropOcc (Z j)) hι)
    exact mk_subtype_mono fun i => mt (approximation_iff p (fun j => liftOcc (I.family i j)) Z).mpr
  · intro ι Z hι
    obtain ⟨Z0, xs, hm⟩ := maj (fun j => dropOcc (Z j)) hι
    refine ⟨fun j => liftOcc (Z0 j), fun k => liftOcc (xs k), ?_⟩
    apply le_trans _ hm
    apply mk_subtype_mono
    intro i
    exact mt (congrArg (fun y => W.DiagramEq A q.host y xs)
      (drop_seq (fun j => liftOcc (I.family i j)) (fun j => liftOcc (Z0 j)))).mpr

/-- The given stationary prescription, read in the cube coordinates. -/
def prescription (p : StationaryPrescription K _ W) : StationaryPrescription K _ (scheme W) where
  n := p.n
  assign hμ A := liftTuple (p.assign hμ A)
  arity := p.arity
  assign_level := p.assign_level
  along := by
    intro μ ν hμ hν A B f hf
    obtain ⟨g, rfl⟩ : ∃ g, liftArr g = f := ⟨_, ZeroCube.lift_drop f⟩
    obtain ⟨e, he⟩ := p.along g hf
    exact ⟨e, lift_free he⟩

private theorem lift_tied {p : TupleOver K _ W hμ A} {q : TupleOver K _ W hν B}
    {f : SystemArrow K _ (W.asSystem hμ A) (W.asSystem hν B)} {e : p.idx ≃ q.idx}
    (h : General.IsTiedFreeMixed f p q e) :
    General.IsTiedFreeMixed (liftArr f) (liftTuple p) (liftTuple q) e := by
  intro seq ι Z Z0 hlen hι hsmall move
  let seq' : ApproximationSequence p :=
    { τ := seq.τ
      κIndex := seq.κIndex
      family i j := dropOcc (seq.family i j)
      concat_bounded := seq.concat_bounded
      few_exceptions := by
        intro β T ht
        apply le_trans _ (seq.few_exceptions (fun j => liftOcc (T j)) ht)
        exact mk_subtype_mono fun i => mt (approximation_iff p (seq.family i) (fun j =>
          liftOcc (T j))).mp }
  have move' : General.infra78IsMoveMixed f seq' (fun j => dropOcc (Z j))
      (fun j => dropOcc (Z0 j)) := by
    intro i
    exact (congrArg₂ (W.DiagramEq A B) (drop_seq (seq.family i) Z0)
      (drop_seq (fun j => (liftArr f).mapOcc (seq.family i j)) Z)).mp (move i)
  exact (congrArg₂ (W.DiagramEq p.host q.host) (drop_type p Z0) (drop_anchored q e Z)).mpr
    (h seq' (fun j => dropOcc (Z j)) (fun j => dropOcc (Z0 j)) hlen hι hsmall move')

theorem tied {p : StationaryPrescription K _ W} (h : p.TiedAlongGeneral) :
    (prescription p).TiedAlongGeneral := by
  intro μ ν hμ hν A B f hf
  obtain ⟨g, rfl⟩ : ∃ g, liftArr g = f := ⟨_, ZeroCube.lift_drop f⟩
  obtain ⟨hs, ht⟩ := h A B g hf
  exact ⟨lift_same hs, lift_tied ht⟩

/-- The projection forgets only the identity edge. -/
def root (DD : DistinguishedData W) : CubeScheme.AtZero (cube DD) W where
  vmap _ := v0
  levels h := h
  obj A := A
  iso _ _ := Language.Equiv.refl K.τ _
  arr _ _ f _ := dropArr f
  arr_permitted _ _ _ h := h
  arr_comm := by intros; rfl
  eligible := rfl
  objects _ _ := Function.bijective_id
  comparison := by intro μ ν hμ hν A B α xs ys _ _; exact Iff.rfl
  full _ _ g hg := ⟨liftArr g, permitted_lift hg, ZeroCube.drop_lift g⟩

theorem lifts (DD : DistinguishedData W) (p : StationaryPrescription K _ W) :
    (root DD).toSchemeProjection.LiftsPrescription (prescription p) p := by
  refine ⟨rfl, fun μ hμ A => ?_⟩
  let t := p.assign hμ A
  let retained : (root DD).toSchemeProjection.RetainedOver hμ A :=
    ⟨t.ν, t.hν, t.host, liftArr t.incl, permitted_lift t.incl_arrow, t.idx, t.val⟩
  refine ⟨retained, p.arity hμ A, p.assign_level hμ A, ?_, ?_⟩
  · change SameGaloisType (liftTuple t) (liftTuple t)
      ((p.arity hμ A).trans (p.arity hμ A).symm) (Equiv.refl _)
    rw [Equiv.self_trans_symm]
    exact SameGaloisType.refl _
  · change SameGaloisType t t (((p.arity hμ A).trans (Equiv.refl _)).trans (p.arity hμ A).symm) _
    rw [Equiv.trans_refl, Equiv.self_trans_symm]
    exact SameGaloisType.refl _

theorem iterated (DD : DistinguishedData W) (p : StationaryPrescription K _ W)
    (hp : p.TiedAlongGeneral) : CubeScheme.IteratedIncrement W p 0 (cube DD) (prescription p) := by
  have ht : (prescription p).TiedAlongGeneral := tied hp
  exact .zero (root DD) (lifts DD p) (fun A B f hf _ => (ht A B f hf).1) ht

end AEC.NamedZero
