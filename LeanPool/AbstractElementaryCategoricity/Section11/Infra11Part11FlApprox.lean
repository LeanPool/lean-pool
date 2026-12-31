/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlIsoOfDiag
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlMajority
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlValueDiag
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlPointMap
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlClosureReflect
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlFreshFree
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlIndepInsert
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlChoose
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlPushIndep
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:721-722
- step: approximations: for a finite c ⊆ P(V_s) with a ∈ cl(c ∪ D_s(Y)), an m-tuple (m = |c|+1) in
  V independent over D_s(V), each entry the image of a under a system isomorphism Y ≃ V fixing c.
- excerpt: aec.tex 4654 "Put m = |c| + 1, and choose an m-tuple b jointly fresh over X, all at
  label s. Every singleton marginal is p_{s^X} by Claim 11.10. Take a sufficiently long bounded
  family of approximations, inside X, for tp(b/X), as in Lemma 6.9. ... One approximating tuple
  (a_1, ..., a_m) is independent modulo D_s(X) and has, coordinate by coordinate, the required
  diagram with c in V. Since X → V is an arrow, this tuple remains independent modulo D_s(V).";
  4656 "The established working package therefore gives a system isomorphism F_i: Y ≃ V taking a to
  a_i and fixing the displayed tuple c."; 4652 "This condition is invariant under system
  isomorphisms and is therefore determined by the bounded diagram of (a, c) in Y."
- note: proved (Dec 15): the tail T is the Lemma 6.9 tail of infra_69s_exists_seq at query size ℵ₀;
  rows are the approximations of p whose value sits at label s (all but countably many, by the
  empty query); fl_choose picks j+1 of them avoiding the countable fl_majority exceptions for the
  comparison tuple c, and fl_iso_of_diag turns each diagram equality into the required pointed
  isomorphism. No new hypotheses; the closure hypothesis on the value is not needed for this
  direction.
- note: assembly (Dec 15), REPAIR OF STUB DECOMPOSITION: split into infra_11_11_fl_iso_of_diag,
  fl_majority, fl_value_diag, fl_point_map, fl_closure_reflect, fl_fresh_free, fl_indep_insert,
  fl_choose, fl_push_indep; Lemma 6.9 for an arbitrary working scheme is the existing
  infra_69s_exists_seq (Section 6), so no copy of lemma_6_9 is needed. REPAIR OF ENGLISH PROOF
  (fl_choose): the m comparison entries are chosen one at a time from approximations of tp(a/X)
  itself, each a point outside the relative closure of the earlier ones, instead of as one
  approximating tuple of a jointly fresh m-tuple b (whose existence needs Proposition 11.6 rich
  extensions, not among the hypotheses of Claim 11.11 here). INTERPRETATION: the tail is taken
  inside an eligible subclass (hT5, aec.tex 2773 "We retain the eligible-subclass hypothesis of
  Convention 5.3"), and the type and its lift are hosted at the level of X and V (p.ν = μ, q.ν = μ,
  aec.tex 2773 "All objects and extensions in a displayed type are at one eligible level, unless a
  change of level is stated").
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the
  paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). This is the Lemma 6.9 support-copy /
  majority / working-package core of the proof; it also shows the lift's value is a point (in
  P(Y_s)), a diagram property. To be split further (fresh m-tuple from Proposition 11.6 rich
  extensions; Lemma 6.9 approximation family; majority with a common index; diagram equality to
  structural iso by W.diagram_iso; independence transfer along X → V).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The scheme occurrence of a geometric element at a label (the definition of
`SchemeFace.occOf`, Claim1112, which is downstream of this node). -/
def SchemeFace.flaOcc {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L}
    (F : SchemeFace W hμ X G) (t : Finset (Fin n)) (x : (G.vertex t).carrier) :
    Occurrence K S (W.asSystem hμ X) :=
  ⟨F.vertex.symm t,
    (F.carrier (F.vertex.symm t)).symm (castCarrier (F.vertex.apply_symm_apply t).symm x)⟩

theorem fla_mk_sub {α β : Type u} (Q : β → Prop) (g : α → β) (hg : Function.Injective g)
    (h : ∀ a, Q (g a)) : #α ≤ #{b // Q b} :=
  Cardinal.mk_le_of_injective (f := fun a => (⟨g a, h a⟩ : {b // Q b}))
    (fun a b hab => hg (by injection hab))

theorem fla_cast_trans {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {r s t : Finset (Fin n)} (e1 : r = s) (e2 : s = t)
    (w : (Y.vertex r).carrier) :
    castCarrier e2 (castCarrier e1 w) = castCarrier (e1.trans e2) w := by
  subst e1; subst e2; rfl

theorem fla_cast_self {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {r : Finset (Fin n)} (e : r = r) (w : (Y.vertex r).carrier) :
    castCarrier e w = w := rfl

theorem fla_cast_inj {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {a b : Finset (Fin n)} (e : a = b)
    {x y : (Y.vertex a).carrier} (h : castCarrier e x = castCarrier e y) : x = y := by
  subst e; exact h

/-- Copied from `SchemeFace.flaOcc_castCarrier` (infra_11_12_fh_occ), to keep this file
independent of that node. -/
theorem fla_occOf_cast {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {U : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L} (F : SchemeFace W hμ U G)
    (w : S.Vertex) (t : Finset (Fin n)) (e : F.vertex w = t)
    (z : ((W.asSystem hμ U).obj w).carrier) :
    F.flaOcc t (castCarrier e (F.carrier w z)) = ⟨w, z⟩ := by
  subst e
  have key : ∀ w' (hw : w' = w) (h : F.vertex w = F.vertex w'),
      (⟨w', (F.carrier w').symm (castCarrier h (F.carrier w z))⟩ :
        Occurrence K S (W.asSystem hμ U)) = ⟨w, z⟩ := by
    rintro w' rfl h
    simp [castCarrier]
  exact key _ (F.vertex.symm_apply_apply w) _

/-- The face occurrence of a coordinate determines the coordinate. -/
theorem fla_occOf_inj {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {U : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L} (F : SchemeFace W hμ U G)
    (t : Finset (Fin n)) {x y : (G.vertex t).carrier} (h : F.flaOcc t x = F.flaOcc t y) :
    x = y := by
  simp only [SchemeFace.flaOcc, Sigma.mk.inj_iff, heq_eq_eq, true_and,
    Equiv.apply_eq_iff_eq] at h
  exact fla_cast_inj _ h

/-- A coordinate is the transported carrier image of its face occurrence. -/
theorem fla_occ_coord {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {U : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L} (F : SchemeFace W hμ U G)
    {t : Finset (Fin n)} {x : (G.vertex t).carrier} {o : Occurrence K S (W.asSystem hμ U)}
    (h : F.flaOcc t x = o) :
    ∃ e : F.vertex o.1 = t, castCarrier e (F.carrier o.1 o.2) = x := by
  subst h
  refine ⟨by simp [SchemeFace.flaOcc], fla_occOf_inj F t ?_⟩
  rw [fla_occOf_cast]

/-- A vertex map agreeing with a scheme arrow through the faces maps face occurrences to the
scheme images. -/
theorem fla_face_occ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {n : ℕ} {L : Set (Finset (Fin n))}
    {Gx Gy : GeometricSystem K n L} (Fx : SchemeFace W hμ X Gx) (Fy : SchemeFace W hν Y Gy)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (φ : ∀ t, (Gx.vertex t).carrier → (Gy.vertex t).carrier)
    (hag : ∀ v, ∃ h : Fx.vertex v = Fy.vertex v, ∀ x,
      Fy.carrier v (sf.onVertex v x) = castCarrier h (φ _ (Fx.carrier v x)))
    (t : Finset (Fin n)) (x : (Gx.vertex t).carrier) :
    Fy.flaOcc t (φ t x) = sf.mapOcc (Fx.flaOcc t x) := by
  obtain ⟨e, hx⟩ := fla_occ_coord Fx (rfl : Fx.flaOcc t x = _)
  generalize Fx.flaOcc t x = o at e hx ⊢
  subst x
  obtain ⟨w, z⟩ := o
  dsimp only at e
  subst e
  obtain ⟨hv, hz⟩ := hag w
  have h1 : φ (Fx.vertex w) (Fx.carrier w z) =
      castCarrier hv.symm (Fy.carrier w (sf.onVertex w z)) := by
    rw [hz, fla_cast_trans, fla_cast_self]
  rw [fla_cast_self, h1, fla_occOf_cast]
  rfl

theorem fla_geo_occ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {n : ℕ} {L : Set (Finset (Fin n))}
    {Gx Gy : GeometricSystem K n L} (Fx : SchemeFace W hμ X Gx) (Fy : SchemeFace W hν Y Gy)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)) (g : GeometricArrow K Gx Gy)
    (h : SchemeFacesAgree g sf Fx Fy) (t : Finset (Fin n)) (x : (Gx.vertex t).carrier) :
    Fy.flaOcc t (g.onVertex t x) = sf.mapOcc (Fx.flaOcc t x) :=
  fla_face_occ Fx Fy sf (fun t => g.onVertex t) h t x

/-- `infra_11_11_fl_iso_of_diag` read on face occurrences, for a host whose level is equal to
that of the target. -/
theorem fla_iso {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}} {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gd : GLSchemeData W D n L) {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} (Y : W.Object ν hν) (V : W.Object μ hμ)
    (hνμ : ν = μ) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem hν Y)) (ys : α → Occurrence K S (W.asSystem hμ V))
    (hα : #α < μ) (h : W.DiagramEq (X := Y) (Y := V) xs ys) :
    ∃ E : PointedSystemMap (Gd.P Y) (Gd.P V), (∀ t, Function.Bijective (E.onVertex t)) ∧
      ∀ k t y, (Gd.F Y).flaOcc t y = xs k → (Gd.F V).flaOcc t (E.onVertex t y) = ys k := by
  subst hνμ
  obtain ⟨sf, E, hb, hag, hys⟩ := infra_11_11_fl_iso_of_diag Gd Y V xs ys hα h
  refine ⟨E, hb, fun k t y hy => ?_⟩
  rw [hys k, ← hy]
  exact fla_face_occ (Gd.F Y) (Gd.F V) sf (fun t => E.onVertex t) hag t y

variable (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (S : SystemShape.{u})
  (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
  (Gd : GLSchemeData W D n L)

/-- The comparison tuples of the proof of Claim 11.11 (aec.tex 4652-4656). -/
abbrev FreeLiftApprox (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X V : W.Object μ (Tail.mem hT hμ))
    (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ V))
    (_hf : W.permitted (X := X) (Y := V) f)
    (p : TupleOver K S W (Tail.mem hT hμ) X)
    (q : TupleOver K S W (Tail.mem hT hμ) V)
    (e : p.idx ≃ q.idx) (ep : p.idx ≃ PUnit.{u+1})
    (s : Finset (Fin n)) (hs : s ∈ L)
    (geoXV : GeometricArrow K (Gd.G X) (Gd.G V)) (geoXP : GeometricArrow K (Gd.G X) (Gd.G p.host))
    (geoVQ : GeometricArrow K (Gd.G V) (Gd.G q.host)),
    p.ν = μ → q.ν = μ →
    geoXV.IsPointed (Gd.P X) (Gd.P V) → geoXP.IsPointed (Gd.P X) (Gd.P p.host) →
    geoVQ.IsPointed (Gd.P V) (Gd.P q.host) →
    General.IsTiedFree f p q e →
    SchemeFacesAgree geoXV f (Gd.F X) (Gd.F V) →
    SchemeFacesAgree geoXP p.incl (Gd.F X) (Gd.F p.host) →
    SchemeFacesAgree geoVQ q.incl (Gd.F V) (Gd.F q.host) →
    (∃ hvt : (Gd.F p.host).vertex ((p.val (ep.symm PUnit.unit)).1) = s,
      JointlyFreshIndexed geoXP (fun _ : PUnit.{u+1} => s) (fun _ => hs)
        (fun _ => castCarrier hvt
          ((Gd.F p.host).carrier ((p.val (ep.symm PUnit.unit)).1)
            ((p.val (ep.symm PUnit.unit)).2)))) →
    ∃ hvt : (Gd.F q.host).vertex ((q.val (e (ep.symm PUnit.unit))).1) = s,
      (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) ∈ (Gd.G q.host).inP s ∧
      ∀ (j : ℕ) (c : Fin j → ((Gd.G V).vertex s).carrier), (∀ l, c l ∈ (Gd.G V).inP s) →
        InClosure ((Gd.G q.host).indep s)
          (Set.range (fun l => geoVQ.onVertex s (c l)) ∪ RelativeSpan K (Gd.G q.host) s)
            (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) →
        ∃ a : Fin (j + 1) → ((Gd.G V).vertex s).carrier, Function.Injective a ∧
          (Gd.G V).IndepOver s (Set.range a) ∧
          ∀ i, ∃ E : PointedSystemMap (Gd.P q.host) (Gd.P V),
            (∀ t, Function.Bijective (E.onVertex t)) ∧
              E.onVertex s (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm
                PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) = a i ∧
            ∀ l, E.onVertex s (geoVQ.onVertex s (c l)) = c l

theorem infra_11_11_fl_approx (hpack : IsWorkingPackage W) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T,
      FreeLiftApprox K S W Gd T hT := by
  obtain ⟨T5, hT5⟩ := hT5
  obtain ⟨T, hTT5, hseq⟩ := infra_69s_exists_seq W hpack T5 hT5
  have hTe : EligibleSubclass W.eligible T :=
    ⟨fun x hx => hT5.1 (hTT5.1 hx), hTT5.2.1, hTT5.2.2⟩
  refine ⟨T, hTe, ⟨hTe.1, hTe.2.1⟩, ?_⟩
  intro μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν hXV hXP hVQ htf h5 h6 h7 hfresh
  have hμe : μ ∈ W.eligible := hTe.1 hμ
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμe
  have hpfin : Finite p.idx := Finite.of_equiv PUnit.{u+1} ep.symm
  have hqfin : Finite q.idx := Finite.of_equiv p.idx e
  have hidx : #p.idx < μ := lt_of_lt_of_le (Cardinal.mk_lt_aleph0 _) hinf
  obtain ⟨seq, -, hlen, -, hτ⟩ :=
    hseq μ hμ hμe p hpν hidx 0 (lt_of_lt_of_le Cardinal.aleph0_pos hinf)
  have hτ' : seq.τ = ℵ₀ := by rw [hτ]; simp
  have hκ : ℵ₀ < #seq.κIndex := by
    have h := hlen
    rw [hτ', Cardinal.aleph0_add_aleph0] at h
    exact h
  have hval := infra_11_11_fl_value_diag f hf p q e htf seq hlen hidx
  -- the value of p and its face coordinate
  obtain ⟨hvt, hfr⟩ := hfresh
  have hxp_occ : (Gd.F p.host).flaOcc s (castCarrier hvt ((Gd.F p.host).carrier
      ((p.val (ep.symm PUnit.unit)).1) ((p.val (ep.symm PUnit.unit)).2))) =
      p.val (ep.symm PUnit.unit) :=
    fla_occOf_cast _ _ _ hvt _
  generalize hxpdef : castCarrier hvt ((Gd.F p.host).carrier
      ((p.val (ep.symm PUnit.unit)).1) ((p.val (ep.symm PUnit.unit)).2)) = xp at hxp_occ hfr
  have hff := fun A hA =>
    infra_11_11_fl_fresh_free K hD hls0 (Gd.P X) (Gd.P p.host) geoXP hXP s hs xp hfr A hA
  -- the value of q is the image of the value of p
  obtain ⟨E0, hE0b, hE0⟩ := fla_iso Gd p.host q.host (hpν.trans hqν.symm) p.val
    (fun k => q.val (e k)) (by rw [hqν]; exact hidx) hval
  have hq_occ : (Gd.F q.host).flaOcc s (E0.onVertex s xp) = q.val (e (ep.symm PUnit.unit)) :=
    hE0 _ s xp hxp_occ
  obtain ⟨hvq, hxq⟩ := fla_occ_coord (Gd.F q.host) hq_occ
  refine ⟨hvq, ?_, ?_⟩
  · rw [hxq]
    exact infra_11_11_fl_point_map K hD hls0 _ _ E0 s xp (hff ∅ (by simp)).1
  intro j c hc hcl
  rw [hxq]
  -- rows: approximations whose value sits at label s
  have hrow : ∀ {ι : Type u} [Finite ι] (Z : ι → Occurrence K S (W.asSystem _ X))
      (i : seq.κIndex),
      W.DiagramEq (X := p.host) (Y := X) (typeJoint (p := p) Z) (seqJoint (seq.family i) Z) →
      ∃ E : PointedSystemMap (Gd.P p.host) (Gd.P X), (∀ t, Function.Bijective (E.onVertex t)) ∧
        (Gd.F X).flaOcc s (E.onVertex s xp) = seq.family i (ep.symm PUnit.unit) ∧
        ∀ (k : ι) (y : ((Gd.G X).vertex s).carrier), (Gd.F X).flaOcc s y = Z k →
          (Gd.F X).flaOcc s (E.onVertex s (geoXP.onVertex s y)) = Z k := by
    intro ι _ Z i hd
    obtain ⟨E, hEb, hE⟩ := fla_iso Gd p.host X hpν _ _
      (lt_of_lt_of_le (Cardinal.mk_lt_aleph0 _) hinf) hd
    refine ⟨E, hEb, hE (Sum.inl _) s xp hxp_occ, fun k y hy => hE (Sum.inr k) s _ ?_⟩
    rw [fla_geo_occ (Gd.F X) (Gd.F p.host) p.incl geoXP h6 s y, hy]
    rfl
  let Iset : Set seq.κIndex := {i | (Gd.F X).vertex (seq.family i (ep.symm PUnit.unit)).1 = s}
  let r : Iset → ((Gd.G X).vertex s).carrier := fun i =>
    castCarrier i.property ((Gd.F X).carrier _ (seq.family i.val (ep.symm PUnit.unit)).2)
  have hr_occ : ∀ i : Iset, (Gd.F X).flaOcc s (r i) = seq.family i.val (ep.symm PUnit.unit) :=
    fun i => fla_occOf_cast _ _ _ i.property _
  -- uncountably many rows
  have hI : ℵ₀ < #Iset := by
    have hbad0 := seq.few_exceptions
      (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem _ X)) (by simp [hτ'])
    have hnotI : ∀ i : (Isetᶜ : Set seq.κIndex), ¬ W.DiagramEq (X := p.host) (Y := X)
        (typeJoint (p := p) (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem _ X)))
        (seqJoint (seq.family i.val) PEmpty.elim) := by
      intro i hd
      obtain ⟨E, -, h1, -⟩ := hrow _ i.val hd
      obtain ⟨hv, -⟩ := fla_occ_coord _ h1
      exact i.property hv
    have hc : #(Isetᶜ : Set seq.κIndex) ≤ ℵ₀ := by
      refine le_trans (fla_mk_sub (fun x => ¬ W.DiagramEq (X := p.host) (Y := X)
        (typeJoint (p := p) (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem _ X)))
        (seqJoint (seq.family x) PEmpty.elim)) (fun i : (Isetᶜ : Set seq.κIndex) => i.val)
        Subtype.val_injective hnotI) (hbad0.trans ?_)
      simp
    by_contra hle0
    have hle := not_lt.1 hle0
    have : #seq.κIndex ≤ ℵ₀ := by
      rw [← Cardinal.mk_sum_compl Iset]
      exact (Cardinal.add_le_aleph0.2 ⟨hle, hc⟩)
    exact absurd hκ (not_lt.2 this)
  -- for a finite A, all but countably many rows are points outside cl(A ∪ D_s(X))
  have hgood : ∀ A : Set ((Gd.G X).vertex s).carrier, A.Finite → A ⊆ (Gd.G X).inP s →
      #{i : Iset // ¬ (r i ∈ (Gd.G X).inP s ∧
        ¬ InClosure ((Gd.G X).indep s) (A ∪ RelativeSpan K (Gd.G X) s) (r i))} ≤ ℵ₀ := by
    intro A hA hAP
    have := hA.to_subtype
    let ZA : A → Occurrence K S (W.asSystem _ X) := fun a => (Gd.F X).flaOcc s a.val
    have hb := seq.few_exceptions ZA (by rw [hτ']; exact Cardinal.mk_le_aleph0)
    have himp : ∀ i : Iset, ¬ (r i ∈ (Gd.G X).inP s ∧
        ¬ InClosure ((Gd.G X).indep s) (A ∪ RelativeSpan K (Gd.G X) s) (r i)) →
        ¬ W.DiagramEq (X := p.host) (Y := X) (typeJoint (p := p) ZA)
          (seqJoint (seq.family i.val) ZA) := by
      intro i hbad hd
      apply hbad
      obtain ⟨E, hEb, h1, h2⟩ := hrow ZA i.val hd
      have hEr : E.onVertex s xp = r i := fla_occOf_inj _ _ (h1.trans (hr_occ i).symm)
      have hEA : ∀ a ∈ A, E.onVertex s (geoXP.onVertex s a) = a :=
        fun a ha => fla_occOf_inj _ _ (h2 ⟨a, ha⟩ a rfl)
      obtain ⟨hP, hncl⟩ := hff A hAP
      refine ⟨hEr ▸ infra_11_11_fl_point_map K hD hls0 _ _ E s xp hP, fun hcl => hncl ?_⟩
      apply infra_11_11_fl_closure_reflect K hD hls0 _ _ E hEb s _ xp
      have himg : E.onVertex s '' (geoXP.onVertex s '' A) = A := by
        rw [Set.image_image]
        conv_rhs => rw [← Set.image_id A]
        exact Set.image_congr (fun a ha => hEA a ha)
      rw [himg, hEr]
      exact hcl
    refine le_trans (fla_mk_sub (fun x => ¬ W.DiagramEq (X := p.host) (Y := X)
      (typeJoint (p := p) ZA) (seqJoint (seq.family x) ZA)) (fun i => i.val.val)
      (fun a b h => Subtype.ext (Subtype.ext h)) (fun i => himp i.val i.property)) (hb.trans ?_)
    exact Cardinal.add_le_aleph0.2 ⟨Cardinal.mk_le_aleph0, le_rfl⟩
  -- the comparison tuple c in V and the majority bound
  let Zc : ULift.{u} (Fin j) → Occurrence K S (W.asSystem _ V) :=
    fun l => (Gd.F V).flaOcc s (c l.down)
  have hmaj := infra_11_11_fl_majority hpack f hf p q e htf seq hlen Zc
    (by rw [hτ']; exact Cardinal.mk_le_aleph0)
    (lt_of_lt_of_le (Cardinal.mk_lt_aleph0 _) hinf)
  let Bset : Set Iset := {i | ¬ W.DiagramEq (X := q.host) (Y := V)
    (General.infra612Anchored e q.incl q.val Zc)
    (seqJoint (fun j => (⟨(seq.family i.val j).1, f.onVertex (seq.family i.val j).1
      (seq.family i.val j).2⟩ : Occurrence K S (W.asSystem _ V))) Zc)}
  have hB : #Bset ≤ ℵ₀ := by
    refine le_trans (fla_mk_sub (fun x => ¬ W.DiagramEq (X := q.host) (Y := V)
      (General.infra612Anchored e q.incl q.val Zc)
      (seqJoint (fun j => (⟨(seq.family x j).1, f.onVertex (seq.family x j).1
        (seq.family x j).2⟩ : Occurrence K S (W.asSystem _ V))) Zc)) (fun b : Bset => b.val.val)
      (fun a b h => Subtype.ext (Subtype.ext h)) (fun b => b.property)) (hmaj.trans ?_)
    exact Cardinal.add_le_aleph0.2 ⟨Cardinal.mk_le_aleph0, le_rfl⟩
  obtain ⟨g, hgB, hginj, hgind⟩ :=
    infra_11_11_fl_choose K hD hls0 (Gd.P X) s r hI Bset hB hgood (j + 1)
  refine ⟨fun k => geoXV.onVertex s (r (g k)), ?_, ?_, ?_⟩
  · exact fun k1 k2 h => hginj ((geoXV.onVertex s).injective h)
  · have h := infra_11_11_fl_push_indep K hD hls0 (Gd.P X) (Gd.P V) geoXV hXV s _
      (Set.finite_range _) hgind
    rw [← Set.range_comp] at h
    exact h
  · intro k
    have hd := not_not.mp (hgB k)
    obtain ⟨E, hEb, hE⟩ := fla_iso Gd q.host V hqν _ _
      (lt_of_lt_of_le (Cardinal.mk_lt_aleph0 _) hinf) hd
    refine ⟨E, hEb, ?_, fun l => ?_⟩
    · apply fla_occOf_inj (Gd.F V) s
      rw [hE (Sum.inl (ep.symm PUnit.unit)) s (E0.onVertex s xp) hq_occ,
        fla_geo_occ (Gd.F X) (Gd.F V) f geoXV h5 s (r (g k)), hr_occ]
      rfl
    · apply fla_occOf_inj (Gd.F V) s
      rw [hE (Sum.inr ⟨l⟩) s (geoVQ.onVertex s (c l))
        (by rw [fla_geo_occ (Gd.F V) (Gd.F q.host) q.incl geoVQ h7 s (c l)]; rfl)]
      rfl

end
end AEC
