/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Limit

/-! # Small comparisons with simultaneous base and top requests -/

@[expose] public section

namespace AEC.MarkedChain85.RawUnion

universe u

open Cardinal General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {μ ν : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
  {C : MarkedChain85 W P μ I} {U : C.RawUnion} {B : W.Object μ C.eligible}
  {j : ObjectArrow U.X B} {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}

/-- Fixed-level data supplied by marking a comparison square (including one
constructed by a limit union). The last clause identifies the actual old map. -/
def Represents {hν : ν ∈ W.eligible} (L : U.OldComparison B j b)
    (p : ComparisonSquare85 hν U.incl j) : Prop :=
  L.M.μ = ν ∧ Set.range L.a.mapOcc = p.A.image ∧ Set.range L.t.mapOcc = p.V.image ∧
    ∀ z y, L.t.mapOcc z = p.V.into.mapOcc y → L.f.mapOcc z = p.f.mapOcc y

private theorem square_of_comparison (L : U.OldComparison B j b) {hν : ν ∈ W.eligible}
    (h : L.M.μ = ν) : ∃ p : ComparisonSquare85 hν U.incl j, Represents L p := by
  subst ν
  refine ⟨⟨⟨L.M.X, L.a, L.ha⟩, ⟨L.M.Y, L.t, L.ht⟩, L.M.incl, L.M.incl_arrow,
    L.f, L.hf, L.squareT, L.squareB⟩, rfl, rfl, rfl, fun z y he => ?_⟩
  exact congrArg L.f.mapOcc (L.t.mapOcc_injective he)

theorem Represents.carries {hν : ν ∈ W.eligible} {L : U.OldComparison B j b}
    {p : ComparisonSquare85 hν U.incl j} (h : Represents L p) : U.CarriesMark p b := by
  intro i
  let o := L.M.b (L.e.symm i)
  obtain ⟨y, hy⟩ := (show L.t.mapOcc o ∈ p.V.image from h.2.2.1 ▸ Set.mem_range_self o)
  refine ⟨y, hy.trans ((L.markT _).trans (congrArg U.mark (L.e.apply_symm_apply i))), ?_⟩
  exact (h.2.2.2 o y hy.symm).symm.trans ((L.markB _).trans (congrArg b (L.e.apply_symm_apply i)))

/-- Build the initial comparison in a specified stage, or extend an existing
one there. Both requested sets are measured in the union, with explicit stage
availability; the resulting comparison has no extra entries outside that stage. -/
theorem infra_85_requested_stage [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ {μ ν : Cardinal.{u}} (hν : ν ∈ W.eligible) {I : Type u} [LinearOrder I] [Nonempty I]
        {C : MarkedChain85 W P μ I} (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : ObjectArrow U.X B) (hj : W.permitted U.X B j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        ν ∈ R → μ ∈ R → ν < μ →
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) → AllDominated j hj _ b →
        ∀ (i : I) (s : Set (Occurrence K S (W.asSystem C.eligible U.X)))
          (v : Set (Occurrence K S (W.asSystem C.eligible U.Y))),
          #s ≤ ν → #v ≤ ν → s ⊆ Set.range (U.legX i).mapOcc → v ⊆ Set.range (U.legY i).mapOcc →
          ∀ old : Option (U.OldComparison B j b),
            (∀ L ∈ old, L.M.μ = ν ∧ Set.range L.t.mapOcc ⊆ v) →
            ∃ p : ComparisonSquare85 hν U.incl j, (∃ L, Represents (b := b) L p) ∧
              s ⊆ p.A.image ∧ v ⊆ p.V.image ∧ p.A.image ⊆ Set.range (U.legX i).mapOcc ∧
              p.V.image ⊆ Set.range (U.legY i).mapOcc ∧
              ∀ L ∈ old, ∀ z y, L.t.mapOcc z = p.V.into.mapOcc y → L.f.mapOcc z = p.f.mapOcc y := by
  obtain ⟨Rc, hc, cover⟩ := infra_85_small_marked_cover (P := P) hW hTA T5 hT5
  obtain ⟨Rs, hs, extend⟩ := infra_85_successor_arrow hW harr hfix hiso hTA hcompIso hElig T5 hT5
  obtain ⟨Ri, hi, embed⟩ := general_proposition_7_5_scheme_embed W hW T5 hT5
  refine ⟨_, (hc.inter hs).inter hi, ?_⟩
  rintro μ ν hν I _ _ C U B j hj b ⟨⟨hνc, hνs⟩, -⟩ ⟨⟨hμc, hμs⟩, hμi⟩ hνμ hr hb hd
    i s v hs hv hsi hvi old hold
  let D := C.pair i
  obtain ⟨N, m, hn, hA, hV⟩ := cover hν D hνc ((C.level i).symm ▸ hμc)
    (hνμ.le.trans_eq (C.level i).symm) ((U.legX i).mapOcc ⁻¹' s) ((U.legY i).mapOcc ⁻¹' v)
    ((mk_preimage_of_injective _ _ (U.legX i).mapOcc_injective).trans hs)
    ((mk_preimage_of_injective _ _ (U.legY i).mapOcc_injective).trans hv)
  let a := m.onX.comp (U.legX i)
  let t := m.onY.comp (U.legY i)
  have ha := W.comp _ _ m.onX_arrow (U.legX_arrow i)
  have ht := W.comp _ _ m.onY_arrow (U.legY_arrow i)
  have hsq : N.incl.comp t = a.comp U.incl := by
    dsimp only [t, a]
    rw [← SystemArrow.comp_assoc, m.comm, SystemArrow.comp_assoc, U.square, SystemArrow.comp_assoc]
  let e := m.markMap.trans (C.markEquiv i)
  have hmT k : t.mapOcc (N.b k) = U.mark (e k) :=
    (congrArg (U.legY i).mapOcc (m.preserves_mark k)).trans (U.preserves_mark _ _)
  have liftX : s ⊆ Set.range a.mapOcc := by
    intro o ho
    obtain ⟨x, rfl⟩ := hsi ho
    obtain ⟨z, hz⟩ := hA ho
    exact ⟨z, congrArg (U.legX i).mapOcc hz⟩
  have liftV : v ⊆ Set.range t.mapOcc := by
    intro o ho
    obtain ⟨x, rfl⟩ := hvi ho
    obtain ⟨z, hz⟩ := hV ho
    exact ⟨z, congrArg (U.legY i).mapOcc hz⟩
  have chooseF : ∃ f : ObjectArrow N.Y B, W.permitted N.Y B f ∧ N.incl.comp f = a.comp j ∧
      (∀ k, f.mapOcc (N.b k) = b (e k)) ∧
      ∀ L ∈ old, ∀ z y, L.t.mapOcc z = t.mapOcc y → L.f.mapOcc z = f.mapOcc y := by
    cases old with
    | none =>
      have hlen : #D.bIdx < D.μ := by
        have : Finite D.bIdx := Finite.of_equiv _ (D.realEq.trans (P.arity _ _)).symm
        exact (lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ D.hμ)
      let g := (U.legX i).comp j
      have hg := W.comp _ _ (U.legX_arrow i) hj
      have hm : SameGaloisType (asTuple D.incl D.incl_arrow D.b)
          (⟨μ, C.eligible, B, g, hg, D.bIdx, b ∘ C.markEquiv i⟩ : TupleOver K S W D.hμ D.X)
          (Equiv.refl _) (Equiv.refl _) := by
        obtain ⟨ρ, hρ, H, l, r, hl, hr', hbase, hval⟩ := hb
        change ObjectArrow U.Y H at l
        change ObjectArrow B H at r
        have hh : U.incl.comp l = j.comp r := SystemArrow.ext hbase
        refine ⟨ρ, hρ, H, (U.legY i).comp l, r, W.comp _ _ (U.legY_arrow i) hl, hr', ?_,
          fun k => ?_⟩
        · have h : D.incl.comp ((U.legY i).comp l) = g.comp r := by
            rw [← SystemArrow.comp_assoc, U.square, SystemArrow.comp_assoc, hh]; rfl
          exact fun v => congrArg (fun z => z.onVertex v) h
        · exact (congrArg l.mapOcc (U.preserves_mark i k)).trans (hval _)
      obtain ⟨f, hf, hfs, hfm⟩ := embed D.μ ((C.level i).symm ▸ hμi) D.hμ D.X D.Y
        (asTuple D.incl D.incl_arrow D.b) D.incl D.incl_arrow D.b rfl hlen D.dominated
        (SameGaloisType.refl _) μ C.eligible B g hg (b ∘ C.markEquiv i) (C.level i).le hm
      refine ⟨m.onY.comp f, W.comp _ _ m.onY_arrow hf, ?_, ?_, by simp⟩
      · rw [← SystemArrow.comp_assoc, m.comm, SystemArrow.comp_assoc, hfs]; rfl
      · exact fun k => (congrArg f.mapOcc (m.preserves_mark k)).trans (hfm _)
    | some L =>
      obtain ⟨hL, hLv⟩ := hold L rfl
      have happ : ∀ {κ : Cardinal.{u}} {hκ : κ ∈ W.eligible}, κ = L.M.μ →
          ∀ {X Y : W.Object κ hκ} (g : ObjectArrow X Y) (a : ObjectArrow X U.X)
            (t : ObjectArrow Y U.Y),
            W.permitted X Y g → W.permitted X U.X a → W.permitted Y U.Y t →
              g.comp t = a.comp U.incl →
            U.InOneStage (Sum.elim L.t.mapOcc t.mapOcc) → ∃ f : ObjectArrow Y B,
              W.permitted Y B f ∧ g.comp f = a.comp j ∧
              ∀ y o, t.mapOcc y = L.t.mapOcc o → f.mapOcc y = L.f.mapOcc o := by
        rintro _ _ rfl X Y
        exact extend (X := X) (Y := Y) U B j hj b L (hL ▸ hνs) hμs (hL ▸ hνμ) hr hb hd
      obtain ⟨f, hf, hfs, hov⟩ := happ (hn.trans hL.symm) N.incl a t N.incl_arrow ha ht hsq (by
        have hsrc o : ∃ z, (U.legY i).mapOcc z = L.t.mapOcc o := hvi (hLv (Set.mem_range_self o))
        refine ⟨i, Sum.elim (fun o => (hsrc o).choose) m.onY.mapOcc, ?_⟩
        rintro (o | z)
        · exact (hsrc o).choose_spec
        · rfl)
      refine ⟨f, hf, hfs, fun k => ?_, ?_⟩
      · let o := L.e.symm (e k)
        have hh : L.t.mapOcc (L.M.b o) = U.mark (e k) :=
          (L.markT o).trans (congrArg U.mark (L.e.apply_symm_apply _))
        exact (hov _ _ ((hmT k).trans hh.symm)).trans
          ((L.markB o).trans (congrArg b (L.e.apply_symm_apply _)))
      · rintro L' h z y he
        have : L = L' := Option.mem_some_iff.mp h
        subst L'
        exact (hov _ _ he.symm).symm
  obtain ⟨f, hf, hfs, hfm, hov⟩ := chooseF
  let L : U.OldComparison B j b := ⟨N, a, t, f, ha, ht, hf, hsq, hfs, e, hmT, hfm⟩
  obtain ⟨p, hp⟩ := square_of_comparison (hν := hν) L hn
  refine ⟨p, ⟨L, hp⟩, hp.2.1 ▸ liftX, hp.2.2.1 ▸ liftV, ?_, ?_, ?_⟩
  · rw [← hp.2.1]
    rintro _ ⟨z, rfl⟩
    exact Set.mem_range_self (m.onX.mapOcc z)
  · rw [← hp.2.2.1]
    rintro _ ⟨z, rfl⟩
    exact Set.mem_range_self (m.onY.mapOcc z)
  · intro l hl z y he
    obtain ⟨z', hz'⟩ := (show p.V.into.mapOcc y ∈ Set.range L.t.mapOcc from hp.2.2.1 ▸
      Set.mem_range_self y)
    exact (hov _ hl z z' (he.trans hz'.symm)).trans (hp.2.2.2 _ _ hz')

end AEC.MarkedChain85.RawUnion
