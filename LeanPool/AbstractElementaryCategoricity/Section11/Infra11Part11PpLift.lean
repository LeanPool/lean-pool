/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpLevels
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpPush
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpPresent
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpRefresh
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11TypeBridge

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-733
- step: The assertion just proved puts each new coordinate in a complementary piece over the
  preceding system.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of
  extensions. The assertion just proved puts each new coordinate in a complementary piece over the
  preceding system."
- note: proved (Dec 15). REPAIR OF STUB DECOMPOSITION (Dec 15): split into `infra_11_11_pp_present`
  and `infra_11_11_pp_push`, and takes `hD`, `hls0` (passed down from `infra_11_11_remaining`
  through `product`, `product_pos`, `pp_chain`, `pp_step`; not a new paper hypothesis). Reason:
  `hlift` gives a tied free lift `qB` whose inclusion `Y' → qB.host` is permitted, i.e. an arrow of
  Definition 11.1 (aec.tex 4280 "a witnessing partition for X extends to a witnessing partition for
  Y"), but `FreeLiftFresh` reads freshness against the named pieces and needs a piece-carrying
  `GeometricArrow`. Route: `cases qB`, `subst` its level; `pp_present` re-presents the host (pieces
  re-chosen by Lemma 11.4); `pp_push` moves the tied free lift there; `hfree` (the first assertion
  of Claim 11.11) gives freshness of its value for some extension of the pieces (Definition 11.8,
  `JointlyFreshSome`; INTERPRETATION Dec 15, see `FreeLiftFresh`); `pp_refresh` re-presents the
  host by that extension and `pp_push` moves the lift again, giving the named-piece freshness of
  `d`; the reindexing `PUnit ≃ qB.idx` is handled pointwise on the anchored lists.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_pp_lift (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (_hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (Y' : W.Object μ (Tail.mem hT hμ)) (sf' : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y'))
    (hsf' : W.permitted (X := X) (Y := Y') sf') (geo' : GeometricArrow K (Gd.G X) (Gd.G Y'))
    (hpt' : geo'.IsPointed (Gd.P X) (Gd.P Y'))
    (hface' : SchemeFacesAgree geo' sf' (Gd.F X) (Gd.F Y'))
    (s : Finset (Fin n)) (hs : s ∈ L) (a : ((Gd.G Y).vertex s).carrier)
    (hfa : JointlyFreshIndexed geo (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => a)) :
    ∃ (Y'' : W.Object μ (Tail.mem hT hμ)) (g : SystemArrow K S (W.asSystem _ Y') (W.asSystem _ Y''))
      (hg : W.permitted (X := Y') (Y := Y'') g) (geo'' : GeometricArrow K (Gd.G Y') (Gd.G Y'')),
      geo''.IsPointed (Gd.P Y') (Gd.P Y'') ∧ SchemeFacesAgree geo'' g (Gd.F Y') (Gd.F Y'') ∧
      ∃ d : ((Gd.G Y'').vertex s).carrier,
        JointlyFreshIndexed geo'' (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => d) ∧
        General.IsTiedFree sf' (asTuple sf hsf (fun _ : PUnit.{u+1} =>
          (Gd.F Y).toOccurrence (⟨s, hs, a⟩ : Coordinate (Gd.G Y))))
          (asTuple g hg (fun _ : PUnit.{u+1} => (Gd.F Y'').toOccurrence (⟨s, hs,
            d⟩ : Coordinate (Gd.G Y'')))) (Equiv.refl _) := by
  classical
  have hμe : μ ∈ W.eligible := Tail.mem hT hμ
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμe
  have hone : #PUnit.{u+1} < μ := (by simp : #(PUnit.{u + 1}) < ℵ₀).trans_le hinf
  -- the fresh singleton of a, as a tuple over X
  -- Theorem 6.10: its tied free lift along sf' (same level)
  obtain ⟨qB, eB, hqν, htf⟩ := hlift μ hμ hμe sf' hsf'
    (asTuple sf hsf (fun _ : PUnit.{u+1} => (Gd.F Y).toOccurrence (⟨s, hs,
      a⟩ : Coordinate (Gd.G Y)))) rfl hone
  obtain ⟨ν, hν, host, incl, hincl, idx, val⟩ := qB
  change ν = μ at hqν
  subst ν
  have hidx : #idx < μ := by rw [← Cardinal.mk_congr eB]; exact hone
  -- re-present the host so that Y' → host carries the named pieces (Lemma 11.4)
  obtain ⟨H', k, hk, geo'', hpt'', hface''⟩ :=
    infra_11_11_pp_present K S W Gd hD hls0 μ hμe Y' host incl hincl
  -- the tied free lift moved to the re-presented host
  have htf' := infra_11_11_pp_push (q := ⟨μ, hν, host, incl, hincl, idx, val⟩) H' k hk le_rfl
    hidx htf
  -- the fresh singleton is fresh in its own presentation
  have hcc : ∀ {r t : Finset (Fin n)} (h : r = t) (h' : t = r) (x : ((Gd.G Y).vertex r).carrier),
      castCarrier h' (castCarrier h x) = x := by
    intro r t h h' x
    subst h
    rfl
  -- the first assertion of Claim 11.11: the free lift is fresh over Y'
  obtain ⟨hvt, hsome⟩ := hfree μ hμ X Y' sf' hsf' _
    ⟨μ, hν, H', SystemArrow.comp incl k, W.comp _ _ hincl hk, idx,
      fun i => ⟨(val i).1, k.onVertex (val i).1 (val i).2⟩⟩ eB (Equiv.refl _) s hs geo' geo geo''
        rfl rfl
    hpt' hpt hpt'' htf' hface' hface hface'' ⟨(Gd.F Y).vertex.apply_symm_apply s, by
      refine cast (congrArg (JointlyFreshIndexed geo (fun _ : PUnit.{u+1} => s) (fun _ => hs))
        (funext fun _ => ?_)) hfa
      change a = castCarrier _ ((Gd.F Y).carrier ((Gd.F Y).vertex.symm s)
        (((Gd.F Y).carrier ((Gd.F Y).vertex.symm s)).symm (castCarrier _ a)))
      rw [Equiv.apply_symm_apply ((Gd.F Y).carrier ((Gd.F Y).vertex.symm s))]
      exact (hcc _ _ a).symm⟩
  -- its value as a coordinate d of the new host
  have hocc : ∀ (o : Occurrence K S (W.asSystem hμe H')) (h : (Gd.F H').vertex o.1 = s),
      (Gd.F H').toOccurrence (⟨s, hs, castCarrier h ((Gd.F H').carrier o.1 o.2)⟩ :
        Coordinate (Gd.G H')) = o := by
    rintro ⟨v, x⟩ h
    subst h
    have key : ∀ (w : S.Vertex) (q : (Gd.F H').vertex v = (Gd.F H').vertex w), w = v →
        HEq (((Gd.F H').carrier w).symm (castCarrier q ((Gd.F H').carrier v x))) x := by
      intro w q hw
      subst hw
      exact heq_of_eq (((Gd.F H').carrier w).symm_apply_apply x)
    exact Sigma.ext ((Gd.F H').vertex.symm_apply_apply v)
      (key _ _ ((Gd.F H').vertex.symm_apply_apply v))
  -- re-present H' by the extension of the pieces in which the value is fresh (Definition 11.8)
  obtain ⟨Y1, k1, hk1, geo1, φ1, hpt1, hface1, hag1, hfr1⟩ :=
    infra_11_11_pp_refresh K S W Gd μ hμe Y' H' (SystemArrow.comp incl k) geo'' hpt'' hface''
      _ _ _ hsome
  have htf'' := infra_11_11_pp_push (q := ⟨μ, hν, H', SystemArrow.comp incl k,
    W.comp _ _ hincl hk, idx, fun i => ⟨(val i).1, k.onVertex (val i).1 (val i).2⟩⟩) Y1 k1 hk1
    le_rfl hidx htf'
  refine ⟨Y1, SystemArrow.comp (SystemArrow.comp incl k) k1,
    W.comp _ _ (W.comp _ _ hincl hk) hk1, geo1, hpt1, hface1, _, hfr1, ?_⟩
  -- the tied free lift, reindexed along PUnit ≃ idx pointwise on the anchored lists
  intro seq ι Z Z0 h1 h2 h3 hmove
  have hd := htf'' seq Z Z0 h1 h2 h3 hmove
  have key : W.DiagramEq (X := Y) (Y := Y1) (typeJoint (p := asTuple sf hsf (fun _ : PUnit.{u+1} =>
        (Gd.F Y).toOccurrence (⟨s, hs, a⟩ : Coordinate (Gd.G Y)))) Z0)
      (General.infra612Anchored eB (SystemArrow.comp (SystemArrow.comp incl k) k1)
        (fun i => ⟨(val i).1, k1.onVertex (val i).1 (k.onVertex (val i).1 (val i).2)⟩) Z) := hd
  have heq : General.infra612Anchored (Equiv.refl PUnit.{u+1})
      (SystemArrow.comp (SystemArrow.comp incl k) k1)
      (fun _ : PUnit.{u+1} => (Gd.F Y1).toOccurrence (⟨s, hs, φ1 s (castCarrier hvt
        ((Gd.F H').carrier (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')).1 (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')).2))⟩ : Coordinate (Gd.G Y1))) Z =
      General.infra612Anchored eB (SystemArrow.comp (SystemArrow.comp incl k) k1)
        (fun i => ⟨(val i).1, k1.onVertex (val i).1 (k.onVertex (val i).1 (val i).2)⟩) Z := by
    funext t
    rcases t with i | j
    · cases i
      have hm := infra_11_11_occ_map (Gd.F H') (Gd.F Y1) k1 φ1 hag1 ⟨s, hs, castCarrier hvt
        ((Gd.F H').carrier (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')).1 (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')).2)⟩
      have ho := hocc (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')) hvt
      exact hm.symm.trans (congrArg (fun o' : Occurrence K S (W.asSystem hμe H') =>
        (⟨o'.1, k1.onVertex o'.1 o'.2⟩ : Occurrence K S (W.asSystem hμe Y1))) ho)
    · rfl
  rw [← heq] at key
  exact key

end
end AEC
