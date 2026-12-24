/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlApprox
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlFiniteChar
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlIsoClosure
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlRank

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:722-728
- step: the free lift's coordinate is independent over cl(P(V_s) ∪ D_s(Y)): finite character,
  comparison tuples, transport, rank.
- excerpt: aec.tex 4650-4656 (the contradiction argument of Claim 11.11's first assertion).
- note: proved (Dec 15) as an assembly; rests on fl_approx. Split (Dec 15), REPAIR OF STUB
  DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11
  (aec.tex 4648-4658). Assembly of fl_finite_char, fl_approx, fl_iso_closure, fl_rank.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (S : SystemShape.{u})
  (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
  (Gd : GLSchemeData W D n L)

/-- Single-label freshness of the free lift (aec.tex 4608, 4650-4656). -/
abbrev FreeLiftIndep (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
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
      ¬ InClosure ((Gd.G q.host).indep s)
        (geoVQ.onVertex s '' (Gd.G V).inP s ∪ RelativeSpan K (Gd.G q.host) s)
          (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2)))

theorem infra_11_11_fl_indep (hpack : IsWorkingPackage W) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T, FreeLiftIndep K S W Gd T hT := by
  obtain ⟨T, hTe, hT, hA⟩ := infra_11_11_fl_approx K S W Gd hpack hD hls0 hT5
  refine ⟨T, hTe, hT, ?_⟩
  intro μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨hvt, hP, hrest⟩ := hA μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν h1 h2 h3 h4
    h5 h6 h7 h8
  refine ⟨hvt, hP, fun hcl => ?_⟩
  obtain ⟨j, c, hc, hcl'⟩ := infra_11_11_fl_finite_char geoVQ s _ hcl
  obtain ⟨a, hinj, hind, hE⟩ := hrest j c hc hcl'
  refine infra_11_11_fl_rank K hD hls0 (Gd.P V) s j c a hinj hind hc (fun i => ?_)
  obtain ⟨E, hbij, hEa, hEc⟩ := hE i
  have h := infra_11_11_fl_iso_closure K hD hls0 (Gd.P q.host) (Gd.P V) E hbij s _ _ hcl'
  have heq : E.onVertex s '' Set.range (fun l => geoVQ.onVertex s (c l)) = Set.range c := by
    rw [← Set.range_comp]; exact congrArg Set.range (funext hEc)
  rw [heq, hEa] at h
  exact h

end
end AEC
