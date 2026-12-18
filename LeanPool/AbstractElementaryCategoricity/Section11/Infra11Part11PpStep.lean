/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpChainDef
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpLevels
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpLift
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpFreshExtend
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpProdExtend

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-734
- step: one link of the chain: a tied free lift of the next singleton type to the preceding
  extension, fresh over it, extends the jointly fresh tuple and the tied product.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of
  extensions. The assertion just proved puts each new coordinate in a complementary piece over the
  preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X."
- note: assembly (REPAIR OF STUB DECOMPOSITION, Dec 14: split into infra_11_11_pp_lift,
  infra_11_11_pp_fresh_extend, infra_11_11_pp_prod_extend); composite geometric arrow
  geo'.compArrow geo''. Original route: `hlift` (Theorem 6.10 at the level) gives the tied free
  lift `y` of the singleton type of `b (last k)` along `sf' : X → Y'`; `hfree` (the first assertion
  of Claim 11.11) makes it fresh over `Y'`; `infra_11_10_tb_fresh_stack` stacks the pieces;
  `IsProductTied` holds with `x` the old tuple and `y` the lift.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_pp_step (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (k : ℕ) (labs : Fin (k + 1) → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (hfr : JointlyFreshIndexed geo labs hlabs b)
    (hprev : infra1111PpChain K S W Gd X Y sf hsf k (fun i => labs i.castSucc)
      (fun i => hlabs i.castSucc) (fun i => b i.castSucc)) :
    infra1111PpChain K S W Gd X Y sf hsf (k + 1) labs hlabs b := by
  obtain ⟨Y', sf', hsf', geo', hpt', hface', c, hc, hprodc⟩ := hprev
  have hinj1 : Function.Injective (fun _ : PUnit.{u+1} => Fin.last k) :=
    fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨Y'', g, hg, geo'', hpt'', hface'', d, hd, hl⟩ :=
    infra_11_11_pp_lift K S W hpack Gd hD hls0 T hT hfree hlift μ hμ X Y sf hsf geo hpt hface Y'
      sf' hsf'
      geo' hpt' hface' (labs (Fin.last k)) (hlabs _) (b (Fin.last k))
      (hfr.comp (fun _ : PUnit.{u+1} => Fin.last k) hinj1)
  refine ⟨Y'', SystemArrow.comp sf' g, W.comp sf' g hsf' hg, geo'.compArrow geo'', fun t => ?_,
    fun v => ?_, Fin.lastCases (motive := fun i => ((Gd.G Y'').vertex (labs i)).carrier) d
      (fun i => geo''.onVertex (labs (Fin.castSucc i)) (c i)), ?_, ?_⟩
  · rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, hpt' t, hpt'' t]
  · obtain ⟨h1', e1'⟩ := hface' v
    obtain ⟨h2', e2'⟩ := hface'' v
    refine ⟨h1'.trans h2', fun x => ?_⟩
    change (Gd.F Y'').carrier v (g.onVertex v (sf'.onVertex v x)) = _
    rw [e2', e1', GeometricArrow.onVertex_castCarrier, castCarrier_trans,
      GeometricArrow.compArrow_onVertex]
    rfl
  · exact infra_11_11_pp_fresh_extend geo' geo'' (geo'.compArrow geo'')
      (fun t => (GeometricArrow.compArrow_onVertex geo' geo'' t).symm) k labs hlabs c d hc hd
  · exact infra_11_11_pp_prod_extend K S W Gd X Y Y' Y'' sf hsf sf' hsf' g hg geo'' hface'' k labs
      hlabs b c d hprodc hl

end
end AEC
