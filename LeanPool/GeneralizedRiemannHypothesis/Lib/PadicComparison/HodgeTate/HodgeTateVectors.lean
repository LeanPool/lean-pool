/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: The Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. Only the
natural multiplicative map into the part of weight h is built here, from the torsor of lifts modulo
the square of the kernel of Fontaine's map. Bijectivity is not proved. Source: Scholze, p-adic Hodge
theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Cor. 1.8; construction as in Bhatt,
The Hodge–Tate decomposition via perfectoid spaces, Arizona Winter School 2017, §3.4.

This file: Hodge classes map naturally to vectors of Hodge–Tate weight h in étale cohomology. -/

@[expose] public section

namespace GRH

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

open AlgebraicGeometry CategoryTheory PairRestrictBijective H freeAb ModuleCat.Algebra

/-- If g ∈ G_p fixes E and t = χ(g⁻¹), then a class ξ on p-adic tests whose restriction to pairs is
λ_h(x_k), for x over E, is multiplied by t^h when pulled back along the g-twist of tests. -/
private lemma pull_twist_eq_smul {p : ℕ} {k E : Type} [Field k] [EmbeddedInQpBar p k]
    {g : Gp p} [Field E] [Algebra E k]
    (hg : ∀ z : E, g (algebraMap k _ (algebraMap E k z)) = algebraMap k _ (algebraMap E k z))
    {N : AbFunctor (CommAlg E)} {q h n} {x : HodgeH N q} {t ξ}
    (H : PairRestrictBijective (p := p) (restrictAlg E k ⋙ N))
    (hξ : hodgeTateMap h x.baseChange = restrictToPairs ξ)
    (ht : algebraMap k (PadicAlgCl p) t = algebraMap _ _ (cyclotomicGp g⁻¹).val) :
    let τ : genericOver ⋙ restrictAlg E k ⟶ PadicTest.twist g ⋙ genericOver ⋙ restrictAlg E k :=
      .mk fun c ↦ CommAlg.homOfRingHom (.id c.GenericRing)
        fun z ↦ by symm; erw [c.structMap_twist, smul_coe_Cp, hg]; rfl
    ((Comparison.of _ (twistGenericCoeff g)).pull (Functor.whiskerRight τ N) n ξ : type_of% ξ) =
      t ^ h • ξ := by
  intro τ
  apply H.injective_restrictToPairs
  solve_by_elim only [hodgeTateMap_galois_twist, hg, hξ, ht]

/-- Let Y (smooth, charted over Ω) and W be proper over R, A a place of Ω above p containing R,
k ≅ QBar_p compatibly over E. For x ∈ Hdg^q(Y_E), some v ∈ ℂ_p ⊗ V^{q+h}(Y) of Hodge–Tate
weight h for the decomposition group of A over E and semilinear Θ satisfy λ_h(u^*x) =
Θ(u^*v) for all u: W → Y.

Known result: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. -/
lemma exists_hasHodgeTateWeight {p h : ℕ} {R :
  CommRingCat} {E k : Type} [Field k] [Field E] [EmbeddedInQpBar p k] [Algebra R Ω] [Algebra R E]
  [Algebra E k] [Algebra E Ω] [IsScalarTower R E Ω] {Y} [IsCharted Y Ω] [IsProper Y.hom] {A} [I :
  PadicPlaceEmbedding E A p] (hR : ∀ r, algebraMap R Ω r ∈ A) (he : ∀ x, algebraMap k
  _ (algebraMap E k x) = I.e (algebraMap E Ω x)) d [SmoothOfRelativeDimension d Y.hom] ε (hk :
  ∀ z, algebraMap k (PadicAlgCl p) (ε z) = z) {W} [IsProper W.hom] {q} (x : HodgeH _ q) : ∃ v, ∃ Θ :
  _ →ₛₗ[ε] _, HasHodgeTateWeight (ellAdicCohom.galoisAction R Ω (decompGroup Gal(Ω/E) A) Y (q + h))
  h v ∧ ∀ u : W ⟶ Y, hodgeTateMap h (x.map (freeAb.map ((algPoints E R).map u))).baseChange =
  Θ ((((ellAdicCohom ..).map u.op).hom.restrictScalars _).baseChange _ v) := by
  obtain ⟨⟨e, ⟨⟨⟩, hj⟩, _⟩, θ, hθ⟩ := I, exists_periodAlg_iso_genericAlg
  algebraize [theta.comp (algebraMap ℤ_[p] _), (algebraMap E k).comp (algebraMap R E),
    (.codRestrict (.comp (algebraMap ..) (e.comp _)) _ (by simpa) : R →+* OC)]
  have := IsScalarTower.of_algebraMap_eq (S := OC) ((OC.toPadicIntAlgHom _).commutes' · |>.symm)
  choose J h₁ h₂ h₃ using exists_period_map (R := R) (by tauto) _ θ _ hj isPeriodRingPair_OC
  let B {n} W [IsProper W.hom] : H (genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R W))
    genericCoeff n ≃ₗ[k] _ := .ofBijective (mapₗ ..) (IsCohomEquiv.of_bijective (p :=
    toGenericPoints k (congrArg (algebraMap ..) <|
    IsScalarTower.algebraMap_apply R E Ω · ▸ he _) W) (·.bijective_generic_points) n)
  have S W z y : J W (z • y) = ε z • J W y := by
    erw [← (J W).map_smul, RingHom.comp_apply, hk, IsScalarTower.algebraMap_smul]
  refine (exists_hodgeTateMap_eq ?D h x.baseChange).elim fun ξ hξ ↦ ((h₃ Y).2 (B Y ξ)).elim fun v
    hv ↦ ⟨v, restrictToPairs ∘ₛₗ (B W).symm.comp ⟨_, S W⟩, fun g ↦ (h₃ Y).1 ((h₂ Y g _
    (twistGenericCoeff _) (by
    intros; erw [hθ, hθ, PadicTest.structMap_twist]; rfl) _).trans (hv ▸
    (Comparison.map_pull_eq_pull_map (by exact hom_ext fun A _ ↦ congr(.of ⟨$(Over.OverMorphism.ext
    ((Spec.map_comp_assoc (CommRingCat.ofHom (algebraMap A.ProdRing A.GenericRing)) (𝟙 _)
    _).symm.trans (Spec.map_comp_assoc (𝟙 _) (CommRingCat.ofHom
    (algebraMap A.ProdRing A.GenericRing)) _)))⟩)) ..).symm.trans ((congrArg (B Y)
    (pull_twist_eq_smul (by simp [*]) ?D hξ (hk _))).trans (by
    simp [algebra_compatible_smul (PadicAlgCl p), *])))), fun u ↦ by
    simp only [HodgeH.baseChange_map, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
        LinearMap.coe_mk,
      LinearMap.coe_toAddHom, Function.comp_apply]
    erw [hodgeTateMap_map, h₁, hv, hξ, ← restrictToPairs_map, (B W).symm_apply_eq.2]
    erw [← map_comp, ← map_comp]; congr 2; exact hom_ext⟩
  apply (hasAtlas_algPoints d).isChartCovered.pairRestrictBijective

end GRH
