/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.CrystallineFrobenius.CrystallinePeriodAction

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! The congruence relation on crystalline cohomology. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set

private lemma relation_at_testThickening {p : ℕ} [ThePrime p] [CrysPeriodAlgebra (p := p)]
    {c B : PadicTest (p := p)} (f : c.ProdRing →ₐ[OC] B.ProdRing) {b : c.ProdRing}
    (unit : IsUnit (f b))
    {x : OC} (zero : ocToAmaxModPd x = 0)
    {relation : ∀ (D : Type) [CommRing D], (p : D) = 0 → (c.ProdRing →+* D) → Prop}
    (h : ∀ (D : Type) [CommRing D] (hp : (p : D) = 0) (g : c.ProdRing →+* D),
      IsUnit (g b) → g (c.structureMap x) = 0 → relation D hp g) :
    relation _ (CrysTest.p_eq_zero_mod_pdIdeal (crysThickening.obj B))
      (((testToThickening B).hom.comp f).toRingHom) :=
  h _ _ _ (unit.map (testToThickening B).hom)
    ((((testToThickening B).hom.comp f).commutes' _).trans
      ((congrArg (pdQuotientMap _) zero).trans (map_zero _)))

private lemma crystalline_points_locally_cancel {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] {R : CommRingCat} [Algebra R OC]
    {k : Type} [CommRing k] [Algebra (WittVector p k) Amax]
    (reduction : R →+* WittVector p k ⧸ pdIdeal (WittVector p k))
    {W Y : Over (Spec R)} (V : Subfunctor ((algPoints R R).obj Y))
    (T : Subfunctor (testPoints.obj W)) {ι : Type} [Fintype ι]
    (m : ι → ℤ) (a : ι → ℕ) (u : ι → (W ⟶ Y)) (x : OC)
    (zero : ocToAmaxModPd x = 0)
    (points : ι → (T.toFunctor ⟶ (crystallineComparison (p := p) (WittVector p k)).φ ⋙
      pdReduction reduction ⋙ V.toFunctor))
    (localRelation : ∀ (c : PadicTest) (w : T.obj c) (I : Ideal c.ProdRing), I.IsMaximal →
      ∃ b ∉ I, ∀ (D : Type) [CommRing D] (hp : (p : D) = 0) (f : c.ProdRing →+* D),
        IsUnit (f b) → f (c.structureMap x) = 0 →
          Cancels m fun i ↦ Spec.map (CommRingCat.ofHom ((frobPow hp (a i)).comp f)) ≫
            (T.ι.app c w).down.left ≫ (u i).left)
    (evaluate : ∀ (c B : PadicTest) (w : T.obj c) (g : c.ProdRing →ₐ[OC] B.ProdRing) i,
      ((points i).app B (T.toFunctor.map g w)).val.down.left =
        Spec.map (CommRingCat.ofHom
          ((frobPow (CrysTest.p_eq_zero_mod_pdIdeal (crysThickening.obj B)) (a i)).comp
            ((testToThickening B).hom.comp g).toRingHom)) ≫
          (T.ι.app c w).down.left ≫ (u i).left) :
    IsLocallyEverything (algFunctor ⋙ forget₂ (CommAlg OC) CommRingCat)
      (relationLocus m points) := by
  intro c w I hI
  obtain ⟨b, hb, relation⟩ := localRelation c w I hI
  refine ⟨b, hb, fun B f hf ↦ ?_⟩
  have compatible := relation_at_testThickening (c := c) (B := B) f hf zero relation
  exact ((congrArg (Cancels m) (funext (evaluate c B w f))).mpr compatible).mono
    fun _ _ e ↦ Subtype.ext (down_injective (Over.OverMorphism.ext e))

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
/-- R noetherian, mapping into the place A above p of Ω ≅ ℚBar; W, Y proper over R and charted
over Ω, with Y charted over R and (γ_i, a_i) Weil pairs at A. If ∑ m_i[Frob^{a_i}u_i(x)] = 0 at
field points x of W above
A, then V^n(Y) is crystalline and ∑ m_i u_i^*β_{γ_i,a_i} = 0.

Known result: Congruence relation for the crystalline Frobenius. -/
lemma ellAdicCohom.isCrystalline_and_linearFrob_rel {p} [ThePrime p] {R :
  CommRingCat} K [Field K] [Algebra R Ω] [Algebra K Ω] [Algebra R K] [IsScalarTower R K Ω] {A} [I :
  PadicPlaceEmbedding K A p] (hR : ∀ r, algebraMap R Ω r ∈ A) {W Y} [IsNoetherianRing R] [sm :
  IsCharted Y R] [IsCharted Y Ω] [IsProper Y.hom] n [IsProper W.hom] [IsCharted W Ω] {ι}
  [Fintype.{0} ι] (u : ι → (W ⟶ Y)) (a γ : ι → _) m (h : CongruenceRelation m
  {r | A.valuation (algebraMap R Ω r) < 1} p a u) (hW : ∀ i, IsWeilPair (I.toGp (γ i))
  (a i)) : let ρ := galoisAction R Ω _ Y n; IsCrystalline ρ ∧ ∑ i, m i • (((ellAdicCohom ..).map
    (u i).op).hom.restrictScalars _).baseChange _ ∘ₗ linearFrob ρ (γ i) (a i) = 0 := by
  intro ρ
  obtain ⟨⟨_, -, -, -, _, ⟨g, rfl⟩, w⟩, @⟨I, e, ⟨⟨⟩, hj⟩, _⟩⟩ :=
    Lift.exists_kummer_chart (decompGroup Gal(Ω/K) A), I
  let σ := ((algebraMap ..).comp (e.comp _)).codRestrict 𝓞_ℂ_[p] (by simpa)
  have hσ r : (e (algebraMap R Ω r) : ℂ_[p]) = σ r := rfl
  let := σ.toAlgebra
  let 𝔭 := (IsLocalRing.maximalIdeal _).comap σ
  let k := R ⧸ 𝔭
  have hk r :
    r ∈ 𝔭 ↔ ‖e (algebraMap _ Ω r)‖ < 1 := by simp [𝔭, OC.dvd_iff_norm_le, isUnit_iff_dvd_one, ←hσ]
  have hf {s f} (w : IsWeilPair (I.toGp s) f) : ∀ z : k, z ^ _ = z := Quot.ind fun r ↦
    Ideal.Quotient.eq.2
    (by simpa [← map_inv, *, norm_sub_rev] using w.2 _ ((intQpBar p).valuation_le_one ⟨_, hR r⟩))
  have : Finite k := .of_not_infinite fun _ ↦ absurd (Polynomial.funext (R := k) (by
    simpa using @hf g⁻¹ _ (by simpa)))
    (Polynomial.monic_X_pow_sub (p := .X) (by simp [one_lt_pow₀, out])).ne_zero
  let := (Finite.isField_of_domain k).toField
  have : CharP k p := .of_eq_zero out (Quotient.eq_zero_iff_mem.2 (by simp [𝔭, out]))
  obtain ⟨⟨M, hM⟩, y, hy⟩ := exists_cancels_frobPow_locally m a u 𝔭 (by simp [𝔭,
    out]) (by simpa [← hk,
    val_comap_lt_one] using h), IsBezout.isPrincipal_of_FG _ (𝔭.fg_of_isNoetherianRing.map σ)
  obtain ⟨⟨V, hV⟩, x, rfl⟩ := sm.exists_isCharting, IsAIC.exists_pow_eq (M + 1) y
  obtain ⟨⟨N, hN⟩, hy⟩ := OC.exists_dvd_pow (mt (.pow _) (map_comap_le (hy.ge (subset_span rfl))))
    (NeZero.ne ↑p), (mem_span_singleton.1 <| hy ▸ mem_map_of_mem σ (x := ·) ·)
  obtain ⟨hP, _, hA, h0⟩ := exists_crysPeriodAlgebra hN
  obtain ⟨g, hg', G'⟩ := hP.existsUnique_witt_lift (cast_eq_zero ..) (Ideal.Quotient.lift 𝔭
    (ocToAmaxModPd.comp σ) (hy · · |>.elim (by simp +contextual [h0])))
  algebraize [g]
  let reduction := (constantCoeff.liftOfRightInverse (teichmuller p) .refl
    ⟨pdQuotientMk (WittVector p k),
      by simp [IsCompleteTorsionFree.p_mem_pdIdeal, witt_reduction_spec k]⟩).comp
    (algebraMap R k)
  let reductionMap a (hf : ∀ z : k, z ^ p ^ a = z) :
      pdReduction ocToAmaxModPd ⋙ restrictAlg R OC ⟶
        CrysTest.restrictScalars (WittVector p k) ⋙ pdReduction reduction :=
    ⟨fun B ↦ CommAlg.homOfRingHom (frobPow B.p_eq_zero_mod_pdIdeal a) fun z ↦
    .symm (congr(pdQuotientMap _ $((hg' (teichmuller p ⟦z⟧)).trans ((congrArg _ (hf _).symm).trans
    (map_pow ..)))).trans (map_pow ..)), by intros; ext; exact (map_pow ..).symm⟩
  let pointAlgebra a hf := Functor.whiskerRight testToThickening (restrictAlg R _) ≫
    crysThickening.whiskerLeft (reductionMap a hf)
  let N := freeAb V.toFunctor
  let v a hf := Functor.whiskerRight (pointAlgebra a hf) N
  choose J Jn Js JY using (exists_period_map hσ Bcris (.refl _) · hj hP.toIsPeriodRingPair)
  have A := (hasPartitions_periodAlg (S :=
    Amax) Bcris (.refl _)).hasZariskiDescent (𝟙 _) (by simp) (·.isTest.isComparableRing)
  have U := A (hV.1.whisker (algFunctor ⋙ restrictAlg R _))
  let E n := LinearEquiv.ofBijective (H.mapₗ .. ∘ₗ J n Y) ((U.isCohomEquiv n).comp (JY ..))
  let P a hf := (crysComparison (S := WittVector p k)).pull
    (show freeAb (V.whisker (algFunctor ⋙ restrictAlg R OC)).toFunctor ⟶
      (crysComparison (S := WittVector p k)).φ ⋙ freeAb (pdReduction reduction ⋙ V.toFunctor)
      from v a hf) n
  choose C hC using fun z ↦ (E n).surjective (P 0 pow_one z)
  have key {a} γ hf z : E n (tensorAction _ ((a, toGp γ) : FrobGal) (ρ γ) (C z)) = P a hf z := by
    have fix w := frobGal_fixes_witt_lift σ (Ideal.Quotient.mk 𝔭)
      Ideal.Quotient.mk_surjective (Ideal.Quotient.lift 𝔭 (ocToAmaxModPd.comp σ)
        (hy · · |>.elim (by simp +contextual [h0]))) (fun _ ↦ rfl) g hg' G'
      a (toGp γ) hA (fun _ ↦ Subtype.ext (by simp [← hσ, hj])) hf w
    exact crystalline_period_action hσ hj reduction V n a γ hA fix
      (pointAlgebra 0 pow_one) (pointAlgebra a hf)
      (fun c r ↦ pow_one _)
      (fun c r ↦ rfl)
      (J n Y) (Js n Y γ) (C z) (hC z)
  have S : Submodule.span Bcris (.range C) = ⊤ := by
    rw [← Submodule.map_eq_top_iff (e := E n), Submodule.map_span, ← range_comp']
    change Submodule.span Bcris (Set.range (fun z ↦ (E n) (C z))) = ⊤
    rw [funext hC]
    exact span_range_crysComparison_pull_eq_top V _ (isoOfAppBijective _ fun _ ↦
      (funext pow_one).symm.subst bijective_id).isIso_hom (witt_reduction_spec k k).2.1 hV
      (irreducible p) (.equiv <| equivOfCompatibleSMul _ ℚ_[p] .. ≪≫ₗ E ·) n
  have D {F} z : C z ∈ fixedPeriods ρ _ F := .of_forall fun g ↦
    (E n).injective (hC z ▸ key g pow_one z)
  refine (iff_self_and.2 fun c ↦ LinearMap.ext_on_range S fun z ↦ ?_).1
    (eq_top_mono (Submodule.span_mono (range_subset_iff.2 D)) S)
  let T := ⨅ i, (V.whisker _).preimage (testPoints.map (u i))
  refine (JY ..).1 (((InfClosed.iInf_mem (s := Set.ofPred (IsCohomDense _)) (fun _ a _ ↦
    a.inf) .of_top_le fun _ ↦ U.preimage _ : T ∈ _).isCohomEquiv n).1 ?_)
  simp only [linearFrob_apply c.isPotCrys (hW _), D, Jn, H.map_map, LinearMap.coe_sum,
    LinearMap.coe_smul, LinearMap.coe_comp, Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
    map_sum, map_zsmul, LinearMap.zero_apply, map_zero]
  let δ (i : ι) := T.homOfLe (iInf_le _ i) ≫ Subfunctor.fromPreimage ..
  let points (i : ι) := δ i ≫ Functor.whiskerRight (pointAlgebra (a i) (hf (hW i))) V.toFunctor
  let z' := (crystallineComparison (p := p) (WittVector p k)).pull (𝟙 _) n z
  have cancels : ∑ i, m i • H.map crystallineBcrisCoeff (freeAb.map (points i)) n z' = 0 := by
    refine H.sum_map_eq_zero_of_relationLocus _ _ (A ?_).isCohomEquiv _
    apply crystalline_points_locally_cancel reduction V T m a u x h0 points
    · intro c w I hI
      exact hM _ _ hN hy c (T.ι.app c w) I hI
    · intro c B w f i
      exact (_ ≫= Category.assoc ..).trans (Spec.map_comp_assoc ..).symm
  refine (Finset.sum_congr rfl fun i _ ↦ congrArg (m i • ·) ?_).trans cancels
  let y := (J n Y) (tensorAction Bcris ((a i, toGp (γ i)) : FrobGal) (ρ (γ i)) (C z))
  let includeChart := freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι
  have factor : freeAb.map (T.ι ≫ testPoints.map (u i)) = freeAb.map (δ i) ≫ includeChart := by
    apply freeAb.hom_ext
    intro c w
    rfl
  refine (congrArg (fun f ↦ H.map crystallineBcrisCoeff f n y) factor).trans ?_
  refine (H.map_comp (freeAb.map (δ i)) includeChart y).trans ?_
  refine (congrArg (H.map crystallineBcrisCoeff (freeAb.map (δ i)) n)
    (key (γ i) (hf (hW i)) z)).trans ?_
  let reductionPoints := Functor.whiskerRight (pointAlgebra (a i) (hf (hW i))) V.toFunctor
  have reduced := (crystallineComparison (p := p) (WittVector p k)).pull_eq_map_pull_id
    (freeAb.map reductionPoints) z
  exact (congrArg (H.map crystallineBcrisCoeff (freeAb.map (δ i)) n) reduced).trans
    (H.map_map (δ i) reductionPoints z')

end GRH
