/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.CrystallineFrobenius.CrystallinePeriodMaps

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Frobenius and Galois twists of crystalline test rings and period coefficients. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set

/-- The Frobenius–Galois action on the period ring of a p-adic test. -/
noncomputable def crystallineTestRingTwist {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] (a : Multiplicative ℕ) (γ : Gp p)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v)) :=
  let F := toRingHom FrobGal Amax (a, γ)
  Functor.whiskerRight ((baseChangeTranspose (PadicTest.twist γ ⋙ tilt ⋙
      wittFunctor) (tilt ⋙ wittFunctor ⋙ algBaseChange _ ⋙ @restrictAlg _ _ _ _ F.toAlgebra)).invFun
      ⟨fun c ↦ CommAlg.homOfRingHom (includeRight.toRingHom.comp
      (map (iterateFrobenius c.TiltRing p a))) fun _ ↦ .trans (congrArg (tmul _ 1) (ext fun _ ↦ by
      exact congr($(tiltMap_comp ..)^_).trans (map_pow ..).symm)) ((includeRight.commutes' _).trans
      congr($(hA ..) ⊗ₜ _).symm), by intros; ext; exact congrArg (tmul _ 1) (ext fun _ ↦ (map_pow
      (tiltMap ..) ..).symm)⟩) (restrictAlg ℤ _ ⋙ algCompletion ℤ p ⋙ forget₂ _ CommRingCat)

/-- The test ring twist sends a pure tensor to the tensor of the two twisted factors. -/
lemma crystallineTestRingTwist_tmul {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] (a : Multiplicative ℕ) (γ : Gp p)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v))
    {c : PadicTest} {x y : Amax} {w v : WittVector p c.TiltRing}
    (h : toRingHom FrobGal Amax (a, γ) x = y)
    (k : WittVector.map (iterateFrobenius c.TiltRing p a) w = v) :
    crystallineTestRingTwist a γ hA c (.of _ _ (x ⊗ₜ w)) = .of _ _ (y ⊗ₜ v) :=
  (adicMap_algebraMap ..).trans (congrArg _ congr($((mul_one _).trans h) ⊗ₜ $k))

/-- A Frobenius–Galois pair fixes the Witt lift when both actions fix its reduction. -/
lemma frobGal_fixes_witt_lift {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] {R k : Type} [CommRing R] [CommRing k]
    (σ : R →+* OC) (π : R →+* k) (hπ : Function.Surjective π)
    (lift : k →+* Amax ⧸ pdIdeal Amax)
    (hlift : ∀ r, lift (π r) = ocToAmaxModPd (σ r))
    (g : WittVector p k →+* Amax)
    (hg : ∀ w, pdQuotientMk Amax (g w) = lift (w.coeff 0))
    (unique : ∀ g' : WittVector p k →+* Amax,
      (∀ w, pdQuotientMk Amax (g' w) = lift (w.coeff 0)) → g' = g)
    (a : Multiplicative ℕ) (γ : Gp p)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v))
    (fixed : ∀ r, γ • σ r = σ r) (hf : ∀ z : k, z ^ p ^ a.toAdd = z) (w : WittVector p k) :
    toRingHom FrobGal Amax (a, γ) (g w) = g w := by
  let F := toRingHom FrobGal Amax (a, γ)
  refine DFunLike.congr_fun (unique (F.comp g) fun v ↦ ?_) w
  obtain ⟨r, hr⟩ := hπ (v.coeff 0)
  obtain ⟨t : OFlat, ht⟩ := untilt_surjective_of_isAIC (p := p) (σ r)
  change pdQuotientMap F (pdQuotientMk Amax (g v)) = lift (v.coeff 0)
  rw [hg, ← hr, hlift]
  calc
    pdQuotientMap F (ocToAmaxModPd (σ r)) =
        ocToAmaxModPd (((a, γ) : FrobGal (p := p)) • t).untilt := by
      rw [← ht, ocToAmaxModPd_untilt, ocToAmaxModPd_untilt, ← smul_teichmuller, ← hA]
      rfl
    _ = ocToAmaxModPd (σ r) := by
      rw [untilt_frobGal_smul, ht, fixed, ← map_pow, ← hlift, map_pow, hf, hlift]

/-- The test ring twist induces the iterated Frobenius on the divided-power quotient. -/
lemma crystallineTestRingTwist_pdQuotient {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] (a : Multiplicative ℕ) (γ : Gp p)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v))
    (c : PadicTest) (r : c.ProdRing) :
    pdQuotientMap (crystallineTestRingTwist a γ hA c).hom
      (testToThickening ((PadicTest.twist γ).obj c) r) =
      (testToThickening c r) ^ p ^ a.toAdd := by
  obtain ⟨x, rfl⟩ := untilt_surjective_of_isAIC (p := p) r
  let c' := (PadicTest.twist γ).obj c
  have top := (congrArg (testToThickening c') (fontaineTheta_teichmuller x).symm).trans
    (testToThickening_theta c' _)
  rw [top]
  refine (congrArg (pdQuotientMk _) (crystallineTestRingTwist_tmul a γ hA
    (map_one _) (map_teichmuller ..))).trans ?_
  refine (testToThickening_theta c _).symm.trans ?_
  have image : fontaineTheta c.ProdRing p
      (teichmuller p ((iterateFrobenius c.TiltRing p a) x)) = x.untilt ^ p ^ a.toAdd := by
    rw [fontaineTheta_teichmuller]
    exact map_pow _ _ _
  exact (congrArg (testToThickening c) image).trans
    (map_pow (ConcreteCategory.hom (testToThickening.app c)) _ _)

private lemma whiskerRight_comp_three {C D E : Type*} [Category C] [Category D] [Category E]
    {A B S T : C ⥤ D} (f : A ⟶ B) (g : B ⟶ S) (h : S ⟶ T) (i : A ⟶ T)
    (N : D ⥤ E) (commutes : (f ≫ g) ≫ h = i) :
    (Functor.whiskerRight f N ≫ Functor.whiskerRight g N) ≫ Functor.whiskerRight h N =
      Functor.whiskerRight i N := by
  rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, commutes]

private lemma pull_trans_of_reduction {C D : Type 1} [Category C] [Category D]
    {F : AbFunctor C} {G N : AbFunctor D} {L : AbFunctor C}
    (reduced : Comparison G F) (twist : Comparison F F)
    (initial : L ⟶ reduced.φ ⋙ N) (twisted : L ⟶ twist.φ ⋙ L)
    (mapReduction : (reduced.trans twist).φ ⟶ reduced.φ) (points : L ⟶ reduced.φ ⋙ N)
    (coefficients : (reduced.trans twist).coeffHom =
      Functor.whiskerRight mapReduction G ≫ reduced.coeffHom)
    (compatibility : (twisted ≫ Functor.whiskerLeft twist.φ initial) ≫
      Functor.whiskerRight mapReduction N = points)
    {n : ℕ} (z : H N G n) :
    twist.pull twisted n (reduced.pull initial n z) = reduced.pull points n z := by
  refine (pull_trans z).trans ?_
  change pull ⟨_, (reduced.trans twist).coeffHom⟩
    (twisted ≫ Functor.whiskerLeft twist.φ initial) n z = _
  rw [coefficients]
  rw [pull_whiskerRight (n := n) mapReduction reduced.coeffHom
    (twisted ≫ Functor.whiskerLeft twist.φ initial), compatibility]

/-- Compatibility of comparison pullbacks descends along a functor on test points. -/
lemma pull_trans_whiskerRight_of_reduction {C D K : Type 1}
    [Category C] [Category D] [Category K]
    {F : AbFunctor C} {G : AbFunctor D} {A : C ⥤ K} {B : D ⥤ K}
    (reduced : Comparison G F) (twist : Comparison F F)
    (initial : A ⟶ reduced.φ ⋙ B) (twisted : A ⟶ twist.φ ⋙ A)
    (mapReduction : (reduced.trans twist).φ ⟶ reduced.φ) (points : A ⟶ reduced.φ ⋙ B)
    (coefficients : (reduced.trans twist).coeffHom =
      Functor.whiskerRight mapReduction G ≫ reduced.coeffHom)
    (compatibility : (twisted ≫ Functor.whiskerLeft twist.φ initial) ≫
      Functor.whiskerRight mapReduction B = points)
    (N : AbFunctor K) {n : ℕ} (z : H (B ⋙ N) G n) :
    twist.pull (Functor.whiskerRight twisted N) n
        (reduced.pull (Functor.whiskerRight initial N) n z) =
      reduced.pull (Functor.whiskerRight points N) n z := by
  have pointSquare := whiskerRight_comp_three twisted (Functor.whiskerLeft twist.φ initial)
    (Functor.whiskerRight mapReduction B) points N compatibility
  exact pull_trans_of_reduction (N := B ⋙ N) (L := A ⋙ N) reduced twist
    (Functor.whiskerRight initial N)
    (Functor.whiskerRight twisted N) mapReduction (Functor.whiskerRight points N)
    coefficients pointSquare z

/-- The crystalline period coefficients on p-adic tests. -/
noncomputable abbrev crystallineBcrisCoeff {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] :=
  moduleCoeff (asModules (tilt ⋙ periodAlg Amax) ⋙ tensorWith Bcris Bcris)

/-- The additive coefficient functor underlying a crystalline test ring. -/
noncomputable abbrev crystallineTestCoeff {p : ℕ} [ThePrime p] (S : Type) [CommRing S] :
    AbFunctor (CrysTest S) := moduleCoeff (asModules (ObjectProperty.ι _))

/-- The crystalline comparison with the period coefficients on p-adic tests. -/
noncomputable abbrev crystallineComparison {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] (S : Type) [CommRing S] [Algebra S Amax] :
    Comparison (crystallineTestCoeff (p := p) S) (crystallineBcrisCoeff (p := p)) :=
  crysComparison (S := S)

/-- The Frobenius–Galois action as a comparison of crystalline period coefficients. -/
noncomputable def crystallinePeriodTwist {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] (a : Multiplicative ℕ) (γ : Gp p)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v)) :
    Comparison (crystallineBcrisCoeff (p := p)) (crystallineBcrisCoeff (p := p)) := by
  let τ := crystallineTestRingTwist a γ hA
  have hτ := @crystallineTestRingTwist_tmul p _ _ a γ hA
  let β := (baseChangeTranspose (_ ⋙ _ ⋙ periodAlg ..) ((_ ⋙ periodAlg ..) ⋙ algBaseChange Bcris ⋙
    @restrictAlg _ _ _ _ (toRingHom FrobGal _ (a, γ)).toAlgebra)).invFun ⟨fun c ↦
    CommAlg.homOfRingHom
    (includeRight.toRingHom.comp (τ c).hom) fun _ ↦ .trans congr(1 ⊗ₜ $(hτ rfl (map_one _)))
    ((includeRight.commutes' _).trans congr($(smul_algebraMap_eq_algebraMap_smul ..) ⊗ₜ _).symm),
    by intros; ext; exact congr(1 ⊗ₜ $(τ.naturality_apply ..))⟩
  exact ⟨PadicTest.twist γ, Functor.whiskerRight β
    (restrictAlg ℤ Bcris ⋙ moduleCoeff (asModules (𝟭 _)))⟩

/-- The crystalline period twist on tensors of a period and a Witt vector. -/
lemma crystallinePeriodTwist_value {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] (a : Multiplicative ℕ) (γ : Gp p)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v))
    (c : PadicTest) (b : Bcris) (w : WittVector p c.TiltRing) :
    (crystallinePeriodTwist a γ hA).coeffHom c ⟨b ⊗ₜ .of _ _ (1 ⊗ₜ w)⟩ =
      ⟨(toRingHom FrobGal Bcris (a, γ)) b ⊗ₜ
        .of _ _ (1 ⊗ₜ WittVector.map (iterateFrobenius c.TiltRing p a) w)⟩ := by
  have hτ := @crystallineTestRingTwist_tmul p _ _ a γ hA
  exact congrArg ULift.up (congrArg₂ (tmul _) (mul_one _) (hτ (map_one _) rfl))

/-- A comparison pullback factors through the coefficient change along the identity map. -/
lemma Comparison.pull_eq_map_pull_id {C D : Type 1} [Category C] [Category D]
    {F : AbFunctor C} {G N : AbFunctor D} {L : AbFunctor C}
    (cmp : Comparison G F) (mapPoints : L ⟶ cmp.φ ⋙ N) {n : ℕ} (z : H N G n) :
    cmp.pull mapPoints n z = H.map F mapPoints n (cmp.pull (𝟙 _) n z) := by
  symm
  simpa only [H.map_id] using
    (map_pull_eq_pull_map (c := cmp) (a' := mapPoints) (a := 𝟙 _) (α := 𝟙 _)
      (b := mapPoints) (by simp) n z)

end GRH
