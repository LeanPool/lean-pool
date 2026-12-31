/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Geometry.SeparatingPoints

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Smoothness from a tangent bound and an immersed generic holomorphic family. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry Spec Set IsLocalRing CommRingCat TrivSqZeroExt Algebra Module
  TensorProduct MvPolynomial KaehlerDifferential IsLocalization.Away Localization LinearMap RingHom
  Cardinal PointFn HasRingHomProperty IsStandardSmoothOfRelativeDimension
attribute [local simp] map_inj ConcreteCategory.hom_ext_iff

/-- Let X be locally of finite type over a normal domain R ⊂ ℂ, φ a d-parameter family of
complex points over R, immersive at b, with φ(b) specialising to nearby members, and a: Spec
V → X extend φ(b). If the relative tangent space at the closed point of a has dimension ≤ d,
X is smooth of relative dimension d on an open set containing a. -/
lemma smooth_of_immersion {d : ℕ} {X : Scheme} {R : CommRingCat} {b : Fin d → ℂ}
    {u : R ⟶ CommRingCat.of ℂ} {k : Type} {φ : (Fin d → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ X)}
    {V : ValuationSubring ℂ} {a : Spec (CommRingCat.of V) ⟶ X} [Field k]
    {ϑ : V →+* k} [IsLocalHom ϑ] (s : X ⟶ Spec R) [LocallyOfFiniteType s] [IsDomain R]
    [IsIntegrallyClosed R] (h : IsHolImmersionAt φ b) (ha : specMap V.subtype ≫ a = φ b)
    (hs : ∀ w, φ w ≫ s = Spec.map u) (hi : (⇑u).Injective)
    (hg : ∀ᶠ w in nhds b, φ b (closedPoint ℂ) ⤳ φ w (closedPoint ℂ))
    (H : ∀ (M : ModuleCat k) (τ : Spec (CommRingCat.of (TrivSqZeroExt k (Dual k M))) ⟶ X),
      let t := specMap ϑ ≫ a
      sqZeroReduction k (Dual k M) ≫ τ = t →
      τ ≫ s = specMap (algebraMap k (TrivSqZeroExt k (Dual k M))) ≫ t ≫ s →
      (∀ l : M, specMap (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom ≫ τ =
        specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t → l = 0) → finrank k M ≤ d) :
    ∃ U : X.Opens, LandsIn a U ∧ SmoothOfRelativeDimension d (U.ι ≫ s) := by
  have ⟨W, hW, hb⟩ := exists_isAffineOpen_landsIn a
  let B := Γ(X, W)
  obtain ⟨⟨ρ, hρ⟩, α, rfl⟩ := map_surjective (hW.fromSpec ≫ s), landsIn_opensRange.1
    (hW.opensRange_fromSpec ▸ hb)
  have := Spec_iff.1 (hρ ▸ locallyOfFiniteType_comp ..)
  algebraize [ρ.hom, ϑ.comp α.hom']
  have ⟨ι, x, _, hx, li⟩ := exists_linearIndependent' k (mk B k _ 1 ∘ D R B)
  simp only [Set.range_comp _ (D ..), mk_apply, ← Submodule.baseChange_span,
    span_range_derivation, Submodule.baseChange_top] at hx
  have ⟨i⟩ : #ι ≤ #(Fin d) := by grw [li.cardinalMk_le_finrank, ← Subspace.dual_finrank_eq,
    H (.of k _) (specMap {toFun b := .inl (ϑ (α b)) + .inr (applyₗ (mk B k _ 1 (D R B b))), ..} ≫
    hW.fromSpec) _ _ fun l ↦ ext_on_range hx ∘ _] <;> simp [← hρ, ← Spec.map_comp, B,
    ← map_comp_assoc, cancel_mono, forall_and, TrivSqZeroExt.ext_iff, tmul_add,
    ← algebraMap_toAlgebra ρ.hom] <;> tauto
  obtain ⟨z, rfl⟩ := i.inj'.surjective_comp_right x
  let p := PrimeSpectrum.comap (algebraMap B k) ⊥
  let A := MvPolynomial (Fin d) R
  let e := mvPolynomialBasis R (Fin d)
  let evaluation : A →ₐ[R] B := MvPolynomial.aeval z
  algebraize [(Ideal.ResidueField.liftₐ p.asIdeal (ofId ..) le_rfl fun _ ↦ .mk0 _).toRingHom,
    evaluation.toRingHom]
  obtain ⟨hw, _, _, _ : IsIntegrallyClosed (MvPolynomial (Fin d) R)⟩ := ha ▸ hb.comp _,
    FiniteType.of_restrictScalars_finiteType R A B, IsStandardSmooth.of_basis_kaehlerDifferential e
    (by simp [e]), d.rec (.of_equiv (isEmptyRingEquiv ..).symm) fun _ _ ↦ .of_equiv
    (finSuccEquiv R _).symm.toRingEquiv
  have ⟨f, hf, C, π, hπ⟩ := (unramifiedLocus_eq_compl_support.ge (
    have := (mem_support_iff_nontrivial_residueField_tensorProduct p).1 ·
    have := (AlgebraTensorModule.cancelBaseChange B p.asIdeal.ResidueField k k
    Ω[B⁄A]).symm.nontrivial
    ne_zero_of_surjective (baseChange_surjective k (map_surjective R A _)) (ext_on_range hx (by
    simp [← (id (aeval_X ..) : algebraMap A B _ = _)]))) :
    IsUnramifiedAt A _).exists_hasStandardEtaleSurjectionOn
  obtain ⟨⟨β, rfl⟩ : ∃ β, ofHom (algebraMap B (Away f)) ≫ β = α, ⟨⟨G⟩⟩, r⟩ := ⟨_, hom_ext (lift_comp
    _ (.of_map ϑ _ (.mk0 _ hf)))⟩, instIsStandardEtaleRing C,
    (isRegularOn_ofSection · |> (h.1 · hw))
  algebraize [β.hom', β.hom'.comp (algebraMap A _)]
  have hx := (G.hasMap.map π).map (algHom _ _ V)
  let values (w : Fin d → ℂ) (j : Fin d) := PointFn.ofSection (z j) (.of ℂ) (φ w)
  let basePoint : B ⟶ CommRingCat.of ℂ := (ofHom (algebraMap B (Away f)) ≫ β) ≫ ofHom V.subtype
  have pointEq : Spec.map basePoint ≫ hW.fromSpec = φ b := by
    simpa only [basePoint, Spec.map_comp, Category.assoc, specMap] using ha
  have landsBase : LandsIn (φ b) W :=
    hW.opensRange_fromSpec ▸ landsIn_opensRange.2 ⟨basePoint, pointEq⟩
  have evalBase : evalSection (φ b) landsBase = basePoint :=
    Spec.map_injective ((cancel_mono hW.fromSpec).1
      ((map_evalSection_fromSpec hW landsBase).trans pointEq.symm))
  have vanishes (Q : A) (hQ : Q ∈ RingHom.ker (algebraMap A V)) :
      ∀ᶠ w in nhds b, MvPolynomial.eval (values w) (Q.map u.hom) = 0 := by
    have baseZero : PointFn.ofSection (evaluation Q) (.of ℂ) (φ b) = 0 := by
      rw [ofSection_eq landsBase, evalBase]
      change V.subtype (algebraMap A V Q) = 0
      exact (congrArg V.subtype (RingHom.mem_ker.mp hQ)).trans (map_zero _)
    filter_upwards [hg, (r (0 : B)).1] with w specializes lands
    have coefficient : ρ ≫ evalSection (φ w) lands = u := by
      apply Spec.map_injective
      rw [Spec.map_comp, hρ, ← Category.assoc, map_evalSection_fromSpec hW, hs]
    have evaluationAt :
        PointFn.ofSection (evaluation Q) (.of ℂ) (φ w) =
          MvPolynomial.eval (values w) (Q.map u.hom) := by
      rw [ofSection_eq lands, ← coefficient]
      change (evalSection (φ w) lands).hom (MvPolynomial.aeval z Q) = _
      rw [MvPolynomial.aeval_def, hom_eval₂, MvPolynomial.eval₂_eq_eval_map]
      simp only [values, ofSection_eq lands]
      rfl
    rw [← evaluationAt]
    by_contra different
    have inBasicOpen : LandsIn (φ w) (X.basicOpen (evaluation Q)) :=
      (landsIn_basicOpen lands _).2 (isUnit_iff_ne_zero.2 different)
    have earlier : LandsIn (φ b) (X.basicOpen (evaluation Q)) :=
      landsIn_iff_mem.2 (specializes.mem_open (X.basicOpen (evaluation Q)).is_open'
        (landsIn_iff_mem.1 inBasicOpen))
    exact ((landsIn_basicOpen landsBase _).1 earlier).ne_zero baseZero
  let derivative : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ fderiv ℂ (values · j) b
  have strict : HasStrictFDerivAt values derivative b :=
    hasStrictFDerivAt_pi.2 fun j ↦ (r (z j)).2.hasStrictFDerivAt
  have derivativeOnto : derivative.range = ⊤ := by
    apply ker_eq_bot_iff_range_eq_top.1
    apply bot_unique
    intro v h0
    obtain ⟨τ, hτ⟩ := h.1.exists_isJet (M := ℂ) (LinearMap.applyₗ v)
    refine h.2 v ?_
    convert hτ
    obtain ⟨τ, rfl⟩ := landsIn_opensRange.1
      (hτ _ 0 (landsIn_opensRange.2 ⟨β ≫ _, by simpa using ha⟩)).1
    algebraize [τ.hom.comp (algebraMap A _)]
    simpa [← hτ.fst_comp, specMap] using
      congr(specMap $((FormallyUnramified.of_surjective π hπ).ext'
        _ ⟨2, kerIdeal_sq ℂ ℂ⟩
        { toRingHom := (inlHom ..).comp ((fstHom ℂ ℂ ℂ).toRingHom.comp τ.hom)
          commutes' := fun Q ↦ by
            have := And.intro (hτ.comp_base_eq hs) (hτ W <| z ·)
            simp [derivative, values, ← hρ, ← map_comp_assoc, ← Spec.map_comp,
              _root_.funext_iff] at this h0
            apply Q.induction_on <;>
              simp +contextual [A, evaluation, algebraMap_toAlgebra, algebraMap_eq_inl,
                IsScalarTower.algebraMap_apply A B, *] }
        { toRingHom := τ.hom, commutes' := by tauto } (by tauto)).toRingHom ≫ _)
  have faithful : FaithfulSMul A V := (faithfulSMul_iff_algebraMap_injective A V).2
    (.of_ker _ fun Q hQ ↦ MvPolynomial.map_injective _ hi (MvPolynomial.funext (by
      intro w
      rw [map_zero]
      exact (eq_zero_of_submersion (.eval_mvPolynomial _) strict derivativeOnto (vanishes Q hQ) w)
        |>.trans (map_zero (MvPolynomial.eval w)).symm)))
  have hm p := minpoly.isIntegrallyClosed_dvd (p := p) ⟨_, G.monic_f, hx.1⟩
  have ⟨g, hg⟩ := hm _ hx.1
  have := Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 (.of_equiv (.ofBijective (awayMapₐ π
    _) ⟨awayMap_injective_iff.2 fun c (k : π c = 0) ↦ (G.exists_mul_aeval_x_g_pow_eq_aeval_x c).elim
    fun a ⟨n, ha⟩ ↦ ⟨1, by grw [← zero_dvd_iff, ← (G.hasMap.2.pow n).dvd_mul_right, mul_assoc, ha,
    pow_one, ← map_mul, ← hm a (by simp [a.aeval_algHom_apply, ← ha, k]), mul_comm, ← hg,
    G.hasMap.1]⟩, mapₐ_surjective_of_surjective _ hπ⟩))
  refine ⟨_, landsIn_opensRange (c := specMap (algebraMap ..) ≫ specMap (algebraMap _ (Away f)) ≫
    hW.fromSpec).2 ⟨ofHom (awayLift β.hom _ (by simpa [hg, g.aeval_algHom_apply] using!
    hx.isUnit_derivative_f : _ ∧ _).2), by rw [← map_comp_assoc, ← ofHom_comp]; simp⟩, ?_⟩
  simpa [← Scheme.Hom.isoOpensRange_inv_comp, ← hρ, ← Spec.map_comp] using comp_of_isOpenImmersion
    _ _ _ (Spec_iff.2 (locally_of isStandardSmoothOfRelativeDimension_respectsIso _ (by
    simpa [← isStandardSmoothOfRelativeDimension_algebraMap] using! ((iff_of_isStandardSmooth _).2
      (rank_eq_card_basis e)).trans _ 0 ..)))

end GRH
