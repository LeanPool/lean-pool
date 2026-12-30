/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Primitive.PrimitiveComparison
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.HodgeTate.GaloisWeight
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.CrystallineFrobenius.DenseRelation
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.Crystalline.RegularityFrobenius
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Crystalline.CrystallineClasses

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: The congruence relation for the crystalline Frobenius. In the literature,
characteristic polynomials are compared through cycle classes. Here a relation among Frobenius
twists of maps, given on points of the special fibre, is carried directly to a relation among
operators on crystalline invariants. Source: Scholl, Motives for modular forms, 1990, Invent. Math.
100, §4.2.3, through Katz–Messing, Some consequences of the Riemann hypothesis for varieties over
finite fields, 1974, Invent. Math. 23, Thm 2(2); for a ramified base, Berthelot–Ogus, F-isocrystals
and de Rham cohomology I, 1983, Invent. Math. 72.

Known result: For smooth proper reduction, ℓ-adic cohomology is unramified and Frobenius relations
pass to it. Here, over the valuation ring of a place, a relation among Frobenius-twisted maps that
holds at every geometric point of the special fibre holds on ℓ-adic cohomology. In particular,
inertia acts trivially. Source: Stacks project, Tags 0GKD (SGA4 XVI 2.2) and 03SN (SGA5 XV);
Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki 355 (1969).

Known result: The primitive comparison theorem and the period isomorphism. The version here is for
constant coefficients and smooth proper algebraic varieties, with cohomology on test rings and the
maximal ideal put into the coefficients. It is deduced from the duality comparison on products of
projective lines, without almost finiteness. Source: P. Scholze, p-adic Hodge theory for
rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1; for the method, B. Zavyalov,
Poincaré duality in abstract 6-functor formalisms, arXiv 2301.03821, Thm 3.3.3 and Appl. 1.3.4;
Li–Reinecke–Zavyalov, arXiv 2410.08200, §6.4.

Known result: Finiteness and Galois continuity of p-adic étale cohomology. The version here is for
smooth proper varieties over an algebraic closure of Q and constant coefficients, with integral
coefficients defined as Witt vectors of the mod p functions. Finiteness is lifted from finiteness
modulo p, which comes with the primitive comparison. Source: SGA 4, Exp. XIV (Artin), finiteness for
proper morphisms; Scholze 2013 Thm 1.1; by duality, Zavyalov arXiv 2301.03821 Appl. 1.3.4.

This file: p-adic etale cohomology of smooth proper varieties is finite with continuous Galois
action. Natural Galois-equivariant period map, bijective for smooth proper varieties. Frobenius
relations on special-fibre points pass to l-adic cohomology; inertia acts trivially. p-adic
cohomology is crystalline and its Frobenius satisfies the congruence relation. -/

@[expose] public section

namespace GRH

section

open CategoryTheory ModuleCat.Algebra
variable {p} [ThePrime p] {R : CommRingCat} [Algebra R Ω] {Y} [@IsCharted R Y Ω _ _]
  [AlgebraicGeometry.IsProper Y.hom]

/-- Let Ω, the algebraic closure of ℚ, be an R-algebra, and Y proper over R and charted over Ω
(`IsCharted`). Then Hⁿ(Y_Ω, ℤ_p), computed on test rings, is a finitely generated
ℤ_p-module for every n.

Known result: Finiteness and Galois continuity of p-adic étale cohomology. -/
lemma finite_padic_cohomology n : Module.Finite ℤ_[p] (H (freeAb (testIncl ⋙ geomPoints R Ω Y))
  ellAdicCoeff n) := let := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ_[p]).toAlgebra
  finite_H_ellAdicCoeff ((finite_and_primitive_comparison Ω (isAcyclicAt_almostCoeff (N :=
    Unit) (by simp)) Y).2.1 n)

instance {n} : Module.Finite ℚ_[p] (ellAdicCohom R Ω n ⟨Y⟩) :=
  (finite_padic_cohomology n).base_change ..

/-- Let Ω be an algebraic closure of ℚ, Y proper over R and charted over Ω, and Γ the profinite
Galois group of Ω over a field K, acting R-linearly. Then g ↦ l(gx) is continuous for x in
V^n(Y) and ℚ_p-linear l: V^n(Y) → QBar_p^N.

Known result: Finiteness and Galois continuity of p-adic étale cohomology. -/
lemma ellAdicCohom.continuous_galoisAction n K [Field K] [Algebra K Ω] [Algebra R K] [IsScalarTower
  R K Ω] [G : IsProGalois Gal(Ω/K) K Ω] x {N} (l : _ →ₗ[ℚ_[p]] Fin N → PadicAlgCl p) :
  Continuous fun g ↦ l (galoisAction R Ω Gal(Ω/K) Y n g x) := by
  obtain ⟨S, rfl⟩ := x.exists_finset; erw [funext fun _ ↦ map_sum (l ∘ₗ _) ..]
  refine continuous_finsetSum S fun ⟨a, t⟩ _ ↦ .of_at fun g₀ ↦
    tendsto_sub_nhds_zero_iff.1 fun U hU ↦ (map_mul_left_nhds_one _).ge (Filter.mem_map.2 ?_)
  let L := (l ∘ₗ (galoisAction ..) g₀).restrictScalars ℤ_[p] ∘ₗ (TensorProduct.mk ..) a
  obtain ⟨k, b, q, w⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
    ).eventually (((Submodule.isCompact_of_fg
    (.map L (finite_padic_cohomology n).fg_top)).isVonNBounded ℚ_[p] hU).eventually_nhds_zero
    (mem_of_mem_nhds hU))).and (.of_forall exists_ellAdicCoeff_modShortExact_pow)).exists
  obtain ⟨s, z, ht⟩ := ((isProperOver_pointsToBase Y.hom).isCohomContinuous.isFilteredColimit_adjoin
    _ Ω (𝟙 _) n).2 (t.push _ q n)
  filter_upwards [s.eventually_all.2 fun b _ ↦ (G.isOpen_stabilizer b).mem_nhds rfl] with g hg
  simp only [Functor.op_obj, LinearMap.coe_comp, Set.mem_preimage, map_mul, FunLike.coe_mul_eq_comp]
  refine (w.exists_smul_eq_of_push_eq_zero _ ?_).elim fun _ e ↦
    map_sub L .. ▸ congr(L $e) ▸ by simpa using! b (by simp)
  erw [map_sub, sub_eq_zero, ← H.map_push, ← ht, ← HV.map_comp, ← Functor.map_comp, ← op_comp]
  congr with a; exact (g.toAlgHom.restrictScalars R).adjoin_le_equalizer 1 hg a.property

open TensorProduct Function AlgebraicGeometry Functor AlgebraTensorModule Comparison PadicTest
  Module
variable {p : _} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω] {e : Ω →+* PadicAlgCl
  p} (he : ∀ r, e (algebraMap R Ω r) = (algebraMap R OC r).val) {S} [CommRing S] [Algebra Ainf S]
  [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] (K) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K]
  [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] S K] {Ψ} (θ :
  asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n) {Γ} [Group Γ] [MulSemiringAction Γ Ω]
  [SMulCommClass Γ R Ω] {j : Γ → Gp p} (hj : ∀ g x, j g (e x) = e (g • x))

/-- For g in Γ acting on Ω over R, with j(g)e = eg, the identity of each p-adic test as an
R-algebra map to its twist by j(g). -/
noncomputable def toTwistAlg g :
  algFunctor ⋙ restrictAlg R _ ⟶ PadicTest.twist (j g) ⋙ algFunctor ⋙ restrictAlg R _ :=
  .mk (CommAlg.homOfRingHom (.id _) fun z ↦ congrArg ·.structureMap (by ext; simp [← he, hj]))

instance (M : ModuleCat ℚ_[p]) : CompatibleSMul ℤ_[p] ℚ_[p] K M :=
  IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors _) ..

/-- The period map. For a period pair (S, K) (`IsPeriodRingPair`), K flat over S, and Ψ ≅ K ⊗_S
`periodAlg` S on tilts: K-linear J : K ⊗_{ℤ_p} V^n(Y) → H^n(Y on p-adic tests, Ψ),
natural in Y, compatible with Γ-twists, bijective for Y proper and charted over `Ω`.

Known result: Primitive comparison theorem and period isomorphism. -/
lemma exists_period_map [Flat S K] (h : IsPeriodRingPair p S K) : ∃ J : ∀ Y,
  K ⊗[ℤ_[p]] ellAdicCohom R Ω n ⟨Y⟩ →ₗ[K] H _ _ n, (∀ W Y (f : W ⟶ Y) x,
  J W ((((ellAdicCohom ..).map f.op).hom.restrictScalars _).baseChange _ x) = .map _ (freeAb.map
  (testPoints.map f)) n (J Y x)) ∧ (∀ Y g σ (β : PadicTest.twist (j g) ⋙ moduleCoeff Ψ ⟶ moduleCoeff
  Ψ), (∀ c a (w : WittVector p (TiltRing c)), (∀ i, w.coeff i ^ p = w.coeff i) → β c ⟨θ.hom _
  (a ⊗ₜ .of _ _ (1 ⊗ₜ w))⟩ = ⟨θ.hom c (σ a ⊗ₜ .of _ _ (1 ⊗ₜ w))⟩) → ∀ x,
  J Y (.map σ (.restrictScalars
  _ ((ellAdicCohom.galoisAction ..) g)) x) = (of _ β).pull (freeAbMap (whiskerRight
  (toTwistAlg he hj g) _)) n (J Y x)) ∧ ∀ Y [IsCharted Y Ω] [IsProper Y.hom], Bijective (J Y) := by
  let E Y := equivOfCompatibleSMul ℚ_[p] ℤ_[p] K K (ellAdicCohom R Ω n ⟨Y⟩) ≪≫ₗ cancelBaseChange ..
  obtain ⟨⟨b, hb, hB⟩, _⟩ := exists_primitive_period_comparison K θ h, Flat.trans ℤ_[p] ℚ_[p] K
  algebraize [(algebraMap _ ℂ_[p]).comp e]
  let J Y (α : freeAb (testPoints Y) ⟶ _) := pullₗ b α n ∘ₗ baseChangeMap .. ∘ₗ (E Y).toLinearMap
  have hT Y α a x : J Y α ((E Y).symm (a ⊗ₜ x)) = pull ⟨_,
    whiskerLeft _ (tensorWith.mk _ a _) ≫ coeffMap b⟩ α
    n x := by simpa [J] using! (pull_push ⟨_, _⟩ (h := rfl) ..).trans (Abelian.Ext.comp_mk₀_id _)
  refine ⟨(J · _), fun _ _ _ ↦ ?_, fun _ _ _ β hβ ↦ ?_, fun Y ↦
    (finite_and_primitive_comparison Ω (isAcyclicAt_almostCoeff h.pFlat_smul_eq_zero)
    Y).elim fun hN P ↦ (hB hN (isAffinelyCovered_algPoints (ι :=
        algFunctor) (·.isTest.isComparableRing)
    _).hasFlatBaseChange finite_padic_cohomology (P.2 he) n).comp ((hN ..).comp (E Y).bijective)⟩
  all_goals refine (reindex_equiv (E _).symm).1.2 (·.inductionOn (fun a x ↦ (hT _ _ _
    (x.map _ _ n)).trans ?_) (by simp_all))
  · simpa [hT] using (map_pull_eq_pull_map ..).symm
  simp only [op_obj, LinearEquiv.coe_toLinearMap, AlgebraTensorModule.rid_symm_apply,
    LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.id_coe, id_eq,
    TensorProduct.mk_apply, whiskerLeft_twice, MulSemiringAction.toAlgAut_apply,
    ← map_pull_eq_pull_map (Category.id_comp _), H.map_id, hT, pull_trans]
  refine (congrArg (pull _ · n x) (freeAb.hom_ext fun _ _ ↦ congrArg FreeAddCommGroup.of
    (baseChangeOf.ext (congrArg ULift.up (Spec.map_comp_assoc (𝟙 _) ..)) fun x ↦ by
    erw [eq_comm, structMap_twist, smul_coe_Cp,
      hj]; rfl))).trans congr(pull ⟨_, $(?_)⟩ _ n x); ext d ⟨y⟩
  exact .trans congr(⟨$(hb ..)⟩) (congr(β d ⟨$(hb ..)⟩).trans (hβ _ _ _ fun i ↦
    (map_pow ..).symm.trans (congrArg _ (LocallyConstant.ext fun _ ↦ ZMod.pow_card _)))).symm

end

namespace ellAdicCohom

open CategoryTheory AlgebraicGeometry CommRingCat ellAdicPull Comparison
variable {ℓ} [ThePrime ℓ] {R : CommRingCat} [Algebra R Ω] {Γ} [Group Γ] [MulSemiringAction Γ
  Ω] [SMulCommClass Γ R Ω] {A : ClosurePlace} (hR : ∀ r, algebraMap R Ω r ∈ A) (hℓ : IsUnit (ℓ : A))
  {W Y : Over (Spec R)} [IsCharted Y R] [IsProper Y.hom] {n p f : ℕ} [Fact p.Prime] (hp :
  A.valuation p < 1) {U : PointFunctor} (hX : ∀ B, U B → (p : B) = 0) (j)

/-- For a functor U on rings with points only in rings where p = 0, the endomorphism sending x
in U(B) to its image under b ↦ b^(p^j). -/
def frobEnd : U ⟶ U := ⟨fun B ↦ ↾fun x ↦ U.map (ofHom (frobPow (hX B x) j)) x,
  by intros; ext; dsimp; simp_rw [← U.map_comp_apply]; congr 3; aesop⟩

/-- Absolute Frobenius acts trivially on ℓ-adic cohomology: if p = 0 in every ring B where U has
a point, the endomorphism of U induced by b ↦ b^(p^j) pulls back to the identity of ℚ_ℓ ⊗
Hⁿ(U, ℤ_ℓ). -/
lemma ellAdicPull_frobEnd : ellAdicPull n (freeAb.map (mapOnTests (frobEnd hX j))) = 1 := by
  ext; exact congrArg (_ ⊗ₜ ·) ((hasUnivPoints_elements.isBijective n).1 ((map_pull_eq_pull_map
    (by rfl) ..).symm.trans ((H.map_id _).trans (congr($(pull_whiskerRight (⟨fun A ↦
    ⟨ofHom (frobPow (hX _ A.val) _)⟩, by intros; ext; exact (map_pow ..).symm⟩ : elementsProj
    (testIncl ⋙ U) ⟶ _) ..) _).symm.trans congr(pull ⟨_, $(by
      ext A ⟨⟨⟩⟩
      congrm ⟨WittVector.mk _ (fun i ↦ ⟨_ ∘
    $(by ext q; simp [q.isPrime.pow_mem_iff_mem, NeZero.pos]), _⟩)⟩)⟩ _ n _)))))

include hR hℓ hp

/-- Congruence relation in ℓ-adic cohomology. Let W, Y be proper over R, Y as in `IsCharted`,
A ⊂ Ω a valuation ring over R of residue characteristic p ≠ ℓ, g a p^f-Frobenius at A. The
congruence relation `CongruenceRelation` above A gives ∑ mᵢ uᵢ^* g^(−eᵢ) = 0 on V^n(Y).

Known result: Smooth proper reduction: unramified ℓ-adic cohomology; Frobenius relations pass to
it. -/
lemma congruence_relation [IsProper W.hom] {g} (hg : IsFrob A (p ^ f) g) {I : Type} [Fintype I] (u :
  I → (W ⟶ Y)) (e : I → ℕ) m (h : CongruenceRelation m (algebraMap R Ω ⁻¹' A.nonunits) p (e · * f)
  u) x : ∑ i, m i • (ellAdicCohom ..).map (u i).op (galoisAction R Ω Γ Y n (g⁻¹ ^ e i) x) = 0 := by
  algebraize [RingHom.codRestrict _ A hR]
  obtain ⟨y, rfl⟩ := (isCohomEquiv_generic_fibre hp hℓ Y).bijective_ellAdicPull.2 x
  let σ i := (MulSemiringAction.toRingHom ..).restrict A A (mem_decompGroup_iff.1
    (pow_mem (inv_mem hg.1) (e i)) · |>.2)
  let mv i : baseChangeOf .. ⟶ (geomPoints ..) Y :=
      (geomPoints ..).map (u i) ≫ baseChangeTransition _
    (ofHom (σ i)) (by ext r; exact smul_algebraMap _ r)
  let F i := frobEnd (fun _ x ↦ by simpa using x.property p hp) (e i * f) ≫
    (zeroPoints (fibreProd.snd ..) {a : A | A (a : Ω) < 1}).ι ≫ mv i
  conv_lhs => enter [2, i]; erw [comp, ← freeAb.map_comp, comp, ← freeAb.map_comp,
      freeAb.map_comp (mapOnTests
    (baseChangeTransition _ (ofHom A.subtype) rfl)) (mapOnTests (mv i)), ← comp, ← map_zsmul]
  have := by
    simpa [← comp] using congr(ellAdicPull n $(relationLocus_sum_eq_zero m (mapOnTests <| F ·)) y)
  have maximalIdeal : (↑(IsLocalRing.maximalIdeal A) : Set A) = {a : A | A (a : Ω) < 1} :=
    Set.ext A.valuation_lt_one_iff
  refine (map_sum ..).symm.trans ((congrArg _ ((maximalIdeal ▸
    ((isProperOver_pointsToBase _).baseChange _).proper_base_change hℓ :
    IsCohomEquiv ..).bijective_ellAdicPull.1 ((((isProperOver_pointsToBase _).baseChange
    _).isCohomDense_of_coincidences F fun z B x H ↦ ?_).isCohomEquiv.bijective_ellAdicPull.1
    (by simpa [F, ← comp, ellAdicPull_frobEnd])))).trans (map_zero _))
  have hP i a := z.property (a - σ i a ^ _) (by simpa [σ] using! (hg.pow (e i)).2 (σ i a) (by simp))
  exact (@h _ _ (.of_eq_zero Fact.out (by
      simpa using z.property p hp)) _ (congr($(z.val.property).down.hom' ·).trans <|
    z.property _ ·)).mono fun i j h ↦ H (baseChangeOf.ext congr(⟨$h⟩) fun a ↦ by
    simpa [← pow_mul'] using! (hP i a).trans (hP j a).symm)

/-- For Y proper and charted over R (`IsCharted`), Ω the algebraic closure of ℚ, A a
valuation subring of Ω containing the image of R, with ℓ a unit and positive residue
characteristic, the inertia group of A in Γ acts trivially on V^n(Y).

Known result: Smooth proper reduction: unramified ℓ-adic cohomology; Frobenius relations pass to
it. -/
lemma galoisAction_eq_one_of_inertia {g} (hg : g ∈ inertiaGroup Γ A) :
  galoisAction R Ω Γ Y n g = 1 := by ext; simpa [neg_add_eq_iff_eq_add] using (congruence_relation
  hR hℓ hp (f := 0) (inv_mem hg) ![𝟙 _, 𝟙 _] (↑) ![-1, 1] (by simp [CongruenceRelation, Cancels]) _)

end ellAdicCohom

end GRH
